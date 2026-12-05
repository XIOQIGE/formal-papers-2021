module

/-
Source paper attribution (adapted work):
- Title: Bi-seasonal discrete time risk model with income rate two
- Authors: Alina Alencenovič, Andrius Grigutis
- Source: arXiv:2104.14771 (v1), https://arxiv.org/abs/2104.14771
  DOI: https://doi.org/10.1080/03610926.2022.2026962
- Copyright © 2021 Alina Alencenovič, Andrius Grigutis. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2104_14771.UltimateCore

/-!
# Matrix Systems and Determinant Conjectures for Ultimate-Time Survival

Ultimate-time survival linear representations, matrix difference systems, asymptotic difference
limits, and principal determinant bounds for the bi-seasonal risk model at income rate $\kappa = 2$
in the cases $s_0 > 0$ and $s_0 = 0, s_1 > 0$.

## Main declarations

- `Papers.arxiv_2104_14771.biseasonalAlpha3`, `Papers.arxiv_2104_14771.biseasonalBeta3`,
  `Papers.arxiv_2104_14771.biseasonalGamma3`, `Papers.arxiv_2104_14771.biseasonalDelta3`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_three_of_pos_zero`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_of_four_le_of_pos_zero`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_eq_linear3`,
  `Papers.arxiv_2104_14771.biseasonalSystemMatrix3`,
  `Papers.arxiv_2104_14771.biseasonalDeltaDiffVec3`,
  `Papers.arxiv_2104_14771.biseasonalSystemMatrix3_mulVec_add_eq`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.systemMatrix3_mulVec_add_eq`,
  `Papers.arxiv_2104_14771.tendsto_biseasonalSurvivalProb_two_sub_atTop`:
  recurrent sequences, linear representation, $3 \times 3$ matrix difference system, and vanishing
  fixed-lag differences for $s_0 > 0$.
- `Papers.arxiv_2104_14771.biseasonalSystemDet3`,
  `Papers.arxiv_2104_14771.biseasonalSystemDet3_zero_eq`,
  `Papers.arxiv_2104_14771.biseasonalSystemDet3_zero_le_neg_four`,
  `Papers.arxiv_2104_14771.four_le_biseasonalSystemDet3_one`,
  `Papers.arxiv_2104_14771.exists_biseasonalSystemDet3_con1_parity_swapped`,
  `Papers.arxiv_2104_14771.BiseasonalSystemDet3ConjectureFor`,
  `Papers.arxiv_2104_14771.BiseasonalSystemDet3Conjecture`,
  `Papers.arxiv_2104_14771.biseasonalSystemDet3_ne_zero_of_conjecture`,
  `Papers.arxiv_2104_14771.isUnit_biseasonalSystemMatrix3_of_conjecture`,
  `Papers.arxiv_2104_14771.biseasonalSystemDet3ConjectureFor_dirac_zero`:
  determinant $D_n$, bounds $D_0 \le -4$ and $4 \le D_1$, parity-repaired conjecture, conditional
  invertibility, and unconditional proof for $(\delta_0, \delta_0)$.
- `Papers.arxiv_2104_14771.natPMF_conv_one_add_natTail_one_mul_eq`,
  `Papers.arxiv_2104_14771.natPMF_conv_one_add_natTail_one_mul_pos`,
  `Papers.arxiv_2104_14771.biseasonalAlpha2`, `Papers.arxiv_2104_14771.biseasonalBeta2`,
  `Papers.arxiv_2104_14771.biseasonalDelta2`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_two_of_pos_one`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_of_three_le_of_pos_one`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_eq_linear2`,
  `Papers.arxiv_2104_14771.biseasonalSystemMatrix2`,
  `Papers.arxiv_2104_14771.biseasonalDeltaDiffVec2`,
  `Papers.arxiv_2104_14771.biseasonalSystemMatrix2_mulVec_add_eq`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.systemMatrix2_mulVec_add_eq`,
  `Papers.arxiv_2104_14771.exists_biseasonalLaw_delta2_three_ne_zero`,
  `Papers.arxiv_2104_14771.exists_biseasonalLaw_alpha2_five_ne`,
  `Papers.arxiv_2104_14771.biseasonalSystemDet2`,
  `Papers.arxiv_2104_14771.BiseasonalSystemDet2ConjectureFor`,
  `Papers.arxiv_2104_14771.BiseasonalSystemDet2Conjecture`,
  `Papers.arxiv_2104_14771.biseasonalSystemDet2_ne_zero_of_conjecture`,
  `Papers.arxiv_2104_14771.isUnit_biseasonalSystemMatrix2_of_conjecture`,
  `Papers.arxiv_2104_14771.one_lt_biseasonalSystemDet2_zero`,
  `Papers.arxiv_2104_14771.biseasonalSystemDet2_zero_le_one`:
  denominator positivity, sequences, $2 \times 2$ matrix system, determinant $\overline{D}_n$,
  monotonicity conjecture, and unconditional base step $1 < \overline{D}_0 \le \overline{D}_1$.

## Source correspondence

Anchored to
`Bi-seasonal_discrete_time_risk_model_with_income_rate_two.tex`
(`arXiv:2104.14771v1`):
- Sequences $\alpha_n, \beta_n, \gamma_n, \delta_n$ (lines 234–256), Theorem 2 and Eq. (8)
  (lines 257–293), Remark 1 (line 295), Conjecture 1 (line 303), and Eq. (14) (line 557):
  `biseasonalAlpha3`–`biseasonalDelta3`, `biseasonalSurvivalProb_two_three_of_pos_zero`,
  `biseasonalSurvivalProb_two_of_four_le_of_pos_zero`, `biseasonalSurvivalProb_two_eq_linear3`,
  `biseasonalSystemMatrix3`, `biseasonalDeltaDiffVec3`, `biseasonalSystemMatrix3_mulVec_add_eq`,
  `tendsto_biseasonalSurvivalProb_two_sub_atTop`, `biseasonalSystemDet3`,
  `BiseasonalSystemDet3Conjecture`.
- Sequences $\overline{\alpha}_n, \overline{\beta}_n, \overline{\delta}_n$, Theorem 3, Eq. (9),
  Remark 3, Conjecture 2 (lines 307–376), and Eq. (15) (line 594):
  `natPMF_conv_one_add_natTail_one_mul_eq`, `natPMF_conv_one_add_natTail_one_mul_pos`,
  `biseasonalAlpha2`–`biseasonalDelta2`, `biseasonalSurvivalProb_two_two_of_pos_one`,
  `biseasonalSurvivalProb_two_of_three_le_of_pos_one`, `biseasonalSurvivalProb_two_eq_linear2`,
  `biseasonalSystemMatrix2`, `biseasonalDeltaDiffVec2`, `biseasonalSystemMatrix2_mulVec_add_eq`,
  `biseasonalSystemDet2`, `BiseasonalSystemDet2Conjecture`, `one_lt_biseasonalSystemDet2_zero`,
  `biseasonalSystemDet2_zero_le_one`.

## Formalization notes

- In `arXiv:2104.14771v1`, Section 2, line 304 (Conjecture 1), $1 \le D_{2n} \le D_{2n+2}$ and
  $-1 \ge D_{2n+1} \ge D_{2n+3}$ are printed for $n \in \mathbb{N}_0$; under 0-based indexing
  matching Eq. (8) (line 284), $D_0 \le -4$ and $4 \le D_1$ whenever $s_0 > 0$
  (`biseasonalSystemDet3_zero_le_neg_four`, `four_le_biseasonalSystemDet3_one`,
  `exists_biseasonalSystemDet3_con1_parity_swapped`), swapping even and odd signs.
- In `arXiv:2104.14771v1`, Section 2, lines 324 and 328 ($s_0 = 0, s_1 > 0$), $\overline{\alpha}_n$
  prints $\alpha_{n-3}$ for $\overline{\alpha}_{n-3}$ and $\overline{\delta}_n$ prints $1 / s_0$ for
  $1 / s_1$; isolating $\varphi(n)$ from line 360 requires $\overline{\alpha}_{n-3}$ and $1 / s_1$
  (`exists_biseasonalLaw_alpha2_five_ne`, `exists_biseasonalLaw_delta2_three_ne_zero`).
-/

public section

namespace Papers.arxiv_2104_14771

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

private lemma sum_Icc_one_two (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton]

private lemma sum_Icc_one_three (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma conv_sub_nonneg (μX μY : Measure ℕ) [IsFiniteMeasure μX] [IsFiniteMeasure μY] :
    0 ≤ natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1 ∧
      0 ≤ natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0 :=
  ⟨by rw [natPMF_conv_three_sub_two]; positivity [natPMF_nonneg μX 0, natPMF_nonneg μY 3,
      natPMF_nonneg μX 1, natPMF_nonneg μY 2],
   by rw [natPMF_conv_two_sub]; positivity [natPMF_nonneg μX 0, natPMF_nonneg μY 2,
      natPMF_nonneg μX 1, natPMF_nonneg μY 1]⟩

private lemma isProbabilityMeasure_of_isBiseasonalClaimSeq {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : IsBiseasonalClaimSeq Z μX μY P) : IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY :=
  ⟨⟨by rw [← (hZ.hasLaw_odd 0).map_eq,
      Measure.map_apply_of_aemeasurable (hZ.hasLaw_odd 0).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩,
   ⟨by rw [← (hZ.hasLaw_even 0).map_eq,
      Measure.map_apply_of_aemeasurable (hZ.hasLaw_even 0).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

private noncomputable def halfDiracAdd (a b : ℕ) : Measure ℕ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b

private lemma isProbabilityMeasure_halfDiracAdd (a b : ℕ) :
    IsProbabilityMeasure (halfDiracAdd a b) := ⟨by simp [halfDiracAdd, ENNReal.inv_two_add_inv_two]⟩

private lemma natPMF_dirac (a u : ℕ) : natPMF (Measure.dirac a) u = if u = a then 1 else 0 := by
  rw [natPMF_def, measureReal_def, Measure.dirac_apply' a (measurableSet_singleton u)]
  by_cases hua : u = a <;> simp [hua]

private lemma natPMF_halfDiracAdd (a b u : ℕ) : natPMF (halfDiracAdd a b) u =
    (if u = a then (1 / 2 : ℝ) else 0) + (if u = b then (1 / 2 : ℝ) else 0) := by
  rw [natPMF_def, measureReal_def, halfDiracAdd, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← natPMF_def,
    ← natPMF_def, natPMF_dirac, natPMF_dirac]
  by_cases hua : u = a <;> by_cases hub : u = b <;> norm_num [hua, hub]

private lemma lintegral_natCast_halfDiracAdd (a b : ℕ) :
    (∫⁻ m : ℕ, (m : ENNReal) ∂halfDiracAdd a b) = 2⁻¹ * (a : ENNReal) + 2⁻¹ * (b : ENNReal) := by
  rw [halfDiracAdd, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop), smul_eq_mul, smul_eq_mul]

private noncomputable def recSeq3 (s : ℕ → ℝ) (a0 a1 a2 a3 : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
  | m + 4 => (1 / s 0) * (recSeq3 s a0 a1 a2 a3 g m -
      (∑ x ∈ (Finset.Icc 1 (m + 3)).attach, s (m + 4 - x.1) * recSeq3 s a0 a1 a2 a3 g x.1) +
      g (m + 4))
termination_by n => n
decreasing_by
  · omega
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2

private lemma recSeq3_of_four_le (s : ℕ → ℝ) (a0 a1 a2 a3 : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    recSeq3 s a0 a1 a2 a3 g n = (1 / s 0) * (recSeq3 s a0 a1 a2 a3 g (n - 4) -
      (∑ k ∈ Finset.Icc 1 (n - 1), s (n - k) * recSeq3 s a0 a1 a2 a3 g k) + g n) := by
  obtain ⟨m, rfl⟩ : ∃ m, m + 4 = n := ⟨n - 4, by omega⟩
  conv_lhs => rw [recSeq3]
  rw [Finset.sum_attach _ fun k ↦ s (m + 4 - k) * recSeq3 s a0 a1 a2 a3 g k]; rfl

private noncomputable def recSeq2 (s w : ℕ → ℝ) (a0 a1 a2 : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => a0 | 1 => a1 | 2 => a2
  | m + 3 => (1 / s 1) * (recSeq2 s w a0 a1 a2 g m -
      (∑ x ∈ (Finset.Icc 1 (m + 2)).attach, s (m + 4 - x.1) * recSeq2 s w a0 a1 a2 g x.1) +
      g (m + 3) + w (m + 2) * a2)
termination_by n => n
decreasing_by
  · omega
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2

private lemma recSeq2_of_three_le (s w : ℕ → ℝ) (a0 a1 a2 : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    recSeq2 s w a0 a1 a2 g n = (1 / s 1) * (recSeq2 s w a0 a1 a2 g (n - 3) -
      (∑ k ∈ Finset.Icc 1 (n - 1), s (n + 1 - k) * recSeq2 s w a0 a1 a2 g k) +
      g n + w (n - 1) * a2) := by
  obtain ⟨m, rfl⟩ : ∃ m, m + 3 = n := ⟨n - 3, by omega⟩
  conv_lhs => rw [recSeq2]
  rw [Finset.sum_attach _ fun k ↦ s (m + 4 - k) * recSeq2 s w a0 a1 a2 g k]; rfl

/-! ### Part 1: Case $s_0 > 0$ — Recurrent Sequences and $3 \times 3$ Matrix System -/

/-- First recurrent coefficient sequence $\alpha_n$ for the $s_0 > 0$ survival representation. -/
noncomputable def biseasonalAlpha3 (μX μY : Measure ℕ) : ℕ → ℝ :=
  recSeq3 (natPMF (μX ∗ μY)) 1 0 0 (-1 / natPMF (μX ∗ μY) 0) fun _ ↦ 0

/-- Second recurrent coefficient sequence $\beta_n$ for the $s_0 > 0$ survival representation. -/
noncomputable def biseasonalBeta3 (μX μY : Measure ℕ) : ℕ → ℝ :=
  recSeq3 (natPMF (μX ∗ μY)) 0 1 0
    (-(natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) /
      natPMF (μX ∗ μY) 0)
    fun n ↦ natPMF μX (n - 1) * natPMF μY 0 + natPMF μX (n - 2) * natPMF μY 1

/-- Third recurrent coefficient sequence $\gamma_n$ for the $s_0 > 0$ survival representation. -/
noncomputable def biseasonalGamma3 (μX μY : Measure ℕ) : ℕ → ℝ :=
  recSeq3 (natPMF (μX ∗ μY)) 0 0 1
    (-(natCDF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) / natPMF (μX ∗ μY) 0)
    fun n ↦ natPMF μX (n - 2) * natPMF μY 0

/-- Fourth recurrent coefficient sequence $\delta_n$ for the $s_0 > 0$ survival representation. -/
noncomputable def biseasonalDelta3 (μX μY : Measure ℕ) : ℕ → ℝ :=
  recSeq3 (natPMF (μX ∗ μY)) 0 0 0 (1 / natPMF (μX ∗ μY) 0) fun _ ↦ 0

section Seq3API
variable (μX μY : Measure ℕ)
/-- Base value $\alpha_0 = 1$. -/
@[simp, grind =] theorem biseasonalAlpha3_zero : biseasonalAlpha3 μX μY 0 = 1 := by
  simp [biseasonalAlpha3, recSeq3]
/-- Base value $\alpha_1 = 0$. -/
@[simp, grind =] theorem biseasonalAlpha3_one : biseasonalAlpha3 μX μY 1 = 0 := by
  simp [biseasonalAlpha3, recSeq3]
/-- Base value $\alpha_2 = 0$. -/
@[simp, grind =] theorem biseasonalAlpha3_two : biseasonalAlpha3 μX μY 2 = 0 := by
  simp [biseasonalAlpha3, recSeq3]
/-- Base value $\alpha_3 = -1 / s_0$. -/
@[simp, grind =] theorem biseasonalAlpha3_three :
    biseasonalAlpha3 μX μY 3 = -1 / natPMF (μX ∗ μY) 0 := by simp [biseasonalAlpha3, recSeq3]
/-- Recurrence relation for `biseasonalAlpha3` when `4 ≤ n`. -/
@[simp, grind =] theorem biseasonalAlpha3_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    biseasonalAlpha3 μX μY n = (1 / natPMF (μX ∗ μY) 0) * (biseasonalAlpha3 μX μY (n - 4) -
      ∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalAlpha3 μX μY k) := by
  simp [biseasonalAlpha3, recSeq3_of_four_le _ _ _ _ _ _ hn]

/-- Base value $\beta_0 = 0$. -/
@[simp, grind =] theorem biseasonalBeta3_zero : biseasonalBeta3 μX μY 0 = 0 := by
  simp [biseasonalBeta3, recSeq3]
/-- Base value $\beta_1 = 1$. -/
@[simp, grind =] theorem biseasonalBeta3_one : biseasonalBeta3 μX μY 1 = 1 := by
  simp [biseasonalBeta3, recSeq3]
/-- Base value $\beta_2 = 0$. -/
@[simp, grind =] theorem biseasonalBeta3_two : biseasonalBeta3 μX μY 2 = 0 := by
  simp [biseasonalBeta3, recSeq3]
/-- Base value $\beta_3 = -(S(2) + \overline{X}(2) y_0 + \overline{X}(1) y_1) / s_0$. -/
@[simp, grind =] theorem biseasonalBeta3_three : biseasonalBeta3 μX μY 3 =
    -(natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) /
      natPMF (μX ∗ μY) 0 := by simp [biseasonalBeta3, recSeq3]
/-- Recurrence relation for `biseasonalBeta3` when `4 ≤ n`. -/
@[simp, grind =] theorem biseasonalBeta3_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    biseasonalBeta3 μX μY n = (1 / natPMF (μX ∗ μY) 0) * (biseasonalBeta3 μX μY (n - 4) -
      ∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalBeta3 μX μY k +
      natPMF μX (n - 1) * natPMF μY 0 + natPMF μX (n - 2) * natPMF μY 1) := by
  rw [biseasonalBeta3, recSeq3_of_four_le _ _ _ _ _ _ hn, ← add_assoc]

/-- Base value $\gamma_0 = 0$. -/
@[simp, grind =] theorem biseasonalGamma3_zero : biseasonalGamma3 μX μY 0 = 0 := by
  simp [biseasonalGamma3, recSeq3]
/-- Base value $\gamma_1 = 0$. -/
@[simp, grind =] theorem biseasonalGamma3_one : biseasonalGamma3 μX μY 1 = 0 := by
  simp [biseasonalGamma3, recSeq3]
/-- Base value $\gamma_2 = 1$. -/
@[simp, grind =] theorem biseasonalGamma3_two : biseasonalGamma3 μX μY 2 = 1 := by
  simp [biseasonalGamma3, recSeq3]
/-- Base value $\gamma_3 = -(S(1) + \overline{X}(1) y_0) / s_0$. -/
@[simp, grind =] theorem biseasonalGamma3_three : biseasonalGamma3 μX μY 3 =
    -(natCDF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) / natPMF (μX ∗ μY) 0 := by
  simp [biseasonalGamma3, recSeq3]
/-- Recurrence relation for `biseasonalGamma3` when `4 ≤ n`. -/
@[simp, grind =] theorem biseasonalGamma3_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    biseasonalGamma3 μX μY n = (1 / natPMF (μX ∗ μY) 0) * (biseasonalGamma3 μX μY (n - 4) -
      ∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalGamma3 μX μY k +
      natPMF μX (n - 2) * natPMF μY 0) := recSeq3_of_four_le _ _ _ _ _ _ hn

/-- Base value $\delta_0 = 0$. -/
@[simp, grind =] theorem biseasonalDelta3_zero : biseasonalDelta3 μX μY 0 = 0 := by
  simp [biseasonalDelta3, recSeq3]
/-- Base value $\delta_1 = 0$. -/
@[simp, grind =] theorem biseasonalDelta3_one : biseasonalDelta3 μX μY 1 = 0 := by
  simp [biseasonalDelta3, recSeq3]
/-- Base value $\delta_2 = 0$. -/
@[simp, grind =] theorem biseasonalDelta3_two : biseasonalDelta3 μX μY 2 = 0 := by
  simp [biseasonalDelta3, recSeq3]
/-- Base value $\delta_3 = 1 / s_0$. -/
@[simp, grind =] theorem biseasonalDelta3_three :
    biseasonalDelta3 μX μY 3 = 1 / natPMF (μX ∗ μY) 0 := by simp [biseasonalDelta3, recSeq3]
/-- Recurrence relation for `biseasonalDelta3` when `4 ≤ n`. -/
@[simp, grind =] theorem biseasonalDelta3_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    biseasonalDelta3 μX μY n = (1 / natPMF (μX ∗ μY) 0) * (biseasonalDelta3 μX μY (n - 4) -
      ∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalDelta3 μX μY k) := by
  simp [biseasonalDelta3, recSeq3_of_four_le _ _ _ _ _ _ hn]
end Seq3API

/-- The $3 \times 3$ difference system matrix at index `n` with row `i : Fin 3` equal to
$(\alpha_{n+i+1} - \alpha_n, \beta_{n+i+1} - \beta_n, \gamma_{n+i+1} - \gamma_n)$. -/
noncomputable def biseasonalSystemMatrix3 (μX μY : Measure ℕ) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i : Fin 3 ↦
    ![biseasonalAlpha3 μX μY (n + i.1 + 1) - biseasonalAlpha3 μX μY n,
      biseasonalBeta3 μX μY (n + i.1 + 1) - biseasonalBeta3 μX μY n,
      biseasonalGamma3 μX μY (n + i.1 + 1) - biseasonalGamma3 μX μY n]
/-- Defining formula for `biseasonalSystemMatrix3`. -/
theorem biseasonalSystemMatrix3_def (μX μY : Measure ℕ) (n : ℕ) :
    biseasonalSystemMatrix3 μX μY n = Matrix.of fun i : Fin 3 ↦
      ![biseasonalAlpha3 μX μY (n + i.1 + 1) - biseasonalAlpha3 μX μY n,
        biseasonalBeta3 μX μY (n + i.1 + 1) - biseasonalBeta3 μX μY n,
        biseasonalGamma3 μX μY (n + i.1 + 1) - biseasonalGamma3 μX μY n] := by rfl
/-- Entry `(i, j)` of `biseasonalSystemMatrix3`. -/
@[simp, grind =] theorem biseasonalSystemMatrix3_apply (μX μY : Measure ℕ) (n : ℕ) (i j : Fin 3) :
    biseasonalSystemMatrix3 μX μY n i j =
      ![biseasonalAlpha3 μX μY (n + i.1 + 1) - biseasonalAlpha3 μX μY n,
        biseasonalBeta3 μX μY (n + i.1 + 1) - biseasonalBeta3 μX μY n,
        biseasonalGamma3 μX μY (n + i.1 + 1) - biseasonalGamma3 μX μY n] j := by rfl

/-- The inhomogeneous difference vector
$(\delta_{n+1} - \delta_n, \delta_{n+2} - \delta_n, \delta_{n+3} - \delta_n)$. -/
noncomputable def biseasonalDeltaDiffVec3 (μX μY : Measure ℕ) (n : ℕ) : Fin 3 → ℝ :=
  fun i ↦ biseasonalDelta3 μX μY (n + i.1 + 1) - biseasonalDelta3 μX μY n
/-- Defining formula for `biseasonalDeltaDiffVec3`. -/
theorem biseasonalDeltaDiffVec3_def (μX μY : Measure ℕ) (n : ℕ) : biseasonalDeltaDiffVec3 μX μY n =
    fun i : Fin 3 ↦ biseasonalDelta3 μX μY (n + i.1 + 1) - biseasonalDelta3 μX μY n := by rfl
/-- Coordinate `i` of `biseasonalDeltaDiffVec3`. -/
@[simp, grind =] theorem biseasonalDeltaDiffVec3_apply (μX μY : Measure ℕ) (n : ℕ) (i : Fin 3) :
    biseasonalDeltaDiffVec3 μX μY n i =
      biseasonalDelta3 μX μY (n + i.1 + 1) - biseasonalDelta3 μX μY n := by rfl

section System3
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Explicit expression for $\varphi(3)$ in terms of $\varphi(0), \varphi(1), \varphi(2)$ and
$4 - \mathbb{E}S$ when $s_0 > 0$ and $\mathbb{E}S < 4$. -/
theorem biseasonalSurvivalProb_two_three_of_pos_zero (hs0 : 0 < natPMF (μX ∗ μY) 0)
    (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 3 =
      (-biseasonalSurvivalProb μX μY 2 0 -
        (natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 -
        (natCDF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) * biseasonalSurvivalProb μX μY 2 2 +
        4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) / natPMF (μX ∗ μY) 0 := by
  have hinit := initial_biseasonalSurvivalProb_eq_four_sub_integral hnet
  rw [sum_Icc_one_three] at hinit; dsimp at hinit
  rw [natCDF_zero] at hinit; rw [eq_div_iff hs0.ne']; linarith

/-- Explicit recurrence for $\varphi(u)$ (`4 ≤ u`) at income rate `2` when $s_0 > 0$. -/
theorem biseasonalSurvivalProb_two_of_four_le_of_pos_zero (hs0 : 0 < natPMF (μX ∗ μY) 0)
    {u : ℕ} (hu : 4 ≤ u) :
    biseasonalSurvivalProb μX μY 2 u = (1 / natPMF (μX ∗ μY) 0) *
      (biseasonalSurvivalProb μX μY 2 (u - 4) +
        (natPMF μX (u - 1) * natPMF μY 0 + natPMF μX (u - 2) * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        natPMF μX (u - 2) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          natPMF (μX ∗ μY) (u - k) * biseasonalSurvivalProb μX μY 2 k) := by
  have hsys := natPMF_conv_zero_mul_biseasonalSurvivalProb μX μY hu
  have hcomm : ∑ k ∈ Finset.Icc 1 (u - 1),
        biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u - k) =
      ∑ k ∈ Finset.Icc 1 (u - 1), natPMF (μX ∗ μY) (u - k) * biseasonalSurvivalProb μX μY 2 k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm] at hsys; have hs0' := hs0.ne'; field_simp [hs0']; linarith

/-- Linear representation $\varphi(n) = \alpha_n \varphi(0) + \beta_n \varphi(1) +
\gamma_n \varphi(2) + \delta_n (4 - \mathbb{E}S)$ for all $n \in \mathbb{N}$ when $s_0 > 0$ and
$\mathbb{E}S < 4$. -/
theorem biseasonalSurvivalProb_two_eq_linear3 (hs0 : 0 < natPMF (μX ∗ μY) 0)
    (hnet : HasNetProfitCondition μX μY) (n : ℕ) :
    biseasonalSurvivalProb μX μY 2 n =
      biseasonalAlpha3 μX μY n * biseasonalSurvivalProb μX μY 2 0 +
        biseasonalBeta3 μX μY n * biseasonalSurvivalProb μX μY 2 1 +
        biseasonalGamma3 μX μY n * biseasonalSurvivalProb μX μY 2 2 +
        biseasonalDelta3 μX μY n * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | rfl | hn4
    · simp
    · simp
    · simp
    · rw [biseasonalSurvivalProb_two_three_of_pos_zero hs0 hnet, biseasonalAlpha3_three,
        biseasonalBeta3_three, biseasonalGamma3_three, biseasonalDelta3_three]; ring
    · rw [biseasonalSurvivalProb_two_of_four_le_of_pos_zero hs0 hn4,
        biseasonalAlpha3_of_four_le μX μY hn4, biseasonalBeta3_of_four_le μX μY hn4,
        biseasonalGamma3_of_four_le μX μY hn4, biseasonalDelta3_of_four_le μX μY hn4,
        ih (n - 4) (by omega)]
      have hsum : ∑ k ∈ Finset.Icc 1 (n - 1),
            natPMF (μX ∗ μY) (n - k) * biseasonalSurvivalProb μX μY 2 k =
          (∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalAlpha3 μX μY k) *
            biseasonalSurvivalProb μX μY 2 0 +
          (∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalBeta3 μX μY k) *
            biseasonalSurvivalProb μX μY 2 1 +
          (∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalGamma3 μX μY k) *
            biseasonalSurvivalProb μX μY 2 2 +
          (∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n - k) * biseasonalDelta3 μX μY k) *
            (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [ih k (by have := (Finset.mem_Icc.mp hk).2; omega)]; ring
      rw [hsum]; ring

/-- The $3 \times 3$ matrix difference equation for $(\varphi(0), \varphi(1), \varphi(2))$ when
$s_0 > 0$ and $\mathbb{E}S < 4$. -/
theorem biseasonalSystemMatrix3_mulVec_add_eq (hs0 : 0 < natPMF (μX ∗ μY) 0)
    (hnet : HasNetProfitCondition μX μY) (n : ℕ) :
    biseasonalSystemMatrix3 μX μY n *ᵥ
        ![biseasonalSurvivalProb μX μY 2 0, biseasonalSurvivalProb μX μY 2 1,
          biseasonalSurvivalProb μX μY 2 2] +
      (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) • biseasonalDeltaDiffVec3 μX μY n =
    ![biseasonalSurvivalProb μX μY 2 (n + 1) - biseasonalSurvivalProb μX μY 2 n,
      biseasonalSurvivalProb μX μY 2 (n + 2) - biseasonalSurvivalProb μX μY 2 n,
      biseasonalSurvivalProb μX μY 2 (n + 3) - biseasonalSurvivalProb μX μY 2 n] := by
  have hrow (i : Fin 3) : (biseasonalSystemMatrix3 μX μY n *ᵥ
      ![biseasonalSurvivalProb μX μY 2 0, biseasonalSurvivalProb μX μY 2 1,
        biseasonalSurvivalProb μX μY 2 2] +
      (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) • biseasonalDeltaDiffVec3 μX μY n) i =
      biseasonalSurvivalProb μX μY 2 (n + i.1 + 1) - biseasonalSurvivalProb μX μY 2 n := by
    norm_num [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      biseasonalSystemMatrix3_apply, biseasonalDeltaDiffVec3_apply]
    rw [biseasonalSurvivalProb_two_eq_linear3 hs0 hnet (n + i.1 + 1),
      biseasonalSurvivalProb_two_eq_linear3 hs0 hnet n]; ring
  refine funext (Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    simp [hrow, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.add_assoc]

/-- Every fixed-lag survival probability difference $\varphi(n + k) - \varphi(n)$ converges to `0`
as $n \to \infty$. -/
theorem tendsto_biseasonalSurvivalProb_two_sub_atTop (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦ biseasonalSurvivalProb μX μY 2 (n + k) - biseasonalSurvivalProb μX μY 2 n)
      atTop (𝓝 0) := by
  have hlim := tendsto_biseasonalSurvivalProb_atTop μX μY 2
  simpa only [Function.comp_apply, sub_self] using (hlim.comp (tendsto_add_atTop_nat k)).sub hlim

end System3

/-- Process-level $3 \times 3$ matrix difference equation for any bi-seasonal claim sequence `Z`
on a probability space `(Ω, P)` when $s_0 > 0$ and $\mathbb{E}S < 4$. -/
theorem IsBiseasonalClaimSeq.systemMatrix3_mulVec_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : IsBiseasonalClaimSeq Z μX μY P) (hs0 : 0 < natPMF (μX ∗ μY) 0)
    (hnet : HasNetProfitCondition μX μY) (n : ℕ) :
    biseasonalSystemMatrix3 μX μY n *ᵥ
        ![P.real (biseasonalSurvivalEvent 0 2 Z), P.real (biseasonalSurvivalEvent 1 2 Z),
          P.real (biseasonalSurvivalEvent 2 2 Z)] +
      (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) • biseasonalDeltaDiffVec3 μX μY n =
    ![P.real (biseasonalSurvivalEvent (n + 1) 2 Z) - P.real (biseasonalSurvivalEvent n 2 Z),
      P.real (biseasonalSurvivalEvent (n + 2) 2 Z) - P.real (biseasonalSurvivalEvent n 2 Z),
      P.real (biseasonalSurvivalEvent (n + 3) 2 Z) - P.real (biseasonalSurvivalEvent n 2 Z)] := by
  obtain ⟨_, _⟩ := isProbabilityMeasure_of_isBiseasonalClaimSeq hZ
  simp_rw [hZ.measureReal_survivalEvent]; exact biseasonalSystemMatrix3_mulVec_add_eq hs0 hnet n

/-! ### Principal Determinant $D_n$ and Conjecture 1 -/

/-- Principal determinant $D_n = \det(\mathrm{biseasonalSystemMatrix3}\;\mu_X\;\mu_Y\;n)$ of the
$3 \times 3$ survival difference system. -/
noncomputable def biseasonalSystemDet3 (μX μY : Measure ℕ) (n : ℕ) : ℝ :=
  (biseasonalSystemMatrix3 μX μY n).det
/-- Defining formula for `biseasonalSystemDet3`. -/
theorem biseasonalSystemDet3_def (μX μY : Measure ℕ) (n : ℕ) :
    biseasonalSystemDet3 μX μY n = (biseasonalSystemMatrix3 μX μY n).det := by rfl

/-- Closed-form identity $D_0 = (-1 - 1 / s_0) + \beta_3 + \gamma_3$ at $n = 0$. -/
theorem biseasonalSystemDet3_zero_eq (μX μY : Measure ℕ) :
    biseasonalSystemDet3 μX μY 0 =
      (-1 - 1 / natPMF (μX ∗ μY) 0) + biseasonalBeta3 μX μY 3 + biseasonalGamma3 μX μY 3 := by
  rw [biseasonalSystemDet3_def, Matrix.det_fin_three]
  norm_num [biseasonalSystemMatrix3_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

section Det3Bounds
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Unconditional upper bound $D_0 \le -4$ whenever $s_0 > 0$. -/
theorem biseasonalSystemDet3_zero_le_neg_four (hs0 : 0 < natPMF (μX ∗ μY) 0) :
    biseasonalSystemDet3 μX μY 0 ≤ -4 := by
  rw [biseasonalSystemDet3_zero_eq, biseasonalBeta3_three, biseasonalGamma3_three, neg_div, neg_div]
  have h1 : 1 ≤ 1 / natPMF (μX ∗ μY) 0 := one_le_one_div hs0 (natPMF_le_one (μX ∗ μY) 0)
  have hS1 : natPMF (μX ∗ μY) 0 ≤ natCDF (μX ∗ μY) 1 := by
    simpa only [natCDF_zero] using natCDF_mono (μX ∗ μY) (by decide : 0 ≤ 1)
  have hS2 : natPMF (μX ∗ μY) 0 ≤ natCDF (μX ∗ μY) 2 := by
    simpa only [natCDF_zero] using natCDF_mono (μX ∗ μY) (by decide : 0 ≤ 2)
  have hb : 1 ≤ (natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) /
      natPMF (μX ∗ μY) 0 := (one_le_div hs0).mpr <| by
    linarith [mul_nonneg (natTail_nonneg μX 2) (natPMF_nonneg μY 0),
      mul_nonneg (natTail_nonneg μX 1) (natPMF_nonneg μY 1)]
  have hg : 1 ≤ (natCDF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) / natPMF (μX ∗ μY) 0 :=
    (one_le_div hs0).mpr <| by linarith [mul_nonneg (natTail_nonneg μX 1) (natPMF_nonneg μY 0)]
  linarith

/-- Unconditional upper bound $D_0 \le -1$ whenever $s_0 > 0$. -/
theorem biseasonalSystemDet3_zero_le_neg_one (hs0 : 0 < natPMF (μX ∗ μY) 0) :
    biseasonalSystemDet3 μX μY 0 ≤ -1 :=
  (biseasonalSystemDet3_zero_le_neg_four hs0).trans (by norm_num)

/-- At $n = 0$, the principal determinant $D_0$ is nonzero whenever $s_0 > 0$. -/
theorem biseasonalSystemDet3_zero_ne_zero (hs0 : 0 < natPMF (μX ∗ μY) 0) :
    biseasonalSystemDet3 μX μY 0 ≠ 0 :=
  ((biseasonalSystemDet3_zero_le_neg_one hs0).trans_lt (by norm_num)).ne

/-- Unconditional lower bound $4 \le D_1$ whenever $s_0 > 0$. -/
theorem four_le_biseasonalSystemDet3_one (hs0 : 0 < natPMF (μX ∗ μY) 0) :
    4 ≤ biseasonalSystemDet3 μX μY 1 := by
  let s0 := natPMF (μX ∗ μY) 0
  have hs0' : s0 ≠ 0 := hs0.ne'; have hs0_le : s0 ≤ 1 := natPMF_le_one (μX ∗ μY) 0
  have hdet : biseasonalSystemDet3 μX μY 1 =
      biseasonalAlpha3 μX μY 3 * (biseasonalBeta3 μX μY 4 + biseasonalGamma3 μX μY 4 - 1) -
        biseasonalAlpha3 μX μY 4 * (biseasonalBeta3 μX μY 3 + biseasonalGamma3 μX μY 3 - 1) := by
    rw [biseasonalSystemDet3_def, Matrix.det_fin_three]
    simp only [biseasonalSystemMatrix3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [-biseasonalAlpha3_of_four_le, -biseasonalBeta3_of_four_le,
      -biseasonalGamma3_of_four_le]; ring
  have ha4 : biseasonalAlpha3 μX μY 4 = (s0 + natPMF (μX ∗ μY) 1) / s0 ^ 2 := by
    rw [biseasonalAlpha3_of_four_le μX μY (by decide), show (4 - 4 : ℕ) = 0 from rfl,
      show (4 - 1 : ℕ) = 3 from rfl, sum_Icc_one_three]
    simp only [biseasonalAlpha3_zero, biseasonalAlpha3_one, biseasonalAlpha3_two,
      biseasonalAlpha3_three, mul_zero, add_zero, zero_add]
    change (1 / s0) * (1 - natPMF (μX ∗ μY) 1 * (-1 / s0)) = _; field_simp [hs0']; ring
  have hb4 : biseasonalBeta3 μX μY 4 =
      (-(natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) -
        natPMF (μX ∗ μY) 1 * biseasonalBeta3 μX μY 3) / s0 := by
    rw [biseasonalBeta3_of_four_le μX μY (by decide), show (4 - 4 : ℕ) = 0 from rfl,
      show (4 - 1 : ℕ) = 3 from rfl, show (4 - 2 : ℕ) = 2 from rfl, sum_Icc_one_three]
    simp only [biseasonalBeta3_zero, biseasonalBeta3_one, biseasonalBeta3_two, mul_one, mul_zero,
      add_zero]
    change (1 / s0) * (0 - (natPMF (μX ∗ μY) 3 + natPMF (μX ∗ μY) 1 * biseasonalBeta3 μX μY 3) +
      natPMF μX 3 * natPMF μY 0 + natPMF μX 2 * natPMF μY 1) = _; ring
  have hg4 : biseasonalGamma3 μX μY 4 =
      (-(natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0) -
        natPMF (μX ∗ μY) 1 * biseasonalGamma3 μX μY 3) / s0 := by
    rw [biseasonalGamma3_of_four_le μX μY (by decide), show (4 - 4 : ℕ) = 0 from rfl,
      show (4 - 1 : ℕ) = 3 from rfl, show (4 - 2 : ℕ) = 2 from rfl, sum_Icc_one_three]
    simp only [biseasonalGamma3_zero, biseasonalGamma3_one, biseasonalGamma3_two, mul_one, mul_zero,
      zero_add]
    change (1 / s0) * (0 - (natPMF (μX ∗ μY) 2 + natPMF (μX ∗ μY) 1 * biseasonalGamma3 μX μY 3) +
      natPMF μX 2 * natPMF μY 0) = _; ring
  have hmul : s0 ^ 2 * biseasonalSystemDet3 μX μY 1 =
      (natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) +
        (natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0) +
        (natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) +
        (natCDF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) + 2 * s0 + natPMF (μX ∗ μY) 1 := by
    rw [hdet, ha4, hb4, hg4, biseasonalAlpha3_three, biseasonalBeta3_three, biseasonalGamma3_three]
    field_simp [hs0']; ring
  obtain ⟨hsub3, hsub2⟩ := conv_sub_nonneg μX μY
  have hS1 : s0 ≤ natCDF (μX ∗ μY) 1 := by
    simpa only [s0, natCDF_zero] using natCDF_mono (μX ∗ μY) (by decide : 0 ≤ 1)
  have hS2 : s0 ≤ natCDF (μX ∗ μY) 2 := by
    simpa only [s0, natCDF_zero] using natCDF_mono (μX ∗ μY) (by decide : 0 ≤ 2)
  have hsq : s0 ^ 2 * 4 ≤ s0 ^ 2 * biseasonalSystemDet3 μX μY 1 := by
    nlinarith [mul_nonneg (natTail_nonneg μX 2) (natPMF_nonneg μY 0),
      mul_nonneg (natTail_nonneg μX 1) (natPMF_nonneg μY 1),
      mul_nonneg (natTail_nonneg μX 1) (natPMF_nonneg μY 0), natPMF_nonneg (μX ∗ μY) 1]
  exact le_of_mul_le_mul_left hsq (sq_pos_of_pos hs0)

/-- Unconditional lower bound $1 \le D_1$ whenever $s_0 > 0$. -/
theorem one_le_biseasonalSystemDet3_one (hs0 : 0 < natPMF (μX ∗ μY) 0) :
    1 ≤ biseasonalSystemDet3 μX μY 1 :=
  (by norm_num : (1 : ℝ) ≤ 4).trans (four_le_biseasonalSystemDet3_one hs0)

/-- At $n = 1$, the principal determinant $D_1$ is nonzero whenever $s_0 > 0$. -/
theorem biseasonalSystemDet3_one_ne_zero (hs0 : 0 < natPMF (μX ∗ μY) 0) :
    biseasonalSystemDet3 μX μY 1 ≠ 0 :=
  ((by norm_num : (0 : ℝ) < 1).trans_le (one_le_biseasonalSystemDet3_one hs0)).ne'

end Det3Bounds

/-- Explicit non-degenerate probability measure $\mu_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$
satisfying $s_0 > 0$ and $\mathbb{E}S < 4$, for which $D_0 < 1$ and $-1 < D_1$ under 0-based
indexing. -/
theorem exists_biseasonalSystemDet3_con1_parity_swapped :
    ∃ μ₀ : Measure ℕ, IsProbabilityMeasure μ₀ ∧ 0 < natPMF μ₀ 0 ∧ 0 < natPMF μ₀ 2 ∧
      0 < natPMF (μ₀ ∗ μ₀) 0 ∧ HasNetProfitCondition μ₀ μ₀ ∧
      biseasonalSystemDet3 μ₀ μ₀ 0 < 1 ∧ -1 < biseasonalSystemDet3 μ₀ μ₀ 1 := by
  let μ₀ := halfDiracAdd 0 2
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_halfDiracAdd 0 2
  have hp0 : natPMF μ₀ 0 = 1 / 2 := by rw [natPMF_halfDiracAdd]; norm_num
  have hp2 : natPMF μ₀ 2 = 1 / 2 := by rw [natPMF_halfDiracAdd]; norm_num
  have hs0 : 0 < natPMF (μ₀ ∗ μ₀) 0 := by rw [natPMF_conv_zero, hp0]; norm_num
  have hnet : HasNetProfitCondition μ₀ μ₀ := by
    rw [hasNetProfitCondition_def, lintegral_natCast_conv, lintegral_natCast_halfDiracAdd,
      CharP.cast_eq_zero, mul_zero, zero_add, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    norm_num
  exact ⟨μ₀, inferInstance, by linarith, by linarith, hs0, hnet,
    by linarith [biseasonalSystemDet3_zero_le_neg_four hs0],
    by linarith [four_le_biseasonalSystemDet3_one hs0]⟩

/-- Parity-repaired open determinant conjecture for a fixed law pair $(\mu_X, \mu_Y)$:
$D_{2n+2} \le D_{2n} \le -1$ and $1 \le D_{2n+1} \le D_{2n+3}$ for all $n \in \mathbb{N}$. -/
def BiseasonalSystemDet3ConjectureFor (μX μY : Measure ℕ) : Prop :=
  ∀ n : ℕ, biseasonalSystemDet3 μX μY (2 * n + 2) ≤ biseasonalSystemDet3 μX μY (2 * n) ∧
    biseasonalSystemDet3 μX μY (2 * n) ≤ -1 ∧ 1 ≤ biseasonalSystemDet3 μX μY (2 * n + 1) ∧
    biseasonalSystemDet3 μX μY (2 * n + 1) ≤ biseasonalSystemDet3 μX μY (2 * n + 3)
/-- Defining equality for `BiseasonalSystemDet3ConjectureFor`. -/
theorem biseasonalSystemDet3ConjectureFor_def (μX μY : Measure ℕ) :
    BiseasonalSystemDet3ConjectureFor μX μY = ∀ n : ℕ,
      biseasonalSystemDet3 μX μY (2 * n + 2) ≤ biseasonalSystemDet3 μX μY (2 * n) ∧
        biseasonalSystemDet3 μX μY (2 * n) ≤ -1 ∧ 1 ≤ biseasonalSystemDet3 μX μY (2 * n + 1) ∧
        biseasonalSystemDet3 μX μY (2 * n + 1) ≤ biseasonalSystemDet3 μX μY (2 * n + 3) := by rfl
/-- Logical unfolding equivalence for `BiseasonalSystemDet3ConjectureFor`. -/
@[simp, grind =] theorem biseasonalSystemDet3ConjectureFor_iff (μX μY : Measure ℕ) :
    BiseasonalSystemDet3ConjectureFor μX μY ↔ ∀ n : ℕ,
      biseasonalSystemDet3 μX μY (2 * n + 2) ≤ biseasonalSystemDet3 μX μY (2 * n) ∧
        biseasonalSystemDet3 μX μY (2 * n) ≤ -1 ∧ 1 ≤ biseasonalSystemDet3 μX μY (2 * n + 1) ∧
        biseasonalSystemDet3 μX μY (2 * n + 1) ≤ biseasonalSystemDet3 μX μY (2 * n + 3) := by rfl

/-- Universal parity-repaired determinant conjecture across all probability measure pairs on `ℕ`
with $s_0 > 0$. -/
def BiseasonalSystemDet3Conjecture : Prop :=
  ∀ μX μY : Measure ℕ, IsProbabilityMeasure μX → IsProbabilityMeasure μY →
    0 < natPMF (μX ∗ μY) 0 → BiseasonalSystemDet3ConjectureFor μX μY
/-- Defining equality for `BiseasonalSystemDet3Conjecture`. -/
theorem biseasonalSystemDet3Conjecture_def : BiseasonalSystemDet3Conjecture =
    ∀ μX μY : Measure ℕ, IsProbabilityMeasure μX → IsProbabilityMeasure μY →
      0 < natPMF (μX ∗ μY) 0 → BiseasonalSystemDet3ConjectureFor μX μY := by rfl
/-- Logical unfolding equivalence for `BiseasonalSystemDet3Conjecture`. -/
@[simp, grind =] theorem biseasonalSystemDet3Conjecture_iff : BiseasonalSystemDet3Conjecture ↔
    ∀ μX μY : Measure ℕ, IsProbabilityMeasure μX → IsProbabilityMeasure μY →
      0 < natPMF (μX ∗ μY) 0 → BiseasonalSystemDet3ConjectureFor μX μY := by rfl

/-- Under `BiseasonalSystemDet3ConjectureFor μX μY`, every principal determinant $D_n \ne 0$. -/
theorem BiseasonalSystemDet3ConjectureFor.det_ne_zero {μX μY : Measure ℕ}
    (h : BiseasonalSystemDet3ConjectureFor μX μY) (n : ℕ) :
    biseasonalSystemDet3 μX μY n ≠ 0 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · linarith [(h k).2.1]
  · linarith [(h k).2.2.1]

/-- Under `BiseasonalSystemDet3ConjectureFor μX μY`, every $3 \times 3$ system matrix is a unit. -/
theorem BiseasonalSystemDet3ConjectureFor.isUnit_matrix {μX μY : Measure ℕ}
    (h : BiseasonalSystemDet3ConjectureFor μX μY) (n : ℕ) :
    IsUnit (biseasonalSystemMatrix3 μX μY n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.det_ne_zero n))

/-- Conditional non-vanishing of $D_n$ assuming `BiseasonalSystemDet3Conjecture`. -/
theorem biseasonalSystemDet3_ne_zero_of_conjecture {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (hs0 : 0 < natPMF (μX ∗ μY) 0)
    (h : BiseasonalSystemDet3Conjecture) (n : ℕ) : biseasonalSystemDet3 μX μY n ≠ 0 :=
  (h μX μY inferInstance inferInstance hs0).det_ne_zero n

/-- Conditional invertibility of the $3 \times 3$ system matrix under
`BiseasonalSystemDet3Conjecture`. -/
theorem isUnit_biseasonalSystemMatrix3_of_conjecture {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (hs0 : 0 < natPMF (μX ∗ μY) 0)
    (h : BiseasonalSystemDet3Conjecture) (n : ℕ) : IsUnit (biseasonalSystemMatrix3 μX μY n) :=
  (h μX μY inferInstance inferInstance hs0).isUnit_matrix n

private lemma natCDF_dirac_zero (u : ℕ) : natCDF (Measure.dirac 0) u = 1 := by
  induction u with
  | zero => rw [natCDF_zero, natPMF_dirac]; rfl
  | succ u ih => rw [natCDF_succ, ih, natPMF_dirac]; simp

private lemma recSeq3_dirac_zero_add_four (a0 a1 a2 a3 : ℝ) {g : ℕ → ℝ} (n : ℕ)
    (hg : g (n + 4) = 0) :
    recSeq3 (natPMF (Measure.dirac 0 ∗ Measure.dirac 0)) a0 a1 a2 a3 g (n + 4) =
      recSeq3 (natPMF (Measure.dirac 0 ∗ Measure.dirac 0)) a0 a1 a2 a3 g n := by
  rw [recSeq3_of_four_le _ _ _ _ _ _ (by omega), hg, Measure.conv_dirac_zero, natPMF_dirac 0 0]
  have hsum : ∑ k ∈ Finset.Icc 1 (n + 4 - 1),
      natPMF (Measure.dirac 0) (n + 4 - k) * recSeq3 (natPMF (Measure.dirac 0)) a0 a1 a2 a3 g k =
      0 := Finset.sum_eq_zero fun k hk ↦ by
    have hne : n + 4 - k ≠ 0 := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [natPMF_dirac]; simp only [hne, ↓reduceIte, zero_mul]
  rw [hsum]; norm_num

/-- Unconditional verification of `BiseasonalSystemDet3ConjectureFor` for degenerate zero claims
$(\delta_0, \delta_0)$, where $D_{2n} = -4$ and $D_{2n+1} = 4$ for all $n \in \mathbb{N}$. -/
theorem biseasonalSystemDet3ConjectureFor_dirac_zero :
    BiseasonalSystemDet3ConjectureFor (Measure.dirac 0) (Measure.dirac 0) := by
  have ha3 : biseasonalAlpha3 (Measure.dirac 0) (Measure.dirac 0) 3 = -1 := by
    rw [biseasonalAlpha3_three, Measure.conv_dirac_zero, natPMF_dirac]; norm_num
  have hb3 : biseasonalBeta3 (Measure.dirac 0) (Measure.dirac 0) 3 = -1 := by
    rw [biseasonalBeta3_three, Measure.conv_dirac_zero, natCDF_dirac_zero, natTail_def,
      natTail_def, natCDF_dirac_zero, natCDF_dirac_zero, natPMF_dirac 0 0]; norm_num
  have hg3 : biseasonalGamma3 (Measure.dirac 0) (Measure.dirac 0) 3 = -1 := by
    rw [biseasonalGamma3_three, Measure.conv_dirac_zero, natCDF_dirac_zero, natTail_def,
      natCDF_dirac_zero, natPMF_dirac 0 0]; norm_num
  have ha (m : ℕ) : biseasonalAlpha3 (Measure.dirac 0) (Measure.dirac 0) (m + 4) =
      biseasonalAlpha3 (Measure.dirac 0) (Measure.dirac 0) m :=
    recSeq3_dirac_zero_add_four _ _ _ _ m rfl
  have hb (m : ℕ) : biseasonalBeta3 (Measure.dirac 0) (Measure.dirac 0) (m + 4) =
      biseasonalBeta3 (Measure.dirac 0) (Measure.dirac 0) m :=
    recSeq3_dirac_zero_add_four _ _ _ _ m (by simp [natPMF_dirac])
  have hg (m : ℕ) : biseasonalGamma3 (Measure.dirac 0) (Measure.dirac 0) (m + 4) =
      biseasonalGamma3 (Measure.dirac 0) (Measure.dirac 0) m :=
    recSeq3_dirac_zero_add_four _ _ _ _ m (by simp [natPMF_dirac])
  have hper (m : ℕ) : biseasonalSystemDet3 (Measure.dirac 0) (Measure.dirac 0) (m + 4) =
      biseasonalSystemDet3 (Measure.dirac 0) (Measure.dirac 0) m := by
    rw [biseasonalSystemDet3_def, biseasonalSystemDet3_def]; congr 1; ext i j
    rw [biseasonalSystemMatrix3_apply, biseasonalSystemMatrix3_apply,
      show m + 4 + i.1 + 1 = (m + i.1 + 1) + 4 by omega, ha, hb, hg, ha, hb, hg]
  have ⟨hd0, hd1, hd2, hd3⟩ :
      biseasonalSystemDet3 (Measure.dirac 0) (Measure.dirac 0) 0 = -4 ∧
        biseasonalSystemDet3 (Measure.dirac 0) (Measure.dirac 0) 1 = 4 ∧
        biseasonalSystemDet3 (Measure.dirac 0) (Measure.dirac 0) 2 = -4 ∧
        biseasonalSystemDet3 (Measure.dirac 0) (Measure.dirac 0) 3 = 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [biseasonalSystemDet3_def, Matrix.det_fin_three]
      norm_num [-biseasonalAlpha3_of_four_le, -biseasonalBeta3_of_four_le,
        -biseasonalGamma3_of_four_le, biseasonalSystemMatrix3_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, ha3, hb3, hg3, ha 0, ha 1, ha 2, hb 0, hb 1, hb 2, hg 0, hg 1, hg 2]
  have hval : ∀ k : ℕ, biseasonalSystemDet3 (Measure.dirac 0) (Measure.dirac 0) k =
      if k % 2 = 0 then -4 else 4 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with
        rfl | rfl | rfl | rfl | hk4
      · exact hd0
      · exact hd1
      · exact hd2
      · exact hd3
      · rw [show k = (k - 4) + 4 by omega, hper, ih (k - 4) (by omega),
          show ((k - 4) + 4) % 2 = (k - 4) % 2 by omega]
  intro n
  rw [hval, hval, hval, hval, show 2 * n % 2 = 0 by omega, show (2 * n + 2) % 2 = 0 by omega,
    show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 3) % 2 = 1 by omega]; norm_num

/-! ### Part 2: Case $s_0 = 0, s_1 > 0$ — Denominator, Sequences, and $2 \times 2$ System -/

section Remark3
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- When $s_0 = 0$, the denominator $s_1 + \overline{X}(1) y_0$ simplifies to $y_0 + x_0 y_1$. -/
theorem natPMF_conv_one_add_natTail_one_mul_eq (hs0 : natPMF (μX ∗ μY) 0 = 0) :
    natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0 =
      natPMF μY 0 + natPMF μX 0 * natPMF μY 1 := by
  have h0 := natPMF_conv_zero μX μY
  rw [hs0] at h0; rw [natPMF_conv_one μX μY, natTail_one μX]; linarith

/-- When $s_0 = 0$ and $s_1 > 0$, the denominator $s_1 + \overline{X}(1) y_0$ is positive. -/
theorem natPMF_conv_one_add_natTail_one_mul_pos (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) :
    0 < natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0 := by
  rw [natPMF_conv_one_add_natTail_one_mul_eq hs0]
  linarith [natPMF_conv_one μX μY,
    mul_le_mul_of_nonneg_right (natPMF_le_one μX 1) (natPMF_nonneg μY 0)]

end Remark3

/-- First recurrent coefficient sequence $\overline{\alpha}_n$ for $s_0 = 0, s_1 > 0$. -/
noncomputable def biseasonalAlpha2 (μX μY : Measure ℕ) : ℕ → ℝ :=
  recSeq2 (natPMF (μX ∗ μY)) (fun k ↦ natPMF μX k * natPMF μY 0) 1 0
    (-1 / (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0)) fun _ ↦ 0

/-- Second recurrent coefficient sequence $\overline{\beta}_n$ for $s_0 = 0, s_1 > 0$. -/
noncomputable def biseasonalBeta2 (μX μY : Measure ℕ) : ℕ → ℝ :=
  recSeq2 (natPMF (μX ∗ μY)) (fun k ↦ natPMF μX k * natPMF μY 0) 0 1
    (-(natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) /
      (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0))
    fun n ↦ natPMF μX n * natPMF μY 0 + natPMF μX (n - 1) * natPMF μY 1

/-- Third recurrent coefficient sequence $\overline{\delta}_n$ for $s_0 = 0, s_1 > 0$. -/
noncomputable def biseasonalDelta2 (μX μY : Measure ℕ) : ℕ → ℝ :=
  recSeq2 (natPMF (μX ∗ μY)) (fun k ↦ natPMF μX k * natPMF μY 0) 0 0
    (1 / (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0)) fun _ ↦ 0

section Seq2API
variable (μX μY : Measure ℕ)
/-- Base value $\overline{\alpha}_0 = 1$. -/
@[simp, grind =] theorem biseasonalAlpha2_zero : biseasonalAlpha2 μX μY 0 = 1 := by
  simp [biseasonalAlpha2, recSeq2]
/-- Base value $\overline{\alpha}_1 = 0$. -/
@[simp, grind =] theorem biseasonalAlpha2_one : biseasonalAlpha2 μX μY 1 = 0 := by
  simp [biseasonalAlpha2, recSeq2]
/-- Base value $\overline{\alpha}_2 = -1 / (s_1 + \overline{X}(1) y_0)$. -/
@[simp, grind =] theorem biseasonalAlpha2_two :
    biseasonalAlpha2 μX μY 2 = -1 / (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) := by
  simp [biseasonalAlpha2, recSeq2]
/-- Recurrence relation for `biseasonalAlpha2` when `3 ≤ n`. -/
@[simp, grind =] theorem biseasonalAlpha2_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    biseasonalAlpha2 μX μY n = (1 / natPMF (μX ∗ μY) 1) * (biseasonalAlpha2 μX μY (n - 3) -
      ∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n + 1 - k) * biseasonalAlpha2 μX μY k +
      natPMF μX (n - 1) * natPMF μY 0 * biseasonalAlpha2 μX μY 2) := by
  rw [biseasonalAlpha2_two]; rw [biseasonalAlpha2, recSeq2_of_three_le _ _ _ _ _ _ hn, add_zero]

/-- Base value $\overline{\beta}_0 = 0$. -/
@[simp, grind =] theorem biseasonalBeta2_zero : biseasonalBeta2 μX μY 0 = 0 := by
  simp [biseasonalBeta2, recSeq2]
/-- Base value $\overline{\beta}_1 = 1$. -/
@[simp, grind =] theorem biseasonalBeta2_one : biseasonalBeta2 μX μY 1 = 1 := by
  simp [biseasonalBeta2, recSeq2]
/-- Base value $\overline{\beta}_2 = -(S(2) + \overline{X}(2) y_0 + \overline{X}(1) y_1) /
(s_1 + \overline{X}(1) y_0)$. -/
@[simp, grind =] theorem biseasonalBeta2_two : biseasonalBeta2 μX μY 2 =
    -(natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) /
      (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) := by simp [biseasonalBeta2, recSeq2]
/-- Recurrence relation for `biseasonalBeta2` when `3 ≤ n`. -/
@[simp, grind =] theorem biseasonalBeta2_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    biseasonalBeta2 μX μY n = (1 / natPMF (μX ∗ μY) 1) * (biseasonalBeta2 μX μY (n - 3) -
      ∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n + 1 - k) * biseasonalBeta2 μX μY k +
      natPMF μX n * natPMF μY 0 + natPMF μX (n - 1) * natPMF μY 1 +
      natPMF μX (n - 1) * natPMF μY 0 * biseasonalBeta2 μX μY 2) := by
  rw [biseasonalBeta2_two]; rw [biseasonalBeta2, recSeq2_of_three_le _ _ _ _ _ _ hn, ← add_assoc]

/-- Base value $\overline{\delta}_0 = 0$. -/
@[simp, grind =] theorem biseasonalDelta2_zero : biseasonalDelta2 μX μY 0 = 0 := by
  simp [biseasonalDelta2, recSeq2]
/-- Base value $\overline{\delta}_1 = 0$. -/
@[simp, grind =] theorem biseasonalDelta2_one : biseasonalDelta2 μX μY 1 = 0 := by
  simp [biseasonalDelta2, recSeq2]
/-- Base value $\overline{\delta}_2 = 1 / (s_1 + \overline{X}(1) y_0)$. -/
@[simp, grind =] theorem biseasonalDelta2_two :
    biseasonalDelta2 μX μY 2 = 1 / (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) := by
  simp [biseasonalDelta2, recSeq2]
/-- Recurrence relation for `biseasonalDelta2` when `3 ≤ n`. -/
@[simp, grind =] theorem biseasonalDelta2_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    biseasonalDelta2 μX μY n = (1 / natPMF (μX ∗ μY) 1) * (biseasonalDelta2 μX μY (n - 3) -
      ∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n + 1 - k) * biseasonalDelta2 μX μY k +
      natPMF μX (n - 1) * natPMF μY 0 * biseasonalDelta2 μX μY 2) := by
  rw [biseasonalDelta2_two]; rw [biseasonalDelta2, recSeq2_of_three_le _ _ _ _ _ _ hn, add_zero]
end Seq2API

/-- The $2 \times 2$ difference system matrix at index `n` with row `i : Fin 2` equal to
$(\overline{\alpha}_{n+i+1} - \overline{\alpha}_n, \overline{\beta}_{n+i+1} - \overline{\beta}_n)$.
-/
noncomputable def biseasonalSystemMatrix2 (μX μY : Measure ℕ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i : Fin 2 ↦
    ![biseasonalAlpha2 μX μY (n + i.1 + 1) - biseasonalAlpha2 μX μY n,
      biseasonalBeta2 μX μY (n + i.1 + 1) - biseasonalBeta2 μX μY n]
/-- Defining formula for `biseasonalSystemMatrix2`. -/
theorem biseasonalSystemMatrix2_def (μX μY : Measure ℕ) (n : ℕ) :
    biseasonalSystemMatrix2 μX μY n = Matrix.of fun i : Fin 2 ↦
      ![biseasonalAlpha2 μX μY (n + i.1 + 1) - biseasonalAlpha2 μX μY n,
        biseasonalBeta2 μX μY (n + i.1 + 1) - biseasonalBeta2 μX μY n] := by rfl
/-- Entry `(i, j)` of `biseasonalSystemMatrix2`. -/
@[simp, grind =] theorem biseasonalSystemMatrix2_apply (μX μY : Measure ℕ) (n : ℕ) (i j : Fin 2) :
    biseasonalSystemMatrix2 μX μY n i j =
      ![biseasonalAlpha2 μX μY (n + i.1 + 1) - biseasonalAlpha2 μX μY n,
        biseasonalBeta2 μX μY (n + i.1 + 1) - biseasonalBeta2 μX μY n] j := by rfl

/-- The inhomogeneous difference vector
$(\overline{\delta}_{n+1} - \overline{\delta}_n, \overline{\delta}_{n+2} - \overline{\delta}_n)$. -/
noncomputable def biseasonalDeltaDiffVec2 (μX μY : Measure ℕ) (n : ℕ) : Fin 2 → ℝ :=
  fun i ↦ biseasonalDelta2 μX μY (n + i.1 + 1) - biseasonalDelta2 μX μY n
/-- Defining formula for `biseasonalDeltaDiffVec2`. -/
theorem biseasonalDeltaDiffVec2_def (μX μY : Measure ℕ) (n : ℕ) : biseasonalDeltaDiffVec2 μX μY n =
    fun i : Fin 2 ↦ biseasonalDelta2 μX μY (n + i.1 + 1) - biseasonalDelta2 μX μY n := by rfl
/-- Coordinate `i` of `biseasonalDeltaDiffVec2`. -/
@[simp, grind =] theorem biseasonalDeltaDiffVec2_apply (μX μY : Measure ℕ) (n : ℕ) (i : Fin 2) :
    biseasonalDeltaDiffVec2 μX μY n i =
      biseasonalDelta2 μX μY (n + i.1 + 1) - biseasonalDelta2 μX μY n := by rfl

section System2
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Explicit expression for $\varphi(2)$ in terms of $\varphi(0), \varphi(1)$ and $4 - \mathbb{E}S$
when $s_0 = 0$, $s_1 > 0$, and $\mathbb{E}S < 4$. -/
theorem biseasonalSurvivalProb_two_two_of_pos_one (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 2 =
      (-biseasonalSurvivalProb μX μY 2 0 -
        (natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) /
      (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) := by
  have hinit := initial_biseasonalSurvivalProb_eq_four_sub_integral hnet
  rw [sum_Icc_one_three] at hinit; dsimp at hinit
  have hS1 : natCDF (μX ∗ μY) 1 = natPMF (μX ∗ μY) 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, natCDF_succ (μX ∗ μY) 0, natCDF_zero, hs0, zero_add]
  rw [natCDF_zero, hs0, mul_zero, add_zero, hS1] at hinit
  rw [eq_div_iff (natPMF_conv_one_add_natTail_one_mul_pos hs0 hs1).ne']; linarith

/-- Explicit recurrence for $\varphi(u)$ (`3 ≤ u`) at income rate `2` when $s_0 = 0$ and
$s_1 > 0$. -/
theorem biseasonalSurvivalProb_two_of_three_le_of_pos_one (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) {u : ℕ} (hu : 3 ≤ u) :
    biseasonalSurvivalProb μX μY 2 u = (1 / natPMF (μX ∗ μY) 1) *
      (biseasonalSurvivalProb μX μY 2 (u - 3) +
        (natPMF μX u * natPMF μY 0 + natPMF μX (u - 1) * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        natPMF μX (u - 1) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          natPMF (μX ∗ μY) (u + 1 - k) * biseasonalSurvivalProb μX μY 2 k) := by
  have hsys := natPMF_conv_zero_mul_biseasonalSurvivalProb μX μY (n := u + 1) (by omega)
  rw [hs0, zero_mul, show u + 1 - 4 = u - 3 by omega, show u + 1 - 1 = u by omega,
    show u + 1 - 2 = u - 1 by omega, show u = (u - 1) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ (u - 1) + 1),
    show (u - 1) + 1 = u by omega, show u + 1 - u = 1 by omega] at hsys
  have hcomm : ∑ k ∈ Finset.Icc 1 (u - 1),
        biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 1 - k) =
      ∑ k ∈ Finset.Icc 1 (u - 1),
        natPMF (μX ∗ μY) (u + 1 - k) * biseasonalSurvivalProb μX μY 2 k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm] at hsys; have hs1' := hs1.ne'; field_simp [hs1']; linarith

/-- Linear representation $\varphi(n) = \overline{\alpha}_n \varphi(0) + \overline{\beta}_n
\varphi(1) + \overline{\delta}_n (4 - \mathbb{E}S)$ for all $n \in \mathbb{N}$ when $s_0 = 0$,
$s_1 > 0$, and $\mathbb{E}S < 4$. -/
theorem biseasonalSurvivalProb_two_eq_linear2 (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) (hnet : HasNetProfitCondition μX μY) (n : ℕ) :
    biseasonalSurvivalProb μX μY 2 n =
      biseasonalAlpha2 μX μY n * biseasonalSurvivalProb μX μY 2 0 +
        biseasonalBeta2 μX μY n * biseasonalSurvivalProb μX μY 2 1 +
        biseasonalDelta2 μX μY n * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
    · simp
    · simp
    · rw [biseasonalSurvivalProb_two_two_of_pos_one hs0 hs1 hnet, biseasonalAlpha2_two,
        biseasonalBeta2_two, biseasonalDelta2_two]; ring
    · rw [biseasonalSurvivalProb_two_of_three_le_of_pos_one hs0 hs1 hn3,
        biseasonalAlpha2_of_three_le μX μY hn3, biseasonalBeta2_of_three_le μX μY hn3,
        biseasonalDelta2_of_three_le μX μY hn3, ih (n - 3) (by omega), ih 2 (by omega)]
      have hsum : ∑ k ∈ Finset.Icc 1 (n - 1),
            natPMF (μX ∗ μY) (n + 1 - k) * biseasonalSurvivalProb μX μY 2 k =
          (∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n + 1 - k) * biseasonalAlpha2 μX μY k) *
            biseasonalSurvivalProb μX μY 2 0 +
          (∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n + 1 - k) * biseasonalBeta2 μX μY k) *
            biseasonalSurvivalProb μX μY 2 1 +
          (∑ k ∈ Finset.Icc 1 (n - 1), natPMF (μX ∗ μY) (n + 1 - k) * biseasonalDelta2 μX μY k) *
            (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [ih k (by have := (Finset.mem_Icc.mp hk).2; omega)]; ring
      rw [hsum]; ring

/-- The $2 \times 2$ matrix difference equation for $(\varphi(0), \varphi(1))$ when $s_0 = 0$,
$s_1 > 0$, and $\mathbb{E}S < 4$. -/
theorem biseasonalSystemMatrix2_mulVec_add_eq (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) (hnet : HasNetProfitCondition μX μY) (n : ℕ) :
    biseasonalSystemMatrix2 μX μY n *ᵥ
        ![biseasonalSurvivalProb μX μY 2 0, biseasonalSurvivalProb μX μY 2 1] +
      (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) • biseasonalDeltaDiffVec2 μX μY n =
    ![biseasonalSurvivalProb μX μY 2 (n + 1) - biseasonalSurvivalProb μX μY 2 n,
      biseasonalSurvivalProb μX μY 2 (n + 2) - biseasonalSurvivalProb μX μY 2 n] := by
  have hrow (i : Fin 2) : (biseasonalSystemMatrix2 μX μY n *ᵥ
      ![biseasonalSurvivalProb μX μY 2 0, biseasonalSurvivalProb μX μY 2 1] +
      (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) • biseasonalDeltaDiffVec2 μX μY n) i =
      biseasonalSurvivalProb μX μY 2 (n + i.1 + 1) - biseasonalSurvivalProb μX μY 2 n := by
    norm_num [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      biseasonalSystemMatrix2_apply, biseasonalDeltaDiffVec2_apply]
    rw [biseasonalSurvivalProb_two_eq_linear2 hs0 hs1 hnet (n + i.1 + 1),
      biseasonalSurvivalProb_two_eq_linear2 hs0 hs1 hnet n]; ring
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [hrow, Nat.add_assoc]

end System2

/-- Process-level $2 \times 2$ matrix difference equation for any bi-seasonal claim sequence `Z`
on a probability space `(Ω, P)` when $s_0 = 0$, $s_1 > 0$, and $\mathbb{E}S < 4$. -/
theorem IsBiseasonalClaimSeq.systemMatrix2_mulVec_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : IsBiseasonalClaimSeq Z μX μY P) (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) (hnet : HasNetProfitCondition μX μY) (n : ℕ) :
    biseasonalSystemMatrix2 μX μY n *ᵥ
        ![P.real (biseasonalSurvivalEvent 0 2 Z), P.real (biseasonalSurvivalEvent 1 2 Z)] +
      (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) • biseasonalDeltaDiffVec2 μX μY n =
    ![P.real (biseasonalSurvivalEvent (n + 1) 2 Z) - P.real (biseasonalSurvivalEvent n 2 Z),
      P.real (biseasonalSurvivalEvent (n + 2) 2 Z) - P.real (biseasonalSurvivalEvent n 2 Z)] := by
  obtain ⟨_, _⟩ := isProbabilityMeasure_of_isBiseasonalClaimSeq hZ
  simp_rw [hZ.measureReal_survivalEvent]; exact biseasonalSystemMatrix2_mulVec_add_eq hs0 hs1 hnet n

/-- Non-degenerate probability measures $\mu_X = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ and
$\mu_Y = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ satisfying $s_0 = 0$, $s_1 > 0$, and
$\mathbb{E}S < 4$, for which $\overline{\delta}_3 \ne 0$, no real value $d$ satisfies the
cleared-denominator $s_0$ recurrence at $n = 3$, and replacing the $1 / s_1$ prefactor of
$\overline{\delta}_3$ by $1 / s_0$ falsifies both the linear representation at $n = 3$ and the
second row of the $2 \times 2$ matrix equation at $n = 1$. -/
theorem exists_biseasonalLaw_delta2_three_ne_zero :
    ∃ μX μY : Measure ℕ, IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      natPMF (μX ∗ μY) 0 = 0 ∧ 0 < natPMF (μX ∗ μY) 1 ∧ HasNetProfitCondition μX μY ∧
      biseasonalDelta2 μX μY 3 ≠ 0 ∧
      (∀ d : ℝ, natPMF (μX ∗ μY) 0 * d ≠
        biseasonalDelta2 μX μY 0 -
          ∑ k ∈ Finset.Icc 1 2, natPMF (μX ∗ μY) (4 - k) * biseasonalDelta2 μX μY k +
          natPMF μX 2 * natPMF μY 0 * biseasonalDelta2 μX μY 2) ∧
      (let δ₃_s0 : ℝ := (1 / natPMF (μX ∗ μY) 0) * (biseasonalDelta2 μX μY 0 -
          ∑ k ∈ Finset.Icc 1 2, natPMF (μX ∗ μY) (4 - k) * biseasonalDelta2 μX μY k +
          natPMF μX 2 * natPMF μY 0 * biseasonalDelta2 μX μY 2);
        biseasonalSurvivalProb μX μY 2 3 ≠
          biseasonalAlpha2 μX μY 3 * biseasonalSurvivalProb μX μY 2 0 +
            biseasonalBeta2 μX μY 3 * biseasonalSurvivalProb μX μY 2 1 +
            δ₃_s0 * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) ∧
        (biseasonalAlpha2 μX μY 3 - biseasonalAlpha2 μX μY 1) * biseasonalSurvivalProb μX μY 2 0 +
          (biseasonalBeta2 μX μY 3 - biseasonalBeta2 μX μY 1) * biseasonalSurvivalProb μX μY 2 1 +
          (δ₃_s0 - biseasonalDelta2 μX μY 1) * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) ≠
          biseasonalSurvivalProb μX μY 2 3 - biseasonalSurvivalProb μX μY 2 1) := by
  let μX := halfDiracAdd 1 2; let μY := halfDiracAdd 0 1
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_halfDiracAdd 1 2
  have _ : IsProbabilityMeasure μY := isProbabilityMeasure_halfDiracAdd 0 1
  have ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ : natPMF μX 0 = 0 ∧ natPMF μX 1 = 1 / 2 ∧
      natPMF μX 2 = 1 / 2 ∧ natPMF μY 0 = 1 / 2 ∧ natPMF μY 1 = 1 / 2 ∧ natPMF μY 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> { rw [natPMF_halfDiracAdd]; norm_num }
  have hs0 : natPMF (μX ∗ μY) 0 = 0 := by rw [natPMF_conv_zero, hx0, zero_mul]
  have hs1_eq : natPMF (μX ∗ μY) 1 = 1 / 4 := by rw [natPMF_conv_one, hx0, hx1, hy0, hy1]; norm_num
  have hs2_eq : natPMF (μX ∗ μY) 2 = 1 / 2 := by
    rw [natPMF_conv_two, hx0, hx1, hx2, hy0, hy1, hy2]; norm_num
  have hs1 : 0 < natPMF (μX ∗ μY) 1 := by linarith
  have hnet : HasNetProfitCondition μX μY := by
    rw [hasNetProfitCondition_def, lintegral_natCast_conv,
      lintegral_natCast_halfDiracAdd, lintegral_natCast_halfDiracAdd]
    have h2 : (2⁻¹ : ℝ≥0∞) * (2 : ℕ) = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    simp only [Nat.cast_one, CharP.cast_eq_zero, mul_one, mul_zero, zero_add, h2]
    rw [show (2⁻¹ : ℝ≥0∞) + 1 + 2⁻¹ = (2⁻¹ + 2⁻¹) + 1 by ac_rfl, ENNReal.inv_two_add_inv_two]
    norm_num
  have hd2 : biseasonalDelta2 μX μY 2 = 2 := by
    rw [biseasonalDelta2_two, natTail_one μX, hx0, hx1, hy0, hs1_eq]; norm_num
  have hd3 : biseasonalDelta2 μX μY 3 = -2 := by
    rw [biseasonalDelta2_of_three_le μX μY (by decide), show (3 - 3 : ℕ) = 0 from rfl,
      show (3 - 1 : ℕ) = 2 from rfl, sum_Icc_one_two]
    norm_num [hs1_eq, hs2_eq, hx2, hy0, hd2]
  have hpos_drift : 0 < 4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY) := by linarith [hnet.integral_lt_four]
  have hlin3 := biseasonalSurvivalProb_two_eq_linear2 hs0 hs1 hnet 3
  have hlin1 := biseasonalSurvivalProb_two_eq_linear2 hs0 hs1 hnet 1
  refine ⟨μX, μY, inferInstance, inferInstance, hs0, hs1, hnet, by linarith, ?_, ?_⟩
  · intro d
    rw [hs0, zero_mul, sum_Icc_one_two, biseasonalDelta2_zero, biseasonalDelta2_one]
    norm_num [hs2_eq, hx2, hy0, hd2]
  · dsimp only; rw [hs0, div_zero, zero_mul]
    exact ⟨fun hfalse ↦ by nlinarith [hd3], fun hfalse ↦ by
      rw [biseasonalDelta2_one] at hlin1 hfalse; nlinarith [hd3]⟩

/-- Non-degenerate probability measures $\mu_X = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ and
$\mu_Y = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ satisfying $s_0 = 0$, $s_1 > 0$, and
`HasNetProfitCondition`, for which at $n = 5$ replacing $\overline{\alpha}_{n-3}$
($= \overline{\alpha}_2$) by $\alpha_{n-3} = \alpha_2 = 0$ changes the recurrence right-hand side
and falsifies both the linear representation at $n = 5$ and the second row of the $2 \times 2$
matrix equation at $n = 3$. -/
theorem exists_biseasonalLaw_alpha2_five_ne :
    ∃ μX μY : Measure ℕ, IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      natPMF (μX ∗ μY) 0 = 0 ∧ 0 < natPMF (μX ∗ μY) 1 ∧ HasNetProfitCondition μX μY ∧
      biseasonalAlpha3 μX μY 2 ≠ biseasonalAlpha2 μX μY 2 ∧
      (let α₅_printed : ℝ := (1 / natPMF (μX ∗ μY) 1) * (biseasonalAlpha3 μX μY (5 - 3) -
          ∑ k ∈ Finset.Icc 1 (5 - 1), natPMF (μX ∗ μY) (5 + 1 - k) * biseasonalAlpha2 μX μY k +
          natPMF μX (5 - 1) * natPMF μY 0 * biseasonalAlpha2 μX μY 2);
        α₅_printed ≠ biseasonalAlpha2 μX μY 5 ∧
        biseasonalSurvivalProb μX μY 2 5 ≠
          α₅_printed * biseasonalSurvivalProb μX μY 2 0 +
            biseasonalBeta2 μX μY 5 * biseasonalSurvivalProb μX μY 2 1 +
            biseasonalDelta2 μX μY 5 * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) ∧
        (α₅_printed - biseasonalAlpha2 μX μY 3) * biseasonalSurvivalProb μX μY 2 0 +
          (biseasonalBeta2 μX μY 5 - biseasonalBeta2 μX μY 3) * biseasonalSurvivalProb μX μY 2 1 +
          (biseasonalDelta2 μX μY 5 - biseasonalDelta2 μX μY 3) *
            (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) ≠
          biseasonalSurvivalProb μX μY 2 5 - biseasonalSurvivalProb μX μY 2 3) := by
  let μX := halfDiracAdd 1 2; let μY := halfDiracAdd 0 1
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_halfDiracAdd 1 2
  have _ : IsProbabilityMeasure μY := isProbabilityMeasure_halfDiracAdd 0 1
  have ⟨hx0, hx1, hy0, hy1⟩ : natPMF μX 0 = 0 ∧ natPMF μX 1 = 1 / 2 ∧
      natPMF μY 0 = 1 / 2 ∧ natPMF μY 1 = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> { rw [natPMF_halfDiracAdd]; norm_num }
  have hs0 : natPMF (μX ∗ μY) 0 = 0 := by rw [natPMF_conv_zero, hx0, zero_mul]
  have hs1_eq : natPMF (μX ∗ μY) 1 = 1 / 4 := by rw [natPMF_conv_one, hx0, hx1, hy0, hy1]; norm_num
  have hs1 : 0 < natPMF (μX ∗ μY) 1 := by linarith
  have hlint : (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(μX ∗ μY)) = 2 := by
    rw [lintegral_natCast_conv, lintegral_natCast_halfDiracAdd, lintegral_natCast_halfDiracAdd]
    have h2 : (2⁻¹ : ℝ≥0∞) * (2 : ℕ) = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    simp only [Nat.cast_one, CharP.cast_eq_zero, mul_one, mul_zero, zero_add, h2]
    rw [show (2⁻¹ : ℝ≥0∞) + 1 + 2⁻¹ = (2⁻¹ + 2⁻¹) + 1 by ac_rfl, ENNReal.inv_two_add_inv_two]
    norm_num
  have hnet : HasNetProfitCondition μX μY := by rw [hasNetProfitCondition_def, hlint]; norm_num
  have hint_eq : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) = 2 := by
    rw [integral_natCast_eq_toReal_lintegral hnet.integrable, hlint]; norm_num
  have ha2_eq : biseasonalAlpha2 μX μY 2 = -2 := by
    rw [biseasonalAlpha2_two, natTail_one μX, hx0, hx1, hy0, hs1_eq]; norm_num
  have hinit := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnet
  rw [hx0, hy0, hy1, hint_eq] at hinit
  have hφ0 : 1 / 2 ≤ biseasonalSurvivalProb μX μY 2 0 := by
    linarith [biseasonalSurvivalProb_le_one μX μY 2 1, biseasonalSurvivalProb_le_one μX μY 2 2]
  have hlin5 := biseasonalSurvivalProb_two_eq_linear2 hs0 hs1 hnet 5
  have hlin3 := biseasonalSurvivalProb_two_eq_linear2 hs0 hs1 hnet 3
  refine ⟨μX, μY, inferInstance, inferInstance, hs0, hs1, hnet, ?_, ?_⟩
  · simp [ha2_eq]
  · dsimp only
    have hdiff :
        (1 / natPMF (μX ∗ μY) 1) * (biseasonalAlpha3 μX μY (5 - 3) -
            ∑ k ∈ Finset.Icc 1 (5 - 1), natPMF (μX ∗ μY) (5 + 1 - k) * biseasonalAlpha2 μX μY k +
            natPMF μX (5 - 1) * natPMF μY 0 * biseasonalAlpha2 μX μY 2) -
          biseasonalAlpha2 μX μY 5 = 8 := by
      rw [biseasonalAlpha2_of_three_le μX μY (by decide : 3 ≤ 5),
        show 5 - 3 = 2 from rfl, biseasonalAlpha3_two, ha2_eq, hs1_eq]; ring
    refine ⟨by linarith, fun hfalse ↦ ?_, fun hfalse ↦ ?_⟩ <;> nlinarith

/-! ### Principal Determinant $\overline{D}_n$ and Conjecture 2 -/

/-- Principal determinant $\overline{D}_n = \det(\mathrm{biseasonalSystemMatrix2}\;\mu_X\;\mu_Y\;n)$
of the $2 \times 2$ survival difference system. -/
noncomputable def biseasonalSystemDet2 (μX μY : Measure ℕ) (n : ℕ) : ℝ :=
  (biseasonalSystemMatrix2 μX μY n).det
/-- Defining formula for `biseasonalSystemDet2`. -/
theorem biseasonalSystemDet2_def (μX μY : Measure ℕ) (n : ℕ) :
    biseasonalSystemDet2 μX μY n = (biseasonalSystemMatrix2 μX μY n).det := by rfl

/-- Open determinant monotonicity conjecture for a fixed law pair $(\mu_X, \mu_Y)$:
$1 \le \overline{D}_n \le \overline{D}_{n+1}$ for all $n \in \mathbb{N}$. -/
def BiseasonalSystemDet2ConjectureFor (μX μY : Measure ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ biseasonalSystemDet2 μX μY n ∧
    biseasonalSystemDet2 μX μY n ≤ biseasonalSystemDet2 μX μY (n + 1)
/-- Defining equality for `BiseasonalSystemDet2ConjectureFor`. -/
theorem biseasonalSystemDet2ConjectureFor_def (μX μY : Measure ℕ) :
    BiseasonalSystemDet2ConjectureFor μX μY = ∀ n : ℕ, 1 ≤ biseasonalSystemDet2 μX μY n ∧
      biseasonalSystemDet2 μX μY n ≤ biseasonalSystemDet2 μX μY (n + 1) := by rfl
/-- Logical unfolding equivalence for `BiseasonalSystemDet2ConjectureFor`. -/
@[simp, grind =] theorem biseasonalSystemDet2ConjectureFor_iff (μX μY : Measure ℕ) :
    BiseasonalSystemDet2ConjectureFor μX μY ↔ ∀ n : ℕ, 1 ≤ biseasonalSystemDet2 μX μY n ∧
      biseasonalSystemDet2 μX μY n ≤ biseasonalSystemDet2 μX μY (n + 1) := by rfl

/-- Universal open determinant monotonicity conjecture across all probability measure pairs on `ℕ`
with $s_0 = 0$ and $s_1 > 0$. -/
def BiseasonalSystemDet2Conjecture : Prop :=
  ∀ μX μY : Measure ℕ, IsProbabilityMeasure μX → IsProbabilityMeasure μY →
    natPMF (μX ∗ μY) 0 = 0 → 0 < natPMF (μX ∗ μY) 1 → BiseasonalSystemDet2ConjectureFor μX μY
/-- Defining equality for `BiseasonalSystemDet2Conjecture`. -/
theorem biseasonalSystemDet2Conjecture_def : BiseasonalSystemDet2Conjecture =
    ∀ μX μY : Measure ℕ, IsProbabilityMeasure μX → IsProbabilityMeasure μY →
      natPMF (μX ∗ μY) 0 = 0 → 0 < natPMF (μX ∗ μY) 1 →
      BiseasonalSystemDet2ConjectureFor μX μY := by rfl
/-- Logical unfolding equivalence for `BiseasonalSystemDet2Conjecture`. -/
@[simp, grind =] theorem biseasonalSystemDet2Conjecture_iff : BiseasonalSystemDet2Conjecture ↔
    ∀ μX μY : Measure ℕ, IsProbabilityMeasure μX → IsProbabilityMeasure μY →
      natPMF (μX ∗ μY) 0 = 0 → 0 < natPMF (μX ∗ μY) 1 →
      BiseasonalSystemDet2ConjectureFor μX μY := by rfl

/-- Under `BiseasonalSystemDet2ConjectureFor μX μY`, every determinant $\overline{D}_n \ne 0$. -/
theorem BiseasonalSystemDet2ConjectureFor.det_ne_zero {μX μY : Measure ℕ}
    (h : BiseasonalSystemDet2ConjectureFor μX μY) (n : ℕ) :
    biseasonalSystemDet2 μX μY n ≠ 0 := by linarith [(h n).1]

/-- Under `BiseasonalSystemDet2ConjectureFor μX μY`, every $2 \times 2$ system matrix is a unit. -/
theorem BiseasonalSystemDet2ConjectureFor.isUnit_matrix {μX μY : Measure ℕ}
    (h : BiseasonalSystemDet2ConjectureFor μX μY) (n : ℕ) :
    IsUnit (biseasonalSystemMatrix2 μX μY n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.det_ne_zero n))

/-- Conditional non-vanishing of $\overline{D}_n$ assuming `BiseasonalSystemDet2Conjecture`. -/
theorem biseasonalSystemDet2_ne_zero_of_conjecture {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) (h : BiseasonalSystemDet2Conjecture) (n : ℕ) :
    biseasonalSystemDet2 μX μY n ≠ 0 :=
  (h μX μY inferInstance inferInstance hs0 hs1).det_ne_zero n

/-- Conditional invertibility of the $2 \times 2$ system matrix under
`BiseasonalSystemDet2Conjecture`. -/
theorem isUnit_biseasonalSystemMatrix2_of_conjecture {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) (h : BiseasonalSystemDet2Conjecture) (n : ℕ) :
    IsUnit (biseasonalSystemMatrix2 μX μY n) :=
  (h μX μY inferInstance inferInstance hs0 hs1).isUnit_matrix n

section Det2Bounds
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

private lemma biseasonalSystemDet2_zero_eq (μX μY : Measure ℕ) :
    biseasonalSystemDet2 μX μY 0 = 1 - biseasonalAlpha2 μX μY 2 - biseasonalBeta2 μX μY 2 := by
  rw [biseasonalSystemDet2_def, Matrix.det_fin_two]
  norm_num [biseasonalSystemMatrix2_apply, Fin.val_zero, Fin.val_one]; ring

/-- Unconditional strict lower bound $1 < \overline{D}_0$ whenever $s_0 = 0$ and $s_1 > 0$. -/
theorem one_lt_biseasonalSystemDet2_zero (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) : 1 < biseasonalSystemDet2 μX μY 0 := by
  rw [biseasonalSystemDet2_zero_eq, biseasonalAlpha2_two, biseasonalBeta2_two, neg_div, neg_div]
  have hden := natPMF_conv_one_add_natTail_one_mul_pos hs0 hs1
  have ha_pos : 0 < 1 / (natPMF (μX ∗ μY) 1 + natTail μX 1 * natPMF μY 0) := one_div_pos.mpr hden
  have hnum_nn :
      0 ≤ natCDF (μX ∗ μY) 2 + natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1 := by
    positivity [natCDF_nonneg (μX ∗ μY) 2, natTail_nonneg μX 2, natPMF_nonneg μY 0,
      natTail_nonneg μX 1, natPMF_nonneg μY 1]
  linarith [div_nonneg hnum_nn hden.le]

/-- Unconditional lower bound $1 \le \overline{D}_0$ whenever $s_0 = 0$ and $s_1 > 0$. -/
theorem one_le_biseasonalSystemDet2_zero (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) : 1 ≤ biseasonalSystemDet2 μX μY 0 :=
  (one_lt_biseasonalSystemDet2_zero hs0 hs1).le

/-- Unconditional base monotonicity step $\overline{D}_0 \le \overline{D}_1$ whenever $s_0 = 0$
and $s_1 > 0$. -/
theorem biseasonalSystemDet2_zero_le_one (hs0 : natPMF (μX ∗ μY) 0 = 0)
    (hs1 : 0 < natPMF (μX ∗ μY) 1) :
    biseasonalSystemDet2 μX μY 0 ≤ biseasonalSystemDet2 μX μY 1 := by
  let s1 := natPMF (μX ∗ μY) 1
  have hs1' : s1 ≠ 0 := hs1.ne'; have hs1_le : s1 ≤ 1 := natPMF_le_one (μX ∗ μY) 1
  have hden := natPMF_conv_one_add_natTail_one_mul_pos hs0 hs1
  have ha2_neg : 0 ≤ -biseasonalAlpha2 μX μY 2 := by
    rw [biseasonalAlpha2_two, neg_div, neg_neg]; exact (one_div_pos.mpr hden).le
  have hb2_nonpos : biseasonalBeta2 μX μY 2 ≤ 0 := by
    rw [biseasonalBeta2_two, neg_div]
    refine neg_nonpos.mpr (div_nonneg ?_ hden.le)
    positivity [natCDF_nonneg (μX ∗ μY) 2, natTail_nonneg μX 2, natPMF_nonneg μY 0,
      natTail_nonneg μX 1, natPMF_nonneg μY 1]
  have hdet1 : biseasonalSystemDet2 μX μY 1 =
      (biseasonalAlpha2 μX μY 2 * biseasonalBeta2 μX μY 3 -
          biseasonalBeta2 μX μY 2 * biseasonalAlpha2 μX μY 3) -
        biseasonalAlpha2 μX μY 2 + biseasonalAlpha2 μX μY 3 := by
    rw [biseasonalSystemDet2_def, Matrix.det_fin_two]
    simp only [biseasonalSystemMatrix2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, biseasonalAlpha2_one, biseasonalBeta2_one]; ring
  have ha3 : biseasonalAlpha2 μX μY 3 =
      (1 - (natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0) * biseasonalAlpha2 μX μY 2) / s1 := by
    rw [biseasonalAlpha2_of_three_le μX μY (by decide), show (3 - 3 : ℕ) = 0 from rfl,
      show (3 - 1 : ℕ) = 2 from rfl, sum_Icc_one_two]
    simp only [biseasonalAlpha2_zero, biseasonalAlpha2_one, mul_zero, zero_add]
    change (1 / s1) * (1 - natPMF (μX ∗ μY) 2 * biseasonalAlpha2 μX μY 2 +
      natPMF μX 2 * natPMF μY 0 * biseasonalAlpha2 μX μY 2) = _; ring
  have hb3 : biseasonalBeta2 μX μY 3 =
      (-(natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) -
        (natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0) * biseasonalBeta2 μX μY 2) / s1 := by
    rw [biseasonalBeta2_of_three_le μX μY (by decide), show (3 - 3 : ℕ) = 0 from rfl,
      show (3 - 1 : ℕ) = 2 from rfl, sum_Icc_one_two]
    simp only [biseasonalBeta2_zero, biseasonalBeta2_one, mul_one, zero_sub]
    change (1 / s1) * (-(natPMF (μX ∗ μY) 3 + natPMF (μX ∗ μY) 2 * biseasonalBeta2 μX μY 2) +
      natPMF μX 3 * natPMF μY 0 + natPMF μX 2 * natPMF μY 1 +
      natPMF μX 2 * natPMF μY 0 * biseasonalBeta2 μX μY 2) = _; ring
  have hdiff : s1 * (biseasonalSystemDet2 μX μY 1 - biseasonalSystemDet2 μX μY 0) =
      (-biseasonalAlpha2 μX μY 2) *
        ((natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) +
          (natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0)) +
      (1 - s1) * (1 - biseasonalBeta2 μX μY 2) := by
    rw [hdet1, biseasonalSystemDet2_zero_eq, ha3, hb3]; field_simp [hs1']; ring
  obtain ⟨hsub3, hsub2⟩ := conv_sub_nonneg μX μY
  have hrhs : 0 ≤ s1 * (biseasonalSystemDet2 μX μY 1 - biseasonalSystemDet2 μX μY 0) := by
    rw [hdiff]
    exact add_nonneg (mul_nonneg ha2_neg (add_nonneg hsub3 hsub2))
      (mul_nonneg (by linarith) (by linarith))
  linarith [nonneg_of_mul_nonneg_right hrhs hs1]

end Det2Bounds

end Papers.arxiv_2104_14771
