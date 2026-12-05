module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gane Samb Lo, Mohammad Ahsanullah, and
   Aladji Babacar Niang, "Simultaneous Joint Lower and Upper record values Probability Laws for
   Absolutely Continuous or Discrete Data", arXiv:2109.04577 (v1),
   https://arxiv.org/abs/2109.04577.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2109_04577.Defs

/-!
# Discrete Joint Lower and Upper Record Marginal Mass Functions

Marginal probability mass functions of simultaneous strong lower and upper record vectors for
discrete i.i.d. sequences with common mass function `p : PMF ℝ`, together with tail-series
identities, explicit `Summable` guards for all intermediate record series, and the seven joint and
iterated `tsum` marginalizations from `discreteJointRecordPMF2` and `discreteJointRecordPMF3`.

## Main declarations

- `hasSum_toReal_pmf`, `summable_toReal_pmf`, `tsum_toReal_pmf`,
  `tsum_Ioi_toReal_pmf_eq_one_sub_cdf`, `toReal_pmf_le_strictCdf_of_lt`,
  `strictCdf_pos_of_mem_support_of_lt`, `toReal_pmf_le_one_sub_cdf_of_lt`,
  `cdf_lt_one_of_mem_support_of_lt`.
- `discreteInitialUpper2PMF`, `discreteLower2Upper2PMF`,
  `discreteInitialUpper2Upper3PMF`, `discreteLower2Upper3PMF`,
  `discreteLower3Upper2PMF`, `discreteLower3Upper3PMF`.
- `summable_Ioo_toReal_pmf_div_one_sub_cdf`,
  `summable_Ioo_toReal_pmf_div_strictCdf`,
  `summable_discreteLower2Upper2_series`, `summable_discreteLower2Upper3_series`,
  `summable_discreteLower3Upper2_series`, `summable_discreteLower3Upper3_series`.
- `summable_discreteJointRecordPMF2_snd`, `tsum_discreteJointRecordPMF2_snd`,
  `summable_discreteJointRecordPMF2_fst`, `tsum_discreteJointRecordPMF2_fst`,
  `summable_discreteJointRecordPMF3_lower23`, `tsum_discreteJointRecordPMF3_lower23`,
  `tsum_iterated_discreteJointRecordPMF3_lower23`,
  `summable_discreteJointRecordPMF3_lower2_upper2`,
  `tsum_discreteJointRecordPMF3_lower2_upper2`,
  `tsum_iterated_discreteJointRecordPMF3_lower2_upper2`,
  `summable_discreteJointRecordPMF3_lower2_upper3`,
  `tsum_discreteJointRecordPMF3_lower2_upper3`,
  `tsum_iterated_discreteJointRecordPMF3_lower2_upper3`,
  `summable_discreteJointRecordPMF3_lower3_upper2`,
  `tsum_discreteJointRecordPMF3_lower3_upper2`,
  `tsum_iterated_discreteJointRecordPMF3_lower3_upper2`,
  `summable_discreteJointRecordPMF3_lower3_upper3`,
  `tsum_discreteJointRecordPMF3_lower3_upper3`,
  `tsum_iterated_discreteJointRecordPMF3_lower3_upper3`.

## Source correspondence

- Section 3.1.2 `(i)` and Corollary 5: `discreteInitialUpper2PMF`,
  `discreteLower2Upper2PMF`, `tsum_discreteJointRecordPMF2_snd`,
  `tsum_discreteJointRecordPMF2_fst`.
- Section 3.2.2 `(i)`–`(ii)`: `discreteInitialUpper2Upper3PMF`,
  `tsum_discreteJointRecordPMF3_lower23`, `tsum_iterated_discreteJointRecordPMF3_lower23`,
  `tsum_discreteJointRecordPMF3_lower2_upper2`,
  `tsum_iterated_discreteJointRecordPMF3_lower2_upper2`.
- Corollaries 6–8:
  `discreteLower2Upper3PMF`, `discreteLower3Upper2PMF`, `discreteLower3Upper3PMF`,
  `tsum_discreteJointRecordPMF3_lower2_upper3`,
  `tsum_iterated_discreteJointRecordPMF3_lower2_upper3`,
  `tsum_discreteJointRecordPMF3_lower3_upper2`,
  `tsum_iterated_discreteJointRecordPMF3_lower3_upper2`,
  `tsum_discreteJointRecordPMF3_lower3_upper3`,
  `tsum_iterated_discreteJointRecordPMF3_lower3_upper3`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_04577

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Real-Valued PMF Series, Tail CDF Identity, and Support Bounds -/

section PMFSeriesAndBounds

/-- For every `p : PMF α`, the real-valued masses `x ↦ (p x).toReal` have sum `1`. -/
theorem hasSum_toReal_pmf {α : Type*} (p : PMF α) : HasSum (fun x ↦ (p x).toReal) 1 := by
  have hnn : HasSum (fun x ↦ (p x).toNNReal) 1 := by
    rw [← ENNReal.hasSum_coe]
    simpa [ENNReal.coe_toNNReal (p.apply_ne_top _)] using p.hasSum_coe_one
  exact NNReal.hasSum_coe.mpr hnn

/-- For every `p : PMF α`, the real-valued mass function `x ↦ (p x).toReal` is summable. -/
theorem summable_toReal_pmf {α : Type*} (p : PMF α) : Summable (fun x ↦ (p x).toReal) :=
  (hasSum_toReal_pmf p).summable

/-- Total sum `∑' x, (p x).toReal = 1` for every `p : PMF α`. -/
@[simp]
theorem tsum_toReal_pmf {α : Type*} (p : PMF α) : ∑' x, (p x).toReal = 1 :=
  (hasSum_toReal_pmf p).tsum_eq

private lemma toReal_pmf_eq_zero_iff (p : PMF ℝ) (x : ℝ) :
    (p x).toReal = 0 ↔ x ∉ p.support := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (p.apply_ne_top x), p.apply_eq_zero_iff]

private lemma toReal_pmf_pos_iff (p : PMF ℝ) (x : ℝ) :
    0 < (p x).toReal ↔ x ∈ p.support := by
  rw [← p.apply_pos_iff, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, p.apply_lt_top x⟩⟩

private lemma summable_indicator_toReal_pmf (p : PMF ℝ) (s : Set ℝ) :
    Summable (fun x ↦ s.indicator (fun z ↦ (p z).toReal) x) :=
  Summable.of_nonneg_of_le (fun _ ↦ indicator_apply_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    (fun x ↦ indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) x) (summable_toReal_pmf p)

/-- Upper-tail series identity `∑' x, (Ioi y).indicator (p ·).toReal x = 1 - cdf p.toMeasure y`. -/
theorem tsum_Ioi_toReal_pmf_eq_one_sub_cdf (p : PMF ℝ) (y : ℝ) :
    ∑' x : ℝ, (Ioi y).indicator (fun z ↦ (p z).toReal) x = 1 - cdf p.toMeasure y := by
  have htsum : p.toMeasure.real (Ioi y) =
      ∑' x : ℝ, (Ioi y).indicator (fun z ↦ (p z).toReal) x := by
    rw [measureReal_def, p.toMeasure_apply measurableSet_Ioi,
      ENNReal.tsum_toReal_eq fun x ↦
        ne_top_of_le_ne_top (p.apply_ne_top x) (Set.indicator_le_self _ _ x)]
    refine tsum_congr fun x ↦ ?_; by_cases hx : x ∈ Ioi y <;> simp [hx]
  have hpart : cdf p.toMeasure y + p.toMeasure.real (Ioi y) = 1 := by
    rw [cdf_eq_real, ← measureReal_union
      (disjoint_left.mpr fun _ hle hgt ↦ not_lt_of_ge hle hgt) measurableSet_Ioi,
      Iic_union_Ioi, probReal_univ]
  linarith

/-- Any atom `y < t` contributes at most `strictCdf p.toMeasure t`. -/
theorem toReal_pmf_le_strictCdf_of_lt (p : PMF ℝ) {y t : ℝ} (hyt : y < t) :
    (p y).toReal ≤ strictCdf p.toMeasure t := by
  have hsing : (p y).toReal = p.toMeasure.real {y} := by
    rw [measureReal_def, p.toMeasure_apply_singleton y (measurableSet_singleton y)]
  rw [hsing, strictCdf_def]
  exact measureReal_mono (singleton_subset_iff.mpr hyt) (measure_ne_top _ _)

/-- If `y ∈ p.support` and `y < t`, then `0 < strictCdf p.toMeasure t`. -/
theorem strictCdf_pos_of_mem_support_of_lt {p : PMF ℝ} {y t : ℝ}
    (hy : y ∈ p.support) (hyt : y < t) : 0 < strictCdf p.toMeasure t :=
  ((toReal_pmf_pos_iff p y).mpr hy).trans_le (toReal_pmf_le_strictCdf_of_lt p hyt)

/-- Any atom `z > t` contributes at most `1 - cdf p.toMeasure t`. -/
theorem toReal_pmf_le_one_sub_cdf_of_lt (p : PMF ℝ) {t z : ℝ} (htz : t < z) :
    (p z).toReal ≤ 1 - cdf p.toMeasure t := by
  have hsing : (p z).toReal = p.toMeasure.real {z} := by
    rw [measureReal_def, p.toMeasure_apply_singleton z (measurableSet_singleton z)]
  have hpart : cdf p.toMeasure t + p.toMeasure.real (Ioi t) = 1 := by
    rw [cdf_eq_real, ← measureReal_union
      (disjoint_left.mpr fun _ hle hgt ↦ not_lt_of_ge hle hgt) measurableSet_Ioi,
      Iic_union_Ioi, probReal_univ]
  have hle : p.toMeasure.real {z} ≤ p.toMeasure.real (Ioi t) :=
    measureReal_mono (singleton_subset_iff.mpr htz) (measure_ne_top _ _)
  linarith

/-- If `z ∈ p.support` and `t < z`, then `cdf p.toMeasure t < 1`. -/
theorem cdf_lt_one_of_mem_support_of_lt {p : PMF ℝ} {t z : ℝ}
    (hz : z ∈ p.support) (htz : t < z) : cdf p.toMeasure t < 1 := by
  have hpz : 0 < (p z).toReal := (toReal_pmf_pos_iff p z).mpr hz
  have hle := toReal_pmf_le_one_sub_cdf_of_lt p htz
  linarith

end PMFSeriesAndBounds

/-! ### 2. Rational Form of Discrete Joint Record PMFs and Marginal PMF Definitions -/

section MarginalDefinitions

private lemma discreteJointRecordPMF2_eq_div (p : PMF ℝ) (y₁ y₂ y₃ : ℝ) :
    discreteJointRecordPMF2 p y₁ y₂ y₃ =
      if y₂ < y₁ ∧ y₁ < y₃ then
        (p y₁).toReal * (p y₂).toReal * (p y₃).toReal /
          (strictCdf p.toMeasure y₁ * (1 - cdf p.toMeasure y₁))
      else 0 := by
  rw [discreteJointRecordPMF2_def]; split_ifs with hfull hlt
  · rfl
  · exact False.elim (hlt ⟨hfull.2.2.2.1, hfull.2.2.2.2⟩)
  · have hzero : (p y₁).toReal = 0 ∨ (p y₂).toReal = 0 ∨ (p y₃).toReal = 0 := by
      simp only [toReal_pmf_eq_zero_iff]; tauto
    rcases hzero with h0 | h0 | h0 <;> simp [h0]
  · rfl

private lemma discreteJointRecordPMF3_eq_div (p : PMF ℝ) (x y₁ y₂ z₁ z₂ : ℝ) :
    discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ =
      if y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂ then
        (p x).toReal * (p y₁).toReal * (p y₂).toReal * (p z₁).toReal * (p z₂).toReal /
          (strictCdf p.toMeasure y₁ * strictCdf p.toMeasure x *
            (1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁))
      else 0 := by
  rw [discreteJointRecordPMF3_def]; split_ifs with hfull hlt
  · rcases hfull with ⟨-, -, hy₂, -, hz₂, hy₂₁, hy₁x, hxz₁, hz₁₂⟩
    rw [discreteRecordKernel3_eq_inv_prod (strictCdf_pos_of_mem_support_of_lt hy₂ hy₂₁)
      (monotone_strictCdf p.toMeasure hy₁x.le) (monotone_cdf p.toMeasure hxz₁.le)
      (cdf_lt_one_of_mem_support_of_lt hz₂ hz₁₂), mul_one_div]
  · exact False.elim (hlt hfull.2.2.2.2.2)
  · have hzero : (p x).toReal = 0 ∨ (p y₁).toReal = 0 ∨ (p y₂).toReal = 0 ∨
        (p z₁).toReal = 0 ∨ (p z₂).toReal = 0 := by
      simp only [toReal_pmf_eq_zero_iff]; tauto
    rcases hzero with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
  · rfl

/-- Marginal discrete mass function of `(Y 0, upperRecordVal Y 1)` (`(Y_1, Y^{(2)})`). -/
def discreteInitialUpper2PMF (p : PMF ℝ) (y₁ y₃ : ℝ) : ℝ :=
  if y₁ < y₃ then (p y₁).toReal / (1 - cdf p.toMeasure y₁) * (p y₃).toReal else 0
theorem discreteInitialUpper2PMF_def (p : PMF ℝ) (y₁ y₃ : ℝ) :
    discreteInitialUpper2PMF p y₁ y₃ =
      if y₁ < y₃ then (p y₁).toReal / (1 - cdf p.toMeasure y₁) * (p y₃).toReal else 0 := (rfl)
@[simp, grind =] theorem discreteInitialUpper2PMF_self (p : PMF ℝ) (y : ℝ) :
    discreteInitialUpper2PMF p y y = 0 := by simp [discreteInitialUpper2PMF_def]
/-- Nonnegativity of `discreteInitialUpper2PMF`. -/
theorem discreteInitialUpper2PMF_nonneg (p : PMF ℝ) (y₁ y₃ : ℝ) :
    0 ≤ discreteInitialUpper2PMF p y₁ y₃ := by
  rw [discreteInitialUpper2PMF_def]; split_ifs
  · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
      ENNReal.toReal_nonneg
  · exact le_rfl

/-- Marginal discrete mass function of `(lowerRecordVal Y 1, upperRecordVal Y 1)`
(`(Y_{(2)}, Y^{(2)})`). -/
def discreteLower2Upper2PMF (p : PMF ℝ) (y z : ℝ) : ℝ :=
  if y < z then
    (p y).toReal * (p z).toReal *
      ∑' x : ℝ, (Ioo y z).indicator
        (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x
  else 0
theorem discreteLower2Upper2PMF_def (p : PMF ℝ) (y z : ℝ) :
    discreteLower2Upper2PMF p y z =
      if y < z then
        (p y).toReal * (p z).toReal *
          ∑' x : ℝ, (Ioo y z).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x
      else 0 := (rfl)
@[simp, grind =] theorem discreteLower2Upper2PMF_self (p : PMF ℝ) (y : ℝ) :
    discreteLower2Upper2PMF p y y = 0 := by simp [discreteLower2Upper2PMF_def]
/-- Nonnegativity of `discreteLower2Upper2PMF`. -/
theorem discreteLower2Upper2PMF_nonneg (p : PMF ℝ) (y z : ℝ) :
    0 ≤ discreteLower2Upper2PMF p y z := by
  rw [discreteLower2Upper2PMF_def]; split_ifs
  · refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦ div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
  · exact le_rfl

/-- Marginal discrete mass function of `(Y 0, upperRecordVal Y 1, upperRecordVal Y 2)`
(`(Y_1, Y^{(2)}, Y^{(3)})`). -/
def discreteInitialUpper2Upper3PMF (p : PMF ℝ) (x z₁ z₂ : ℝ) : ℝ :=
  if x < z₁ ∧ z₁ < z₂ then
    (p x).toReal * (p z₁).toReal * (p z₂).toReal /
      ((1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁))
  else 0
theorem discreteInitialUpper2Upper3PMF_def (p : PMF ℝ) (x z₁ z₂ : ℝ) :
    discreteInitialUpper2Upper3PMF p x z₁ z₂ =
      if x < z₁ ∧ z₁ < z₂ then
        (p x).toReal * (p z₁).toReal * (p z₂).toReal /
          ((1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁))
      else 0 := (rfl)
/-- Nonnegativity of `discreteInitialUpper2Upper3PMF`. -/
theorem discreteInitialUpper2Upper3PMF_nonneg (p : PMF ℝ) (x z₁ z₂ : ℝ) :
    0 ≤ discreteInitialUpper2Upper3PMF p x z₁ z₂ := by
  rw [discreteInitialUpper2Upper3PMF_def]; split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
      (mul_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (sub_nonneg.mpr (cdf_le_one _ _)))
  · exact le_rfl

/-- Marginal discrete mass function of `(lowerRecordVal Y 1, upperRecordVal Y 2)`
(`(Y_{(2)}, Y^{(3)})`). -/
def discreteLower2Upper3PMF (p : PMF ℝ) (y₁ z₂ : ℝ) : ℝ :=
  if y₁ < z₂ then
    (p y₁).toReal * (p z₂).toReal *
      ∑' x : ℝ, (Ioo y₁ z₂).indicator
        (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
          ∑' z₁ : ℝ, (Ioo t z₂).indicator
            (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁) x
  else 0
theorem discreteLower2Upper3PMF_def (p : PMF ℝ) (y₁ z₂ : ℝ) :
    discreteLower2Upper3PMF p y₁ z₂ =
      if y₁ < z₂ then
        (p y₁).toReal * (p z₂).toReal *
          ∑' x : ℝ, (Ioo y₁ z₂).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
              ∑' z₁ : ℝ, (Ioo t z₂).indicator
                (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁) x
      else 0 := (rfl)
@[simp, grind =] theorem discreteLower2Upper3PMF_self (p : PMF ℝ) (y : ℝ) :
    discreteLower2Upper3PMF p y y = 0 := by simp [discreteLower2Upper3PMF_def]
/-- Nonnegativity of `discreteLower2Upper3PMF`. -/
theorem discreteLower2Upper3PMF_nonneg (p : PMF ℝ) (y₁ z₂ : ℝ) :
    0 ≤ discreteLower2Upper3PMF p y₁ z₂ := by
  rw [discreteLower2Upper3PMF_def]; split_ifs
  · refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦ mul_nonneg
        (div_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
        (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
          div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _))))
  · exact le_rfl

/-- Marginal discrete mass function of `(lowerRecordVal Y 2, upperRecordVal Y 1)`
(`(Y_{(3)}, Y^{(2)})`). -/
def discreteLower3Upper2PMF (p : PMF ℝ) (y₂ z₁ : ℝ) : ℝ :=
  if y₂ < z₁ then
    (p y₂).toReal * (p z₁).toReal *
      ∑' x : ℝ, (Ioo y₂ z₁).indicator
        (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
          ∑' y₁ : ℝ, (Ioo y₂ t).indicator
            (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) x
  else 0
theorem discreteLower3Upper2PMF_def (p : PMF ℝ) (y₂ z₁ : ℝ) :
    discreteLower3Upper2PMF p y₂ z₁ =
      if y₂ < z₁ then
        (p y₂).toReal * (p z₁).toReal *
          ∑' x : ℝ, (Ioo y₂ z₁).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
              ∑' y₁ : ℝ, (Ioo y₂ t).indicator
                (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) x
      else 0 := (rfl)
@[simp, grind =] theorem discreteLower3Upper2PMF_self (p : PMF ℝ) (y : ℝ) :
    discreteLower3Upper2PMF p y y = 0 := by simp [discreteLower3Upper2PMF_def]
/-- Nonnegativity of `discreteLower3Upper2PMF`. -/
theorem discreteLower3Upper2PMF_nonneg (p : PMF ℝ) (y₂ z₁ : ℝ) :
    0 ≤ discreteLower3Upper2PMF p y₂ z₁ := by
  rw [discreteLower3Upper2PMF_def]; split_ifs
  · refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦ mul_nonneg
        (div_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
        (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
          div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _)))
  · exact le_rfl

/-- Marginal discrete mass function of `(lowerRecordVal Y 2, upperRecordVal Y 2)`
(`(Y_{(3)}, Y^{(3)})`). -/
def discreteLower3Upper3PMF (p : PMF ℝ) (y₂ z₂ : ℝ) : ℝ :=
  if y₂ < z₂ then
    (p y₂).toReal * (p z₂).toReal *
      ∑' x : ℝ, (Ioo y₂ z₂).indicator
        (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
          (∑' y₁ : ℝ, (Ioo y₂ t).indicator
            (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) *
          (∑' z₁ : ℝ, (Ioo t z₂).indicator
            (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁)) x
  else 0
theorem discreteLower3Upper3PMF_def (p : PMF ℝ) (y₂ z₂ : ℝ) :
    discreteLower3Upper3PMF p y₂ z₂ =
      if y₂ < z₂ then
        (p y₂).toReal * (p z₂).toReal *
          ∑' x : ℝ, (Ioo y₂ z₂).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
              (∑' y₁ : ℝ, (Ioo y₂ t).indicator
                (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) *
              (∑' z₁ : ℝ, (Ioo t z₂).indicator
                (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁)) x
      else 0 := (rfl)
@[simp, grind =] theorem discreteLower3Upper3PMF_self (p : PMF ℝ) (y : ℝ) :
    discreteLower3Upper3PMF p y y = 0 := by simp [discreteLower3Upper3PMF_def]
/-- Nonnegativity of `discreteLower3Upper3PMF`. -/
theorem discreteLower3Upper3PMF_nonneg (p : PMF ℝ) (y₂ z₂ : ℝ) :
    0 ≤ discreteLower3Upper3PMF p y₂ z₂ := by
  rw [discreteLower3Upper3PMF_def]; split_ifs
  · refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦ mul_nonneg (mul_nonneg
        (div_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
        (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
          div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _)))
        (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
          div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _))))
  · exact le_rfl

end MarginalDefinitions

/-! ### 3. Explicit `Summable` Guards for All Marginal Record Series -/

section SummabilityGuards

private lemma indicator_Ioo_div_one_sub_cdf_le {p : PMF ℝ} {z₂ : ℝ} (hz₂ : z₂ ∈ p.support)
    (t z₁ : ℝ) :
    (Ioo t z₂).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁ ≤
      (p z₁).toReal / (p z₂).toReal := by
  have hpz₂ : 0 < (p z₂).toReal := (toReal_pmf_pos_iff p z₂).mpr hz₂
  by_cases hz₁ : z₁ ∈ Ioo t z₂
  · rw [indicator_of_mem hz₁]
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hpz₂
      (toReal_pmf_le_one_sub_cdf_of_lt p hz₁.2)
  · rw [indicator_of_notMem hz₁]; exact div_nonneg ENNReal.toReal_nonneg hpz₂.le

/-- Summability of the inner upper-record series on `Ioo t z₂` when `z₂ ∈ p.support`. -/
theorem summable_Ioo_toReal_pmf_div_one_sub_cdf {p : PMF ℝ} {z₂ : ℝ} (hz₂ : z₂ ∈ p.support)
    (t : ℝ) :
    Summable (fun z₁ ↦
      (Ioo t z₂).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
    (indicator_Ioo_div_one_sub_cdf_le hz₂ t) ((summable_toReal_pmf p).div_const _)

private lemma tsum_Ioo_div_one_sub_cdf_le {p : PMF ℝ} {z₂ : ℝ} (hz₂ : z₂ ∈ p.support) (t : ℝ) :
    (∑' z₁ : ℝ, (Ioo t z₂).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁) ≤
      1 / (p z₂).toReal := by
  calc (∑' z₁ : ℝ, (Ioo t z₂).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁) ≤
        ∑' z₁ : ℝ, (p z₁).toReal / (p z₂).toReal :=
        (summable_Ioo_toReal_pmf_div_one_sub_cdf hz₂ t).tsum_le_tsum
          (indicator_Ioo_div_one_sub_cdf_le hz₂ t) ((summable_toReal_pmf p).div_const _)
    _ = 1 / (p z₂).toReal := by rw [tsum_div_const, tsum_toReal_pmf]

private lemma indicator_Ioo_div_strictCdf_le {p : PMF ℝ} {y₂ : ℝ} (hy₂ : y₂ ∈ p.support)
    (t y₁ : ℝ) :
    (Ioo y₂ t).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁ ≤
      (p y₁).toReal / (p y₂).toReal := by
  have hpy₂ : 0 < (p y₂).toReal := (toReal_pmf_pos_iff p y₂).mpr hy₂
  by_cases hy₁ : y₁ ∈ Ioo y₂ t
  · rw [indicator_of_mem hy₁]
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hpy₂
      (toReal_pmf_le_strictCdf_of_lt p hy₁.1)
  · rw [indicator_of_notMem hy₁]; exact div_nonneg ENNReal.toReal_nonneg hpy₂.le

/-- Summability of the inner lower-record series on `Ioo y₂ t` when `y₂ ∈ p.support`. -/
theorem summable_Ioo_toReal_pmf_div_strictCdf {p : PMF ℝ} {y₂ : ℝ} (hy₂ : y₂ ∈ p.support)
    (t : ℝ) :
    Summable (fun y₁ ↦
      (Ioo y₂ t).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _))
    (indicator_Ioo_div_strictCdf_le hy₂ t) ((summable_toReal_pmf p).div_const _)

private lemma tsum_Ioo_div_strictCdf_le {p : PMF ℝ} {y₂ : ℝ} (hy₂ : y₂ ∈ p.support) (t : ℝ) :
    (∑' y₁ : ℝ, (Ioo y₂ t).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) ≤
      1 / (p y₂).toReal := by
  calc (∑' y₁ : ℝ, (Ioo y₂ t).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) ≤
        ∑' y₁ : ℝ, (p y₁).toReal / (p y₂).toReal :=
        (summable_Ioo_toReal_pmf_div_strictCdf hy₂ t).tsum_le_tsum
          (indicator_Ioo_div_strictCdf_le hy₂ t) ((summable_toReal_pmf p).div_const _)
    _ = 1 / (p y₂).toReal := by rw [tsum_div_const, tsum_toReal_pmf]

private lemma core_val_le {p : PMF ℝ} {y z t : ℝ} (hy : y ∈ p.support) (hz : z ∈ p.support)
    (ht : t ∈ Ioo y z) :
    (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) ≤
      (p t).toReal / ((p y).toReal * (p z).toReal) := by
  have hpy : 0 < (p y).toReal := (toReal_pmf_pos_iff p y).mpr hy
  have hpz : 0 < (p z).toReal := (toReal_pmf_pos_iff p z).mpr hz
  exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (mul_pos hpy hpz)
    (mul_le_mul (toReal_pmf_le_strictCdf_of_lt p ht.1) (toReal_pmf_le_one_sub_cdf_of_lt p ht.2)
      hpz.le (strictCdf_nonneg _ _))

/-- Summability of the series in `discreteLower2Upper2PMF` when `y, z ∈ p.support`. -/
theorem summable_discreteLower2Upper2_series {p : PMF ℝ} {y z : ℝ}
    (hy : y ∈ p.support) (hz : z ∈ p.support) :
    Summable (fun x ↦ (Ioo y z).indicator
      (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x) := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ indicator_apply_nonneg fun _ ↦ div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
    (fun x ↦ ?_) ((summable_toReal_pmf p).div_const ((p y).toReal * (p z).toReal))
  by_cases hx : x ∈ Ioo y z
  · rw [indicator_of_mem hx]; exact core_val_le hy hz hx
  · rw [indicator_of_notMem hx]
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Summability of the outer series in `discreteLower2Upper3PMF` when `y₁, z₂ ∈ p.support`. -/
theorem summable_discreteLower2Upper3_series {p : PMF ℝ} {y₁ z₂ : ℝ}
    (hy₁ : y₁ ∈ p.support) (hz₂ : z₂ ∈ p.support) :
    Summable (fun x ↦ (Ioo y₁ z₂).indicator
      (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
        ∑' z₁ : ℝ, (Ioo t z₂).indicator
          (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁) x) := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ indicator_apply_nonneg fun _ ↦ mul_nonneg
      (div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _))))
    (fun x ↦ ?_)
    (((summable_toReal_pmf p).div_const ((p y₁).toReal * (p z₂).toReal)).mul_right
      (1 / (p z₂).toReal))
  by_cases hx : x ∈ Ioo y₁ z₂
  · rw [indicator_of_mem hx]
    exact mul_le_mul (core_val_le hy₁ hz₂ hx) (tsum_Ioo_div_one_sub_cdf_le hz₂ x)
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
      (div_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      (div_nonneg zero_le_one ENNReal.toReal_nonneg)

/-- Summability of the outer series in `discreteLower3Upper2PMF` when `y₂, z₁ ∈ p.support`. -/
theorem summable_discreteLower3Upper2_series {p : PMF ℝ} {y₂ z₁ : ℝ}
    (hy₂ : y₂ ∈ p.support) (hz₁ : z₁ ∈ p.support) :
    Summable (fun x ↦ (Ioo y₂ z₁).indicator
      (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
        ∑' y₁ : ℝ, (Ioo y₂ t).indicator
          (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) x) := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ indicator_apply_nonneg fun _ ↦ mul_nonneg
      (div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _)))
    (fun x ↦ ?_)
    (((summable_toReal_pmf p).div_const ((p y₂).toReal * (p z₁).toReal)).mul_right
      (1 / (p y₂).toReal))
  by_cases hx : x ∈ Ioo y₂ z₁
  · rw [indicator_of_mem hx]
    exact mul_le_mul (core_val_le hy₂ hz₁ hx) (tsum_Ioo_div_strictCdf_le hy₂ x)
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _))
      (div_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      (div_nonneg zero_le_one ENNReal.toReal_nonneg)

/-- Summability of the outer series in `discreteLower3Upper3PMF` when `y₂, z₂ ∈ p.support`. -/
theorem summable_discreteLower3Upper3_series {p : PMF ℝ} {y₂ z₂ : ℝ}
    (hy₂ : y₂ ∈ p.support) (hz₂ : z₂ ∈ p.support) :
    Summable (fun x ↦ (Ioo y₂ z₂).indicator
      (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
        (∑' y₁ : ℝ, (Ioo y₂ t).indicator
          (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁) *
        (∑' z₁ : ℝ, (Ioo t z₂).indicator
          (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁)) x) := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ indicator_apply_nonneg fun _ ↦ mul_nonneg (mul_nonneg
      (div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _))))
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _)))
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _))))
    (fun x ↦ ?_)
    ((((summable_toReal_pmf p).div_const ((p y₂).toReal * (p z₂).toReal)).mul_right
      (1 / (p y₂).toReal)).mul_right (1 / (p z₂).toReal))
  by_cases hx : x ∈ Ioo y₂ z₂
  · rw [indicator_of_mem hx]
    exact mul_le_mul
      (mul_le_mul (core_val_le hy₂ hz₂ hx) (tsum_Ioo_div_strictCdf_le hy₂ x)
        (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
          div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _))
        (div_nonneg ENNReal.toReal_nonneg
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
      (tsum_Ioo_div_one_sub_cdf_le hz₂ x)
      (tsum_nonneg fun _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
      (mul_nonneg (div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (div_nonneg zero_le_one ENNReal.toReal_nonneg))
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (mul_nonneg (div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      (div_nonneg zero_le_one ENNReal.toReal_nonneg))
      (div_nonneg zero_le_one ENNReal.toReal_nonneg)

end SummabilityGuards

/-! ### 4. Seven Marginal `tsum` Identities for `Z_2` and `Z_3` -/

section MarginalIdentities

private lemma summable_Iio_div_strictCdf (p : PMF ℝ) (y₁ : ℝ) :
    Summable (fun y₂ ↦
      (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂) :=
  ((summable_indicator_toReal_pmf p (Iio y₁)).div_const
    (strictCdf p.toMeasure y₁)).congr fun y₂ ↦ by
    by_cases h : y₂ ∈ Iio y₁ <;> simp [h]

private lemma tsum_Iio_div_strictCdf {p : PMF ℝ} {y₁ : ℝ} (hy₁ : 0 < strictCdf p.toMeasure y₁) :
    (∑' y₂ : ℝ, (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂) = 1 := by
  have heq : (fun y₂ ↦ (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂) =
      fun y₂ ↦ (Iio y₁).indicator (fun s ↦ (p s).toReal) y₂ / strictCdf p.toMeasure y₁ := by
    ext y₂; by_cases h : y₂ ∈ Iio y₁ <;> simp [h]
  rw [heq, tsum_div_const, ← strictCdf_toMeasure_eq_tsum p y₁, div_self hy₁.ne']

private lemma summable_Ioi_div_one_sub_cdf (p : PMF ℝ) (z₁ : ℝ) :
    Summable (fun z₂ ↦
      (Ioi z₁).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure z₁)) z₂) :=
  ((summable_indicator_toReal_pmf p (Ioi z₁)).div_const
    (1 - cdf p.toMeasure z₁)).congr fun z₂ ↦ by
    by_cases h : z₂ ∈ Ioi z₁ <;> simp [h]

private lemma tsum_Ioi_div_one_sub_cdf {p : PMF ℝ} {z₁ : ℝ} (hz₁ : cdf p.toMeasure z₁ < 1) :
    (∑' z₂ : ℝ,
      (Ioi z₁).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure z₁)) z₂) = 1 := by
  have heq : (fun z₂ ↦ (Ioi z₁).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure z₁)) z₂) =
      fun z₂ ↦ (Ioi z₁).indicator (fun s ↦ (p s).toReal) z₂ / (1 - cdf p.toMeasure z₁) := by
    ext z₂; by_cases h : z₂ ∈ Ioi z₁ <;> simp [h]
  rw [heq, tsum_div_const, tsum_Ioi_toReal_pmf_eq_one_sub_cdf, div_self (sub_ne_zero.mpr hz₁.ne')]

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (htop : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  have hnn : Summable (fun i ↦ Real.toNNReal (f i)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp htop
  exact (NNReal.summable_coe.mpr hnn).congr fun i ↦ Real.coe_toNNReal (f i) (hf i)

private lemma tsum_eq_toReal_tsum_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑' i, f i = (∑' i, ENNReal.ofReal (f i)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  exact tsum_congr fun i ↦ (ENNReal.toReal_ofReal (hf i)).symm

private lemma summable_and_tsum_prod2 {α β : Type*} {g : α → β → ℝ}
    (hg : ∀ a b, 0 ≤ g a b) (hb : ∀ a, Summable (g a))
    (ha : Summable (fun a ↦ ∑' b, g a b)) :
    Summable (fun q : α × β ↦ g q.1 q.2) ∧
      (∑' q : α × β, g q.1 q.2) = ∑' a, ∑' b, g a b := by
  have hprod : (∑' q : α × β, ENNReal.ofReal (g q.1 q.2)) =
      ENNReal.ofReal (∑' a, ∑' b, g a b) := by
    rw [tsum_prod', ENNReal.ofReal_tsum_of_nonneg (fun a ↦ tsum_nonneg (hg a)) ha]
    exact tsum_congr fun a ↦ (ENNReal.ofReal_tsum_of_nonneg (hg a) (hb a)).symm
  refine ⟨summable_of_tsum_ofReal_ne_top (fun q ↦ hg q.1 q.2)
    (hprod ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [tsum_eq_toReal_tsum_ofReal (fun q : α × β ↦ g q.1 q.2) (fun q ↦ hg q.1 q.2), hprod,
    ENNReal.toReal_ofReal (tsum_nonneg fun a ↦ tsum_nonneg (hg a))]

private lemma summable_and_tsum_prod3 {α β γ : Type*} {u : α → ℝ} {v : α → β → ℝ} {w : α → γ → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ a b, 0 ≤ v a b) (hw : ∀ a c, 0 ≤ w a c)
    (hv_sum : ∀ a, Summable (v a)) (hw_sum : ∀ a, Summable (w a))
    (hout : Summable (fun a ↦ u a * (∑' b, v a b) * (∑' c, w a c))) :
    Summable (fun q : α × β × γ ↦ u q.1 * v q.1 q.2.1 * w q.1 q.2.2) ∧
      (∑' q : α × β × γ, u q.1 * v q.1 q.2.1 * w q.1 q.2.2) =
        (∑' a, u a * (∑' b, v a b) * (∑' c, w a c)) ∧
      (∑' a, ∑' b, ∑' c, u a * v a b * w a c) =
        ∑' a, u a * (∑' b, v a b) * (∑' c, w a c) := by
  have hbc : ∀ a, (∑' b, ∑' c, u a * v a b * w a c) =
      u a * (∑' b, v a b) * (∑' c, w a c) := fun a ↦ by
    simp_rw [tsum_mul_left, tsum_mul_right, tsum_mul_left]
  have hinner : ∀ a, Summable (fun r : β × γ ↦ u a * v a r.1 * w a r.2) ∧
      (∑' r : β × γ, u a * v a r.1 * w a r.2) = u a * (∑' b, v a b) * (∑' c, w a c) := by
    intro a
    have hb : Summable (fun b ↦ ∑' c, u a * v a b * w a c) := by
      simp_rw [tsum_mul_left]
      exact ((hv_sum a).mul_left (u a)).mul_right (∑' c, w a c)
    obtain ⟨hs, hj⟩ := summable_and_tsum_prod2
      (fun b c ↦ mul_nonneg (mul_nonneg (hu a) (hv a b)) (hw a c))
      (fun b ↦ (hw_sum a).mul_left (u a * v a b)) hb
    exact ⟨hs, hj.trans (hbc a)⟩
  obtain ⟨hsum, hjoint⟩ := summable_and_tsum_prod2
    (g := fun a (r : β × γ) ↦ u a * v a r.1 * w a r.2)
    (fun a r ↦ mul_nonneg (mul_nonneg (hu a) (hv a r.1)) (hw a r.2))
    (fun a ↦ (hinner a).1) (hout.congr fun a ↦ ((hinner a).2).symm)
  exact ⟨hsum, hjoint.trans (tsum_congr fun a ↦ (hinner a).2), tsum_congr hbc⟩

private lemma pmf2_snd_eq (p : PMF ℝ) (y₁ y₂ y₃ : ℝ) :
    discreteJointRecordPMF2 p y₁ y₂ y₃ =
      (if y₁ < y₃ then
          (p y₁).toReal * (p y₃).toReal / (strictCdf p.toMeasure y₁ * (1 - cdf p.toMeasure y₁))
        else 0) * (Iio y₁).indicator (fun z ↦ (p z).toReal) y₂ := by
  rw [discreteJointRecordPMF2_eq_div]
  by_cases h13 : y₁ < y₃ <;> by_cases h21 : y₂ < y₁
  · rw [indicator_of_mem h21]; simp only [h13, h21, and_self, ↓reduceIte]; ring
  · rw [indicator_of_notMem h21]; simp [h13, h21]
  · simp [h13]
  · simp [h13]

/-- Summability of `y₂ ↦ discreteJointRecordPMF2 p y₁ y₂ y₃` for every `p : PMF ℝ`. -/
theorem summable_discreteJointRecordPMF2_snd (p : PMF ℝ) (y₁ y₃ : ℝ) :
    Summable (fun y₂ ↦ discreteJointRecordPMF2 p y₁ y₂ y₃) := by
  simp_rw [pmf2_snd_eq]; exact (summable_indicator_toReal_pmf p (Iio y₁)).mul_left _

/-- Marginalization of `discreteJointRecordPMF2` over the lower record `y₂` recovers
`discreteInitialUpper2PMF` when `y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁`. -/
theorem tsum_discreteJointRecordPMF2_snd {p : PMF ℝ} {y₁ : ℝ}
    (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁) (y₃ : ℝ) :
    ∑' y₂, discreteJointRecordPMF2 p y₁ y₂ y₃ = discreteInitialUpper2PMF p y₁ y₃ := by
  simp_rw [pmf2_snd_eq]
  rw [tsum_mul_left, ← strictCdf_toMeasure_eq_tsum p y₁, discreteInitialUpper2PMF_def]
  split_ifs with h13
  · by_cases hmem : y₁ ∈ p.support
    · have hpos : strictCdf p.toMeasure y₁ ≠ 0 := (hy₁ hmem).ne'
      simp only [div_eq_mul_inv, mul_inv]
      calc (p y₁).toReal * (p y₃).toReal *
            ((strictCdf p.toMeasure y₁)⁻¹ * (1 - cdf p.toMeasure y₁)⁻¹) *
            strictCdf p.toMeasure y₁
          = (p y₁).toReal * (1 - cdf p.toMeasure y₁)⁻¹ * (p y₃).toReal *
              (strictCdf p.toMeasure y₁ * (strictCdf p.toMeasure y₁)⁻¹) := by ring
        _ = (p y₁).toReal * (1 - cdf p.toMeasure y₁)⁻¹ * (p y₃).toReal := by
              rw [mul_inv_cancel₀ hpos, mul_one]
    · simp [(toReal_pmf_eq_zero_iff p y₁).mpr hmem]
  · simp

private lemma pmf2_fst_eq (p : PMF ℝ) (y₁ y z : ℝ) :
    discreteJointRecordPMF2 p y₁ y z =
      (p y).toReal * (p z).toReal *
        (Ioo y z).indicator
          (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) y₁ := by
  rw [discreteJointRecordPMF2_eq_div]
  by_cases hy₁ : y₁ ∈ Ioo y z
  · rw [indicator_of_mem hy₁]; simp only [hy₁.1, hy₁.2, and_self, ↓reduceIte]; ring
  · rw [indicator_of_notMem hy₁, mul_zero]; split_ifs with hlt
    · exact False.elim (hy₁ ⟨hlt.1, hlt.2⟩)
    · rfl

/-- Summability of `y₁ ↦ discreteJointRecordPMF2 p y₁ y z` for every `p : PMF ℝ`. -/
theorem summable_discreteJointRecordPMF2_fst (p : PMF ℝ) (y z : ℝ) :
    Summable (fun y₁ ↦ discreteJointRecordPMF2 p y₁ y z) := by
  by_cases hmem : y ∈ p.support ∧ z ∈ p.support
  · simp_rw [pmf2_fst_eq]
    exact (summable_discreteLower2Upper2_series hmem.1 hmem.2).mul_left _
  · refine summable_zero.congr fun y₁ ↦ ?_
    rw [pmf2_fst_eq]
    have hzero : (p y).toReal = 0 ∨ (p z).toReal = 0 := by
      simp only [toReal_pmf_eq_zero_iff]; tauto
    rcases hzero with h0 | h0 <;> simp [h0]

/-- Unconditional marginalization of `discreteJointRecordPMF2` over the initial observation `y₁`
yields `discreteLower2Upper2PMF` for every `p : PMF ℝ`. -/
theorem tsum_discreteJointRecordPMF2_fst (p : PMF ℝ) (y z : ℝ) :
    ∑' y₁, discreteJointRecordPMF2 p y₁ y z = discreteLower2Upper2PMF p y z := by
  rw [discreteLower2Upper2PMF_def]; split_ifs with hyz
  · simp_rw [pmf2_fst_eq, tsum_mul_left]
  · convert tsum_zero with y₁
    rw [discreteJointRecordPMF2_eq_div]; split_ifs with hlt
    · exact False.elim (hyz (hlt.1.trans hlt.2))
    · rfl

private lemma pmf3_lower23_eq (p : PMF ℝ) {x z₁ z₂ : ℝ} (hxz₁ : x < z₁) (hz₁₂ : z₁ < z₂)
    (y₁ y₂ : ℝ) :
    discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ =
      ((p x).toReal * (p z₁).toReal * (p z₂).toReal /
          (strictCdf p.toMeasure x * (1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁)) *
          (Iio x).indicator (fun t ↦ (p t).toReal) y₁) *
        (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂ := by
  rw [discreteJointRecordPMF3_eq_div]; split_ifs with hlt
  · rcases hlt with ⟨hy₂₁, hy₁x, -, -⟩
    rw [indicator_of_mem (s := Iio x) hy₁x, indicator_of_mem (s := Iio y₁) hy₂₁]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · by_cases hy₁ : y₁ ∈ Iio x
    · have hy₂ : y₂ ∉ Iio y₁ := fun hy₂ ↦ hlt ⟨hy₂, hy₁, hxz₁, hz₁₂⟩
      rw [indicator_of_notMem hy₂, mul_zero]
    · rw [indicator_of_notMem hy₁, mul_zero, zero_mul]

private lemma lower23_prod2 (p : PMF ℝ) (x z₁ z₂ : ℝ) :
    Summable (fun q : ℝ × ℝ ↦ discreteJointRecordPMF3 p x q.1 q.2 z₁ z₂) ∧
      (∑' q : ℝ × ℝ, discreteJointRecordPMF3 p x q.1 q.2 z₁ z₂) =
        ∑' y₁, ∑' y₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ := by
  by_cases hlt : x < z₁ ∧ z₁ < z₂
  · let c := (p x).toReal * (p z₁).toReal * (p z₂).toReal /
        (strictCdf p.toMeasure x * (1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁))
    have hc : 0 ≤ c := div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _)))
        (sub_nonneg.mpr (cdf_le_one _ _)))
    have hu : ∀ y₁, 0 ≤ c * (Iio x).indicator (fun t ↦ (p t).toReal) y₁ :=
      fun _ ↦ mul_nonneg hc (indicator_apply_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    have hv : ∀ y₁ y₂,
        0 ≤ (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂ :=
      fun _ _ ↦ indicator_apply_nonneg fun _ ↦
        div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _)
    have ha : Summable (fun y₁ ↦ ∑' y₂, (c * (Iio x).indicator (fun t ↦ (p t).toReal) y₁) *
        (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂) := by
      refine Summable.of_nonneg_of_le
        (fun y₁ ↦ tsum_nonneg fun y₂ ↦ mul_nonneg (hu y₁) (hv y₁ y₂))
        (fun y₁ ↦ ?_) ((summable_indicator_toReal_pmf p (Iio x)).mul_left c)
      rw [tsum_mul_left]
      have hts : (∑' y₂,
          (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂) ≤ 1 := by
        rcases eq_or_lt_of_le (strictCdf_nonneg p.toMeasure y₁) with hs0 | hspos
        · simp [← hs0]
        · rw [tsum_Iio_div_strictCdf hspos]
      exact mul_le_of_le_one_right (hu y₁) hts
    obtain ⟨hs, hj⟩ := summable_and_tsum_prod2 (fun y₁ y₂ ↦ mul_nonneg (hu y₁) (hv y₁ y₂))
      (fun y₁ ↦ (summable_Iio_div_strictCdf p y₁).mul_left _) ha
    refine ⟨hs.congr fun q ↦ (pmf3_lower23_eq p hlt.1 hlt.2 q.1 q.2).symm, ?_⟩
    rw [tsum_congr (fun q : ℝ × ℝ ↦ pmf3_lower23_eq p hlt.1 hlt.2 q.1 q.2), hj]
    exact tsum_congr fun y₁ ↦ tsum_congr fun y₂ ↦ (pmf3_lower23_eq p hlt.1 hlt.2 y₁ y₂).symm
  · have hzero : ∀ y₁ y₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ = 0 := fun y₁ y₂ ↦ by
      rw [discreteJointRecordPMF3_eq_div]; split_ifs with hchain
      · exact False.elim (hlt ⟨hchain.2.2.1, hchain.2.2.2⟩)
      · rfl
    exact ⟨summable_zero.congr fun q ↦ (hzero q.1 q.2).symm, by simp [hzero]⟩

/-- Summability of `(y₁, y₂) ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂` on `ℝ × ℝ`. -/
theorem summable_discreteJointRecordPMF3_lower23 (p : PMF ℝ) (x z₁ z₂ : ℝ) :
    Summable (fun q : ℝ × ℝ ↦ discreteJointRecordPMF3 p x q.1 q.2 z₁ z₂) :=
  (lower23_prod2 p x z₁ z₂).1

/-- Iterated `tsum` marginalization `∑' y₁, ∑' y₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂`
equals `discreteInitialUpper2Upper3PMF p x z₁ z₂`. -/
theorem tsum_iterated_discreteJointRecordPMF3_lower23 {p : PMF ℝ}
    (hlo : ∀ t ∈ p.support, 0 < strictCdf p.toMeasure t) (x z₁ z₂ : ℝ) :
    (∑' y₁, ∑' y₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
      discreteInitialUpper2Upper3PMF p x z₁ z₂ := by
  rw [discreteInitialUpper2Upper3PMF_def]; split_ifs with hlt
  · simp_rw [pmf3_lower23_eq p hlt.1 hlt.2]
    have hstep : (∑' y₁ : ℝ, ∑' y₂ : ℝ, ((p x).toReal * (p z₁).toReal * (p z₂).toReal /
          (strictCdf p.toMeasure x * (1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁)) *
          (Iio x).indicator (fun t ↦ (p t).toReal) y₁) *
        (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂) =
        ((p x).toReal * (p z₁).toReal * (p z₂).toReal /
          (strictCdf p.toMeasure x * (1 - cdf p.toMeasure x) * (1 - cdf p.toMeasure z₁))) *
        strictCdf p.toMeasure x := by
      rw [strictCdf_toMeasure_eq_tsum p x, ← tsum_mul_left]
      refine tsum_congr fun y₁ ↦ ?_; rw [tsum_mul_left]
      by_cases hy₁ : y₁ ∈ p.support
      · rw [tsum_Iio_div_strictCdf (hlo y₁ hy₁), mul_one]
      · have h0 : (Iio x).indicator (fun t ↦ (p t).toReal) y₁ = 0 := by
          by_cases hx : y₁ ∈ Iio x <;> simp [hx, (toReal_pmf_eq_zero_iff p y₁).mpr hy₁]
        simp [h0]
    rw [hstep]
    by_cases hx : x ∈ p.support
    · have hsx : strictCdf p.toMeasure x ≠ 0 := (hlo x hx).ne'
      simp only [div_eq_mul_inv, mul_inv]
      calc (p x).toReal * (p z₁).toReal * (p z₂).toReal *
            ((strictCdf p.toMeasure x)⁻¹ * (1 - cdf p.toMeasure x)⁻¹ *
              (1 - cdf p.toMeasure z₁)⁻¹) * strictCdf p.toMeasure x
          = (p x).toReal * (p z₁).toReal * (p z₂).toReal *
              ((1 - cdf p.toMeasure x)⁻¹ * (1 - cdf p.toMeasure z₁)⁻¹) *
              (strictCdf p.toMeasure x * (strictCdf p.toMeasure x)⁻¹) := by ring
        _ = (p x).toReal * (p z₁).toReal * (p z₂).toReal *
              ((1 - cdf p.toMeasure x)⁻¹ * (1 - cdf p.toMeasure z₁)⁻¹) := by
              rw [mul_inv_cancel₀ hsx, mul_one]
    · simp [(toReal_pmf_eq_zero_iff p x).mpr hx]
  · have hzero : ∀ y₁ y₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂ = 0 := fun y₁ y₂ ↦ by
      rw [discreteJointRecordPMF3_eq_div]; split_ifs with hchain
      · exact False.elim (hlt ⟨hchain.2.2.1, hchain.2.2.2⟩)
      · rfl
    simp [hzero]

/-- Joint `tsum` marginalization of `discreteJointRecordPMF3` over `(y₁, y₂)` recovers
`discreteInitialUpper2Upper3PMF` when `∀ t ∈ p.support, 0 < strictCdf p.toMeasure t`. -/
theorem tsum_discreteJointRecordPMF3_lower23 {p : PMF ℝ}
    (hlo : ∀ t ∈ p.support, 0 < strictCdf p.toMeasure t) (x z₁ z₂ : ℝ) :
    ∑' q : ℝ × ℝ, discreteJointRecordPMF3 p x q.1 q.2 z₁ z₂ =
      discreteInitialUpper2Upper3PMF p x z₁ z₂ :=
  (lower23_prod2 p x z₁ z₂).2.trans (tsum_iterated_discreteJointRecordPMF3_lower23 hlo x z₁ z₂)

private lemma marginal3_schema (p : PMF ℝ) (a b : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) (v w : ℝ → ℝ → ℝ)
    (hzero_F : ¬ (a ∈ p.support ∧ b ∈ p.support ∧ a < b) → ∀ x r s, F x r s = 0)
    (heq_F : a < b → ∀ x r s,
      F x r s = ((p a).toReal * (p b).toReal *
        (Ioo a b).indicator
          (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x) *
        v x r * w x s)
    (hv0 : ∀ x r, 0 ≤ v x r) (hw0 : ∀ x s, 0 ≤ w x s)
    (hv_sum : a ∈ p.support → ∀ x, Summable (v x))
    (hw_sum : b ∈ p.support → ∀ x, Summable (w x))
    (hser : a ∈ p.support → b ∈ p.support →
      Summable (fun x ↦ (Ioo a b).indicator
        (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
          (∑' r, v t r) * (∑' s, w t s)) x)) :
    Summable (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) ∧
      (∑' q : ℝ × ℝ × ℝ, F q.1 q.2.1 q.2.2) =
        (if a < b then (p a).toReal * (p b).toReal *
          ∑' x, (Ioo a b).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
              (∑' r, v t r) * (∑' s, w t s)) x
         else 0) ∧
      (∑' x, ∑' r, ∑' s, F x r s) = ∑' q : ℝ × ℝ × ℝ, F q.1 q.2.1 q.2.2 := by
  by_cases hmem : a ∈ p.support ∧ b ∈ p.support ∧ a < b
  · rcases hmem with ⟨ha, hb, hab⟩
    have hu_eq : ∀ x,
        ((p a).toReal * (p b).toReal * (Ioo a b).indicator
          (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x) *
          (∑' r, v x r) * (∑' s, w x s) =
        (p a).toReal * (p b).toReal * (Ioo a b).indicator
          (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
            (∑' r, v t r) * (∑' s, w t s)) x := fun x ↦ by
      by_cases hx : x ∈ Ioo a b
      · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring
    obtain ⟨hs, hj, hi⟩ := summable_and_tsum_prod3
      (u := fun x ↦ (p a).toReal * (p b).toReal * (Ioo a b).indicator
        (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x)
      (fun x ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (indicator_apply_nonneg fun _ ↦ div_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (strictCdf_nonneg _ _) (sub_nonneg.mpr (cdf_le_one _ _)))))
      hv0 hw0 (hv_sum ha) (hw_sum hb)
      (((hser ha hb).mul_left ((p a).toReal * (p b).toReal)).congr fun x ↦ (hu_eq x).symm)
    have hFq : ∀ q : ℝ × ℝ × ℝ, F q.1 q.2.1 q.2.2 = _ := fun q ↦ heq_F hab q.1 q.2.1 q.2.2
    have hj' : (∑' q : ℝ × ℝ × ℝ, F q.1 q.2.1 q.2.2) =
        ∑' x, ((p a).toReal * (p b).toReal * (Ioo a b).indicator
          (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x) *
          (∑' r, v x r) * (∑' s, w x s) := (tsum_congr hFq).trans hj
    have hi' : (∑' x, ∑' r, ∑' s, F x r s) =
        ∑' x, ((p a).toReal * (p b).toReal * (Ioo a b).indicator
          (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t))) x) *
          (∑' r, v x r) * (∑' s, w x s) :=
      (tsum_congr fun x ↦ tsum_congr fun r ↦ tsum_congr fun s ↦ heq_F hab x r s).trans hi
    refine ⟨hs.congr fun q ↦ (hFq q).symm, ?_, hi'.trans hj'.symm⟩
    simp only [hab, ↓reduceIte]
    rw [hj', ← tsum_mul_left]
    exact tsum_congr hu_eq
  · have hzF := hzero_F hmem
    refine ⟨summable_zero.congr fun q ↦ (hzF q.1 q.2.1 q.2.2).symm, ?_, by simp [hzF]⟩
    have hlhs : (∑' q : ℝ × ℝ × ℝ, F q.1 q.2.1 q.2.2) = 0 := by simp [hzF]
    rw [hlhs]; split_ifs with hab
    · have hzero : (p a).toReal = 0 ∨ (p b).toReal = 0 := by
        simp only [toReal_pmf_eq_zero_iff]; tauto
      rcases hzero with h0 | h0 <;> simp [h0]
    · rfl

private lemma lower2_upper2_all (p : PMF ℝ) (y₁ z₁ : ℝ) :
    let v := fun (_ : ℝ) y₂ ↦
      (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂
    let w := fun (_ : ℝ) z₂ ↦
      (Ioi z₁).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure z₁)) z₂
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 y₁ q.2.1 z₁ q.2.2) ∧
      (∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 y₁ q.2.1 z₁ q.2.2) =
        (if y₁ < z₁ then (p y₁).toReal * (p z₁).toReal *
          ∑' x, (Ioo y₁ z₁).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
              (∑' y₂, v t y₂) * (∑' z₂, w t z₂)) x else 0) ∧
      (∑' x, ∑' y₂, ∑' z₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
        ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 y₁ q.2.1 z₁ q.2.2 := by
  refine marginal3_schema p y₁ z₁
    (fun x y₂ z₂ ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) _ _ ?_ ?_
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _))
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
    (fun _ _ ↦ summable_Iio_div_strictCdf p y₁)
    (fun _ _ ↦ summable_Ioi_div_one_sub_cdf p z₁) ?_
  · intro hmem x y₂ z₂; rw [discreteJointRecordPMF3_def]; split_ifs with hfull
    · exact False.elim (hmem ⟨hfull.2.1, hfull.2.2.2.1,
        hfull.2.2.2.2.2.2.1.trans hfull.2.2.2.2.2.2.2.1⟩)
    · rfl
  · intro _ x y₂ z₂; rw [discreteJointRecordPMF3_eq_div]; split_ifs with hlt
    · rcases hlt with ⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩
      rw [indicator_of_mem (s := Ioo y₁ z₁) ⟨hy₁x, hxz₁⟩,
        indicator_of_mem (s := Iio y₁) hy₂₁, indicator_of_mem (s := Ioi z₁) hz₁₂]
      simp only [div_eq_mul_inv, mul_inv]; ring
    · by_cases hx : x ∈ Ioo y₁ z₁
      · by_cases hy₂ : y₂ ∈ Iio y₁
        · have hz₂ : z₂ ∉ Ioi z₁ := fun hz₂ ↦ hlt ⟨hy₂, hx.1, hx.2, hz₂⟩
          rw [indicator_of_notMem hz₂, mul_zero]
        · rw [indicator_of_notMem hy₂, mul_zero, zero_mul]
      · rw [indicator_of_notMem hx, mul_zero, zero_mul, zero_mul]
  · intro hy₁ hz₁
    refine (((summable_discreteLower2Upper2_series hy₁ hz₁).mul_right
      (∑' r, (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) r)).mul_right
      (∑' s, (Ioi z₁).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure z₁)) s)).congr
      fun x ↦ ?_
    by_cases hx : x ∈ Ioo y₁ z₁
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring

/-- Summability of `(x, y₂, z₂) ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂` on `ℝ × ℝ × ℝ`. -/
theorem summable_discreteJointRecordPMF3_lower2_upper2 (p : PMF ℝ) (y₁ z₁ : ℝ) :
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 y₁ q.2.1 z₁ q.2.2) :=
  (lower2_upper2_all p y₁ z₁).1

/-- Consistency marginalization of `discreteJointRecordPMF3` over `(x, y₂, z₂)` recovers
`discreteLower2Upper2PMF p y₁ z₁`. -/
theorem tsum_discreteJointRecordPMF3_lower2_upper2 {p : PMF ℝ} {y₁ z₁ : ℝ}
    (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁)
    (hz₁ : z₁ ∈ p.support → cdf p.toMeasure z₁ < 1) :
    ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 y₁ q.2.1 z₁ q.2.2 =
      discreteLower2Upper2PMF p y₁ z₁ := by
  rw [(lower2_upper2_all p y₁ z₁).2.1, discreteLower2Upper2PMF_def]; split_ifs with hyz
  · by_cases hmem : y₁ ∈ p.support ∧ z₁ ∈ p.support
    · simp only [tsum_Iio_div_strictCdf (hy₁ hmem.1), tsum_Ioi_div_one_sub_cdf (hz₁ hmem.2),
        mul_one]
    · have hzero : (p y₁).toReal = 0 ∨ (p z₁).toReal = 0 := by
        simp only [toReal_pmf_eq_zero_iff]; tauto
      rcases hzero with h0 | h0 <;> simp [h0]
  · rfl

/-- Iterated `tsum` marginalization `∑' x, ∑' y₂, ∑' z₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂`
equals `discreteLower2Upper2PMF p y₁ z₁`. -/
theorem tsum_iterated_discreteJointRecordPMF3_lower2_upper2 {p : PMF ℝ} {y₁ z₁ : ℝ}
    (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁)
    (hz₁ : z₁ ∈ p.support → cdf p.toMeasure z₁ < 1) :
    (∑' x, ∑' y₂, ∑' z₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
      discreteLower2Upper2PMF p y₁ z₁ :=
  (lower2_upper2_all p y₁ z₁).2.2.trans (tsum_discreteJointRecordPMF3_lower2_upper2 hy₁ hz₁)

private lemma lower2_upper3_all (p : PMF ℝ) (y₁ z₂ : ℝ) :
    let v := fun (_ : ℝ) y₂ ↦
      (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) y₂
    let w := fun t z₁ ↦
      (Ioo t z₂).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 y₁ q.2.1 q.2.2 z₂) ∧
      (∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 y₁ q.2.1 q.2.2 z₂) =
        (if y₁ < z₂ then (p y₁).toReal * (p z₂).toReal *
          ∑' x, (Ioo y₁ z₂).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
              (∑' y₂, v t y₂) * (∑' z₁, w t z₁)) x else 0) ∧
      (∑' x, ∑' y₂, ∑' z₁, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
        ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 y₁ q.2.1 q.2.2 z₂ := by
  refine marginal3_schema p y₁ z₂
    (fun x y₂ z₁ ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) _ _ ?_ ?_
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _))
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
    (fun _ _ ↦ summable_Iio_div_strictCdf p y₁)
    (fun hz₂ x ↦ summable_Ioo_toReal_pmf_div_one_sub_cdf hz₂ x) ?_
  · intro hmem x y₂ z₁; rw [discreteJointRecordPMF3_def]; split_ifs with hfull
    · rcases hfull with ⟨-, hy₁_m, -, -, hz₂_m, -, hy₁x, hxz₁, hz₁₂⟩
      exact False.elim (hmem ⟨hy₁_m, hz₂_m, (hy₁x.trans hxz₁).trans hz₁₂⟩)
    · rfl
  · intro _ x y₂ z₁; rw [discreteJointRecordPMF3_eq_div]; split_ifs with hlt
    · rcases hlt with ⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩
      rw [indicator_of_mem (s := Ioo y₁ z₂) ⟨hy₁x, hxz₁.trans hz₁₂⟩,
        indicator_of_mem (s := Iio y₁) hy₂₁, indicator_of_mem (s := Ioo x z₂) ⟨hxz₁, hz₁₂⟩]
      simp only [div_eq_mul_inv, mul_inv]; ring
    · by_cases hx : x ∈ Ioo y₁ z₂
      · by_cases hy₂ : y₂ ∈ Iio y₁
        · have hz₁ : z₁ ∉ Ioo x z₂ := fun hz₁ ↦ hlt ⟨hy₂, hx.1, hz₁.1, hz₁.2⟩
          rw [indicator_of_notMem hz₁, mul_zero]
        · rw [indicator_of_notMem hy₂, mul_zero, zero_mul]
      · rw [indicator_of_notMem hx, mul_zero, zero_mul, zero_mul]
  · intro hy₁ hz₂
    refine ((summable_discreteLower2Upper3_series hy₁ hz₂).mul_right
      (∑' r, (Iio y₁).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure y₁) r)).congr
      fun x ↦ ?_
    by_cases hx : x ∈ Ioo y₁ z₂
    · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring

/-- Summability of `(x, y₂, z₁) ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂` on `ℝ × ℝ × ℝ`. -/
theorem summable_discreteJointRecordPMF3_lower2_upper3 (p : PMF ℝ) (y₁ z₂ : ℝ) :
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 y₁ q.2.1 q.2.2 z₂) :=
  (lower2_upper3_all p y₁ z₂).1

/-- Joint `tsum` marginalization of `discreteJointRecordPMF3` over `(x, y₂, z₁)` yields
`discreteLower2Upper3PMF p y₁ z₂` when `y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁`. -/
theorem tsum_discreteJointRecordPMF3_lower2_upper3 {p : PMF ℝ} {y₁ : ℝ}
    (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁) (z₂ : ℝ) :
    ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 y₁ q.2.1 q.2.2 z₂ =
      discreteLower2Upper3PMF p y₁ z₂ := by
  rw [(lower2_upper3_all p y₁ z₂).2.1, discreteLower2Upper3PMF_def]; split_ifs with hyz
  · by_cases hy₁_m : y₁ ∈ p.support
    · simp only [tsum_Iio_div_strictCdf (hy₁ hy₁_m), mul_one]
    · simp [(toReal_pmf_eq_zero_iff p y₁).mpr hy₁_m]
  · rfl

/-- Iterated `tsum` marginalization `∑' x, ∑' y₂, ∑' z₁, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂`
equals `discreteLower2Upper3PMF p y₁ z₂`. -/
theorem tsum_iterated_discreteJointRecordPMF3_lower2_upper3 {p : PMF ℝ} {y₁ : ℝ}
    (hy₁ : y₁ ∈ p.support → 0 < strictCdf p.toMeasure y₁) (z₂ : ℝ) :
    (∑' x, ∑' y₂, ∑' z₁, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
      discreteLower2Upper3PMF p y₁ z₂ :=
  (lower2_upper3_all p y₁ z₂).2.2.trans (tsum_discreteJointRecordPMF3_lower2_upper3 hy₁ z₂)

private lemma lower3_upper2_all (p : PMF ℝ) (y₂ z₁ : ℝ) :
    let v := fun t y₁ ↦
      (Ioo y₂ t).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁
    let w := fun (_ : ℝ) z₂ ↦
      (Ioi z₁).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure z₁)) z₂
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 q.2.1 y₂ z₁ q.2.2) ∧
      (∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 q.2.1 y₂ z₁ q.2.2) =
        (if y₂ < z₁ then (p y₂).toReal * (p z₁).toReal *
          ∑' x, (Ioo y₂ z₁).indicator
            (fun t ↦ (p t).toReal / (strictCdf p.toMeasure t * (1 - cdf p.toMeasure t)) *
              (∑' y₁, v t y₁) * (∑' z₂, w t z₂)) x else 0) ∧
      (∑' x, ∑' y₁, ∑' z₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
        ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 q.2.1 y₂ z₁ q.2.2 := by
  refine marginal3_schema p y₂ z₁
    (fun x y₁ z₂ ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) _ _ ?_ ?_
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _))
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
    (fun hy₂ x ↦ summable_Ioo_toReal_pmf_div_strictCdf hy₂ x)
    (fun _ _ ↦ summable_Ioi_div_one_sub_cdf p z₁) ?_
  · intro hmem x y₁ z₂; rw [discreteJointRecordPMF3_def]; split_ifs with hfull
    · rcases hfull with ⟨-, -, hy₂_m, hz₁_m, -, hy₂₁, hy₁x, hxz₁, -⟩
      exact False.elim (hmem ⟨hy₂_m, hz₁_m, (hy₂₁.trans hy₁x).trans hxz₁⟩)
    · rfl
  · intro _ x y₁ z₂; rw [discreteJointRecordPMF3_eq_div]; split_ifs with hlt
    · rcases hlt with ⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩
      rw [indicator_of_mem (s := Ioo y₂ z₁) ⟨hy₂₁.trans hy₁x, hxz₁⟩,
        indicator_of_mem (s := Ioo y₂ x) ⟨hy₂₁, hy₁x⟩, indicator_of_mem (s := Ioi z₁) hz₁₂]
      simp only [div_eq_mul_inv, mul_inv]; ring
    · by_cases hx : x ∈ Ioo y₂ z₁
      · by_cases hy₁ : y₁ ∈ Ioo y₂ x
        · have hz₂ : z₂ ∉ Ioi z₁ := fun hz₂ ↦ hlt ⟨hy₁.1, hy₁.2, hx.2, hz₂⟩
          rw [indicator_of_notMem hz₂, mul_zero]
        · rw [indicator_of_notMem hy₁, mul_zero, zero_mul]
      · rw [indicator_of_notMem hx, mul_zero, zero_mul, zero_mul]
  · intro hy₂ hz₁
    refine ((summable_discreteLower3Upper2_series hy₂ hz₁).mul_right
      (∑' s, (Ioi z₁).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure z₁)) s)).congr
      fun x ↦ ?_
    by_cases hx : x ∈ Ioo y₂ z₁
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring

/-- Summability of `(x, y₁, z₂) ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂` on `ℝ × ℝ × ℝ`. -/
theorem summable_discreteJointRecordPMF3_lower3_upper2 (p : PMF ℝ) (y₂ z₁ : ℝ) :
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 q.2.1 y₂ z₁ q.2.2) :=
  (lower3_upper2_all p y₂ z₁).1

/-- Joint `tsum` marginalization of `discreteJointRecordPMF3` over `(x, y₁, z₂)` yields
`discreteLower3Upper2PMF p y₂ z₁` when `z₁ ∈ p.support → cdf p.toMeasure z₁ < 1`. -/
theorem tsum_discreteJointRecordPMF3_lower3_upper2 {p : PMF ℝ} (y₂ : ℝ) {z₁ : ℝ}
    (hz₁ : z₁ ∈ p.support → cdf p.toMeasure z₁ < 1) :
    ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 q.2.1 y₂ z₁ q.2.2 =
      discreteLower3Upper2PMF p y₂ z₁ := by
  rw [(lower3_upper2_all p y₂ z₁).2.1, discreteLower3Upper2PMF_def]; split_ifs with hyz
  · by_cases hz₁_m : z₁ ∈ p.support
    · simp only [tsum_Ioi_div_one_sub_cdf (hz₁ hz₁_m), mul_one]
    · simp [(toReal_pmf_eq_zero_iff p z₁).mpr hz₁_m]
  · rfl

/-- Iterated `tsum` marginalization `∑' x, ∑' y₁, ∑' z₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂`
equals `discreteLower3Upper2PMF p y₂ z₁`. -/
theorem tsum_iterated_discreteJointRecordPMF3_lower3_upper2 {p : PMF ℝ} (y₂ : ℝ) {z₁ : ℝ}
    (hz₁ : z₁ ∈ p.support → cdf p.toMeasure z₁ < 1) :
    (∑' x, ∑' y₁, ∑' z₂, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
      discreteLower3Upper2PMF p y₂ z₁ :=
  (lower3_upper2_all p y₂ z₁).2.2.trans (tsum_discreteJointRecordPMF3_lower3_upper2 y₂ hz₁)

private lemma lower3_upper3_all (p : PMF ℝ) (y₂ z₂ : ℝ) :
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 q.2.1 y₂ q.2.2 z₂) ∧
      (∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 q.2.1 y₂ q.2.2 z₂) =
        discreteLower3Upper3PMF p y₂ z₂ ∧
      (∑' x, ∑' y₁, ∑' z₁, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
        ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 q.2.1 y₂ q.2.2 z₂ := by
  rw [discreteLower3Upper3PMF_def]
  refine marginal3_schema p y₂ z₂
    (fun x y₁ z₁ ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂)
    (fun t y₁ ↦ (Ioo y₂ t).indicator (fun s ↦ (p s).toReal / strictCdf p.toMeasure s) y₁)
    (fun t z₁ ↦ (Ioo t z₂).indicator (fun s ↦ (p s).toReal / (1 - cdf p.toMeasure s)) z₁)
    ?_ ?_
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (strictCdf_nonneg _ _))
    (fun _ _ ↦ indicator_apply_nonneg fun _ ↦
      div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (cdf_le_one _ _)))
    (fun hy₂ x ↦ summable_Ioo_toReal_pmf_div_strictCdf hy₂ x)
    (fun hz₂ x ↦ summable_Ioo_toReal_pmf_div_one_sub_cdf hz₂ x)
    (fun hy₂ hz₂ ↦ summable_discreteLower3Upper3_series hy₂ hz₂)
  · intro hmem x y₁ z₁; rw [discreteJointRecordPMF3_def]; split_ifs with hfull
    · rcases hfull with ⟨-, -, hy₂_m, -, hz₂_m, hy₂₁, hy₁x, hxz₁, hz₁₂⟩
      exact False.elim (hmem ⟨hy₂_m, hz₂_m, ((hy₂₁.trans hy₁x).trans hxz₁).trans hz₁₂⟩)
    · rfl
  · intro _ x y₁ z₁; rw [discreteJointRecordPMF3_eq_div]; split_ifs with hlt
    · rcases hlt with ⟨hy₂₁, hy₁x, hxz₁, hz₁₂⟩
      rw [indicator_of_mem (s := Ioo y₂ z₂) ⟨hy₂₁.trans hy₁x, hxz₁.trans hz₁₂⟩,
        indicator_of_mem (s := Ioo y₂ x) ⟨hy₂₁, hy₁x⟩,
        indicator_of_mem (s := Ioo x z₂) ⟨hxz₁, hz₁₂⟩]
      simp only [div_eq_mul_inv, mul_inv]; ring
    · by_cases hx : x ∈ Ioo y₂ z₂
      · by_cases hy₁ : y₁ ∈ Ioo y₂ x
        · have hz₁ : z₁ ∉ Ioo x z₂ := fun hz₁ ↦ hlt ⟨hy₁.1, hy₁.2, hz₁.1, hz₁.2⟩
          rw [indicator_of_notMem hz₁, mul_zero]
        · rw [indicator_of_notMem hy₁, mul_zero, zero_mul]
      · rw [indicator_of_notMem hx, mul_zero, zero_mul, zero_mul]

/-- Summability of `(x, y₁, z₁) ↦ discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂` on `ℝ × ℝ × ℝ`. -/
theorem summable_discreteJointRecordPMF3_lower3_upper3 (p : PMF ℝ) (y₂ z₂ : ℝ) :
    Summable (fun q : ℝ × ℝ × ℝ ↦ discreteJointRecordPMF3 p q.1 q.2.1 y₂ q.2.2 z₂) :=
  (lower3_upper3_all p y₂ z₂).1

/-- Unconditional joint `tsum` marginalization of `discreteJointRecordPMF3` over `(x, y₁, z₁)`
yields `discreteLower3Upper3PMF p y₂ z₂` for every `p : PMF ℝ`. -/
theorem tsum_discreteJointRecordPMF3_lower3_upper3 (p : PMF ℝ) (y₂ z₂ : ℝ) :
    ∑' q : ℝ × ℝ × ℝ, discreteJointRecordPMF3 p q.1 q.2.1 y₂ q.2.2 z₂ =
      discreteLower3Upper3PMF p y₂ z₂ :=
  (lower3_upper3_all p y₂ z₂).2.1

/-- Unconditional iterated `tsum` marginalization
`∑' x, ∑' y₁, ∑' z₁, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂` equals
`discreteLower3Upper3PMF p y₂ z₂` for every `p : PMF ℝ`. -/
theorem tsum_iterated_discreteJointRecordPMF3_lower3_upper3 (p : PMF ℝ) (y₂ z₂ : ℝ) :
    (∑' x, ∑' y₁, ∑' z₁, discreteJointRecordPMF3 p x y₁ y₂ z₁ z₂) =
      discreteLower3Upper3PMF p y₂ z₂ :=
  (lower3_upper3_all p y₂ z₂).2.2.trans (tsum_discreteJointRecordPMF3_lower3_upper3 p y₂ z₂)

end MarginalIdentities

end Papers.arxiv_2109_04577
