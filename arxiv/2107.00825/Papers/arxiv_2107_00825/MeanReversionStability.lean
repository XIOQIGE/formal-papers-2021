module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mari Dahl Eggen, Kristina Rognlien Dahl,
   Sven Peter Näsholm, Steffen Mæland, "Stochastic modeling of stratospheric temperature",
   arXiv:2107.00825 (v1), https://arxiv.org/abs/2107.00825, DOI:
   https://doi.org/10.1007/s11004-021-09990-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import PaperLib.Probability.LevyProcess.LinearLevyOU
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2107_00825.CarArConnection
public import Papers.arxiv_2107_00825.Defs

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases

/-!
# Speed of Mean Reversion Stability, Seasonal ANOVA, and 12-Month Piecewise CAR(4) Dynamics

Formalization of Section 4 (``) of *Stochastic modeling of stratospheric
temperature* (`arXiv:2107.00825v1`, Eggen–Dahl–Näsholm–Mæland), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): variation coefficient and uniform counting measure
(§4.1), seasonal ANOVA variance decomposition and `|Δ|` inflation, 12-month piecewise-constant
CAR(4) dynamics with Liouville propagator determinant and Routh–Hurwitz stability (§4.2), and
`seasonal_mean_reversion_nonvacuous_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_00825

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

/-! ### 1. Section 4.1: Variation Coefficient and Finite-Sample Variance Properties -/

section VariationCoefficient

/-- Empirical mean of a constant finite sample (`N ≠ 0`). -/
theorem empiricalMean_const {N : ℕ} (hN : N ≠ 0) (c : ℝ) :
    empiricalMean (fun _ : Fin N ↦ c) = c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [empiricalMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']
/-- Adding a constant shifts `empiricalMean` by that constant (`N ≠ 0`). -/
theorem empiricalMean_add_const {N : ℕ} (hN : N ≠ 0) (v : Fin N → ℝ) (c : ℝ) :
    empiricalMean (fun i ↦ v i + c) = empiricalMean v + c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [empiricalMean_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add, empiricalMean_apply]; congr 1; field_simp [hN']
/-- Scalar multiplication scales `empiricalMean` linearly. -/
theorem empiricalMean_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    empiricalMean (c • v) = c * empiricalMean v := by
  simp only [empiricalMean_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
/-- Empirical variance is nonnegative. -/
theorem empiricalVar_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ empiricalVar v := by
  rw [empiricalVar_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- For `N ≠ 0`, `empiricalVar v = 0` iff every entry equals `empiricalMean v`. -/
theorem empiricalVar_eq_zero_iff_eq_mean {N : ℕ} (hN : N ≠ 0) (v : Fin N → ℝ) :
    empiricalVar v = 0 ↔ ∀ i : Fin N, v i = empiricalMean v := by
  have hinv : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN)
  rw [empiricalVar_apply, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by simp [h i]⟩
/-- For `N ≠ 0`, `empiricalVar v = 0` iff the sample is constant across all indices. -/
theorem empiricalVar_eq_zero_iff {N : ℕ} (hN : N ≠ 0) (v : Fin N → ℝ) :
    empiricalVar v = 0 ↔ ∀ i j : Fin N, v i = v j := by
  rw [empiricalVar_eq_zero_iff_eq_mean hN]; refine ⟨fun h i j ↦ by rw [h i, h j], fun h i ↦ ?_⟩
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [empiricalMean_apply, Finset.sum_congr rfl fun j _ ↦ h j i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN']
/-- Empirical variance of a constant sample is zero. -/
theorem empiricalVar_const {N : ℕ} (c : ℝ) : empiricalVar (fun _ : Fin N ↦ c) = 0 := by
  by_cases hN : N = 0
  · subst hN; simp [empiricalVar_apply]
  · exact (empiricalVar_eq_zero_iff hN _).mpr fun _ _ ↦ rfl
/-- Empirical variance is invariant under shifting all entries by a constant. -/
theorem empiricalVar_add_const {N : ℕ} (v : Fin N → ℝ) (c : ℝ) :
    empiricalVar (fun i ↦ v i + c) = empiricalVar v := by
  by_cases hN : N = 0
  · subst hN; simp [empiricalVar_apply]
  · simp only [empiricalVar_apply, empiricalMean_add_const hN]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Scaling a finite sample (`c • v`) multiplies its empirical variance by `c ^ 2`. -/
theorem empiricalVar_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    empiricalVar (c • v) = c ^ 2 * empiricalVar v := by
  rw [empiricalVar_apply, empiricalVar_apply]
  have hsum : ∑ i : Fin N, ((c • v) i - empiricalMean (c • v)) ^ 2 =
      c ^ 2 * ∑ i : Fin N, (v i - empiricalMean v) ^ 2 := by
    rw [Finset.mul_sum, empiricalMean_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; ring
/-- Positive scaling (`0 < c`) leaves `empiricalVariationCoeff` invariant. -/
theorem empiricalVariationCoeff_smul_pos {N : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin N → ℝ) :
    empiricalVariationCoeff (c • v) = empiricalVariationCoeff v := by
  rw [empiricalVariationCoeff_apply, empiricalVariationCoeff_apply, empiricalVar_smul,
    empiricalMean_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  by_cases hm : empiricalMean v = 0
  · rw [hm, mul_zero, div_zero, div_zero]
  · field_simp [hc.ne', hm]

/-- Normalized counting measure `(N : ℝ≥0∞)⁻¹ • Measure.count` on `Fin N` (`N ≠ 0`). -/
theorem isProbabilityMeasure_uniformCount {N : ℕ} (hN : N ≠ 0) :
    IsProbabilityMeasure ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))) := by
  refine ⟨?_⟩; rw [smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
    Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)
/-- Expectation under uniform counting probability measure on `Fin N` equals `empiricalMean`. -/
theorem integral_uniformCount {N : ℕ} (_hN : N ≠ 0) (v : Fin N → ℝ) :
    ∫ i : Fin N, v i ∂((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))) = empiricalMean v := by
  rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, empiricalMean_apply, one_div]
/-- Variance under uniform counting probability measure on `Fin N` equals `empiricalVar`. -/
theorem variance_uniformCount {N : ℕ} (hN : N ≠ 0) (v : Fin N → ℝ) :
    ProbabilityTheory.variance v ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))) =
      empiricalVar v := by
  rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete.aemeasurable),
    integral_uniformCount hN, integral_uniformCount hN, empiricalVar_apply, empiricalMean_apply]
/-- `variationCoeff` under uniform counting measure equals `empiricalVariationCoeff`. -/
theorem variationCoeff_uniformCount_eq {N : ℕ} (hN : N ≠ 0) (v : Fin N → ℝ) :
    variationCoeff ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))) v =
      empiricalVariationCoeff v := by
  rw [variationCoeff_apply, variance_uniformCount hN, integral_uniformCount hN,
    empiricalVariationCoeff_apply]

end VariationCoefficient

/-! ### 2. Section 4.2: ANOVA Decomposition for Monthly Seasonal Inflation -/

section SeasonalAnovaDecomposition

variable (βMonthly : Fin 12 → Fin 40 → Fin 4 → ℝ) (k : Fin 4)

/-- Flattened `480`-element vector of all `12 × 40` monthly AR(4) estimates at lag `k`. -/
def pooledMonthlyAr4 : Fin 480 → ℝ :=
  fun m ↦ let p := (finProdFinEquiv (m := 12) (n := 40)).symm m; βMonthly p.1 p.2 k
theorem pooledMonthlyAr4_def : pooledMonthlyAr4 βMonthly k =
    fun m ↦ let p := (finProdFinEquiv (m := 12) (n := 40)).symm m; βMonthly p.1 p.2 k := by rfl
@[simp, grind =] theorem pooledMonthlyAr4_apply (m : Fin 480) : pooledMonthlyAr4 βMonthly k m =
    βMonthly ((finProdFinEquiv (m := 12) (n := 40)).symm m).1
      ((finProdFinEquiv (m := 12) (n := 40)).symm m).2 k := by rfl
private lemma sum_pooledMonthlyAr4 (f : ℝ → ℝ) :
    ∑ m : Fin 480, f (pooledMonthlyAr4 βMonthly k m) =
      ∑ M : Fin 12, ∑ y : Fin 40, f (βMonthly M y k) := by
  simp_rw [pooledMonthlyAr4_apply]
  rw [Equiv.sum_comp (finProdFinEquiv (m := 12) (n := 40)).symm
    (fun p : Fin 12 × Fin 40 ↦ f (βMonthly p.1 p.2 k)), Fintype.sum_prod_type]
/-- Pooled empirical mean across all `12 × 40 = 480` monthly AR(4) estimates at lag `k`. -/
def pooledMonthlyMean : ℝ := empiricalMean (pooledMonthlyAr4 βMonthly k)
theorem pooledMonthlyMean_def :
    pooledMonthlyMean βMonthly k = empiricalMean (pooledMonthlyAr4 βMonthly k) := by rfl
@[simp, grind =] theorem pooledMonthlyMean_apply : pooledMonthlyMean βMonthly k =
    (1 / (480 : ℝ)) * ∑ M : Fin 12, ∑ y : Fin 40, βMonthly M y k := by
  rw [pooledMonthlyMean_def, empiricalMean_apply]
  have hsum := sum_pooledMonthlyAr4 βMonthly k id; simp only [id_eq] at hsum; rw [hsum]; norm_num
/-- Pooled empirical variance across all `12 × 40 = 480` monthly AR(4) estimates at lag `k`. -/
def pooledMonthlyVar : ℝ := empiricalVar (pooledMonthlyAr4 βMonthly k)
theorem pooledMonthlyVar_def :
    pooledMonthlyVar βMonthly k = empiricalVar (pooledMonthlyAr4 βMonthly k) := by rfl
@[simp, grind =] theorem pooledMonthlyVar_apply : pooledMonthlyVar βMonthly k = (1 / (480 : ℝ)) *
    ∑ M : Fin 12, ∑ y : Fin 40, (βMonthly M y k - pooledMonthlyMean βMonthly k) ^ 2 := by
  rw [pooledMonthlyVar_def, empiricalVar_apply, ← pooledMonthlyMean_def,
    sum_pooledMonthlyAr4 βMonthly k (fun x ↦ (x - pooledMonthlyMean βMonthly k) ^ 2)]; norm_num
/-- Mean within-month variance across the 12 calendar months at lag `k`. -/
def withinMonthVar : ℝ :=
  (1 / (12 : ℝ)) * ∑ M : Fin 12, empiricalVar (fun y : Fin 40 ↦ βMonthly M y k)
theorem withinMonthVar_def : withinMonthVar βMonthly k =
    (1 / (12 : ℝ)) * ∑ M : Fin 12, empiricalVar (fun y : Fin 40 ↦ βMonthly M y k) := by rfl
@[simp, grind =] theorem withinMonthVar_apply : withinMonthVar βMonthly k = (1 / (480 : ℝ)) *
    ∑ M : Fin 12, ∑ y : Fin 40, (βMonthly M y k - monthlyMeanAr4 βMonthly M k) ^ 2 := by
  rw [withinMonthVar_def]
  simp only [empiricalVar_apply, monthlyMeanAr4_def, ← Finset.mul_sum]; norm_num; ring
/-- Between-month variance of the 12 monthly mean AR(4) parameters. -/
def betweenMonthVar : ℝ := empiricalVar (fun M : Fin 12 ↦ monthlyMeanAr4 βMonthly M k)
theorem betweenMonthVar_def : betweenMonthVar βMonthly k =
    empiricalVar (fun M : Fin 12 ↦ monthlyMeanAr4 βMonthly M k) := by rfl
@[simp, grind =] theorem betweenMonthVar_apply : betweenMonthVar βMonthly k = (1 / (12 : ℝ)) *
    ∑ M : Fin 12, (monthlyMeanAr4 βMonthly M k -
      empiricalMean (fun M' ↦ monthlyMeanAr4 βMonthly M' k)) ^ 2 := by
  rw [betweenMonthVar_def, empiricalVar_apply]; norm_num
/-- Nonnegativity of `withinMonthVar`, `betweenMonthVar`, and `pooledMonthlyVar`. -/
theorem withinMonthVar_nonneg : 0 ≤ withinMonthVar βMonthly k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ empiricalVar_nonneg _)
theorem betweenMonthVar_nonneg : 0 ≤ betweenMonthVar βMonthly k := empiricalVar_nonneg _
theorem pooledMonthlyVar_nonneg : 0 ≤ pooledMonthlyVar βMonthly k := empiricalVar_nonneg _
/-- The 480-sample pooled mean equals the 12-month average of `monthlyMeanAr4`. -/
theorem pooledMonthlyMean_eq_mean_monthlyMeanAr4 : pooledMonthlyMean βMonthly k =
    empiricalMean (fun M : Fin 12 ↦ monthlyMeanAr4 βMonthly M k) := by
  rw [pooledMonthlyMean_apply, empiricalMean_apply]
  simp only [monthlyMeanAr4_apply, ← Finset.mul_sum]; norm_num; ring

/-- **ANOVA / Law of Total Variance decomposition** (`pooledMonthlyVar = within + between`). -/
theorem pooledMonthlyVar_eq_within_add_between :
    pooledMonthlyVar βMonthly k = withinMonthVar βMonthly k + betweenMonthVar βMonthly k := by
  rw [pooledMonthlyVar_apply, withinMonthVar_apply, betweenMonthVar_apply,
    ← pooledMonthlyMean_eq_mean_monthlyMeanAr4]
  set μ := pooledMonthlyMean βMonthly k
  have hwithin : ∀ M : Fin 12, ∑ y : Fin 40, (βMonthly M y k - μ) ^ 2 =
      (∑ y : Fin 40, (βMonthly M y k - monthlyMeanAr4 βMonthly M k) ^ 2) +
        40 * (monthlyMeanAr4 βMonthly M k - μ) ^ 2 := fun M ↦ by
    have hzero : ∑ y : Fin 40, (βMonthly M y k - monthlyMeanAr4 βMonthly M k) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, monthlyMeanAr4_apply]; ring
    have hexp : ∀ y : Fin 40, (βMonthly M y k - μ) ^ 2 =
        (βMonthly M y k - monthlyMeanAr4 βMonthly M k) ^ 2 +
          2 * (monthlyMeanAr4 βMonthly M k - μ) * (βMonthly M y k - monthlyMeanAr4 βMonthly M k) +
          (monthlyMeanAr4 βMonthly M k - μ) ^ 2 := fun y ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  simp_rw [hwithin, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Within-month variance is bounded above by pooled monthly variance. -/
theorem withinMonthVar_le_pooledMonthlyVar :
    withinMonthVar βMonthly k ≤ pooledMonthlyVar βMonthly k := by
  rw [pooledMonthlyVar_eq_within_add_between]
  exact le_add_of_nonneg_right (betweenMonthVar_nonneg _ _)
/-- Within-month variance is strictly less than pooled variance iff monthly means vary. -/
theorem withinMonthVar_lt_pooledMonthlyVar_iff :
    withinMonthVar βMonthly k < pooledMonthlyVar βMonthly k ↔
      ¬ ∀ M₁ M₂ : Fin 12, monthlyMeanAr4 βMonthly M₁ k = monthlyMeanAr4 βMonthly M₂ k := by
  rw [pooledMonthlyVar_eq_within_add_between, lt_add_iff_pos_right, betweenMonthVar_def,
    lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ (empiricalVar_eq_zero_iff (by decide : (12 : ℕ) ≠ 0) _).not.mp hne.symm,
    fun hvar ↦ ⟨empiricalVar_nonneg _,
      Ne.symm ((empiricalVar_eq_zero_iff (by decide : (12 : ℕ) ≠ 0) _).not.mpr hvar)⟩⟩
/-- **Seasonal inflation of the variation coefficient**: when `pooledMonthlyMean ≠ 0` and monthly
means vary with `M`, pooled `|Δ|` strictly exceeds `√withinMonthVar / |pooledMonthlyMean|`. -/
theorem abs_empiricalVariationCoeff_seasonal_inflation (hmean : pooledMonthlyMean βMonthly k ≠ 0)
    (hvar : ¬ ∀ M₁ M₂ : Fin 12, monthlyMeanAr4 βMonthly M₁ k = monthlyMeanAr4 βMonthly M₂ k) :
    Real.sqrt (withinMonthVar βMonthly k) / |pooledMonthlyMean βMonthly k| <
      |empiricalVariationCoeff (pooledMonthlyAr4 βMonthly k)| := by
  have hsqrt := Real.sqrt_lt_sqrt (withinMonthVar_nonneg βMonthly k)
    ((withinMonthVar_lt_pooledMonthlyVar_iff βMonthly k).mpr hvar)
  rw [empiricalVariationCoeff_apply, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    ← pooledMonthlyMean_def, ← pooledMonthlyVar_def]
  exact div_lt_div_of_pos_right hsqrt (abs_pos.mpr hmean)

end SeasonalAnovaDecomposition

/-! ### 3. Section 4.2: 12-Month Piecewise-Constant CAR(4) Model and Propagator -/

section MonthlyPiecewiseConstantCar4

/-- The 12 non-leap calendar month lengths sum to `365` days. -/
theorem sum_monthLengths : ∑ M : Fin 12, monthLengths M = 365 := by rw [monthLengths_def]; decide
/-- Multi-year periodicity of `monthOfTime` under shifts by `q * 365` days. -/
theorem monthOfTime_add_mul_365 (t : ℝ) (q : ℤ) :
    monthOfTime (t + (q : ℝ) * 365) = monthOfTime t := by
  simpa [add_comm] using (monthOfTime_periodic.int_mul q) t
/-- Evaluating `monthOfTime` at `monthStartDay M` returns `M`. -/
theorem monthOfTime_monthStartDay (M : Fin 12) : monthOfTime (monthStartDay M : ℝ) = M :=
  monthOfTime_eq_of_mem_Ico le_rfl (by exact_mod_cast monthStartDay_lt_monthEndDay M)
/-- On `[monthStartDay M, monthEndDay M)`, `monthlyStepCar4` equals `ar4ToCar4 (βMonth M)`. -/
theorem monthlyStepCar4_eq_on_month (βMonth : Fin 12 → Fin 4 → ℝ) {M : Fin 12} {t : ℝ}
    (ht : t ∈ Ico (monthStartDay M : ℝ) (monthEndDay M : ℝ)) :
    monthlyStepCar4 βMonth t = ar4ToCar4 (βMonth M) := by
  rw [monthlyStepCar4_apply, monthOfTime_eq_of_mem_Ico ht.1 ht.2]
/-- On `[monthStartDay M, monthEndDay M)`, `monthlyStepCar4Matrix` equals
`carMatrix (ar4ToCar4 (βMonth M))`. -/
theorem monthlyStepCar4Matrix_eq_on_month (βMonth : Fin 12 → Fin 4 → ℝ) {M : Fin 12} {t : ℝ}
    (ht : t ∈ Ico (monthStartDay M : ℝ) (monthEndDay M : ℝ)) :
    monthlyStepCar4Matrix βMonth t = carMatrix (ar4ToCar4 (βMonth M)) := by
  rw [monthlyStepCar4Matrix_apply, monthlyStepCar4_eq_on_month βMonth ht]
/-- On `(monthStartDay M, monthEndDay M)`, `monthlyStepCar4Matrix` is constant, hence continuous. -/
theorem monthlyStepCar4Matrix_continuousOn_Ioo (βMonth : Fin 12 → Fin 4 → ℝ)
    (M : Fin 12) : ContinuousOn (monthlyStepCar4Matrix βMonth)
      (Ioo (monthStartDay M : ℝ) (monthEndDay M : ℝ)) :=
  continuousOn_const.congr fun _ ht ↦ monthlyStepCar4Matrix_eq_on_month βMonth ⟨ht.1.le, ht.2⟩

private lemma arPredictor_fin_four_local (β : Fin 4 → ℝ) (X : ℤ → ℝ) (t : ℤ) :
    arPredictor β X t =
      β 0 * X (t - 1) + β 1 * X (t - 2) + β 2 * X (t - 3) + β 3 * X (t - 4) := by
  rw [arPredictor_apply, Fin.sum_univ_four]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_one, Nat.cast_one, Fin.val_two,
    Nat.cast_ofNat]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl; rw [hv3]; norm_num
private lemma eulerState4_step_at_iff_ar4 (β : Fin 4 → ℝ) (X e : ℤ → ℝ) (t : ℤ) :
    eulerState4 X (t + 1) =
        (1 + carMatrix (ar4ToCar4 β)) *ᵥ eulerState4 X t + e (t + 4) • carUnitFour ↔
      X (t + 4) = arPredictor β X (t + 4) + e (t + 4) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, carMatrix_fin_four_mulVec, arPredictor_fin_four_local]
  have ⟨h1, h2, h3, h4, h11, h12, h13⟩ : t + 4 - 1 = t + 3 ∧ t + 4 - 2 = t + 2 ∧
      t + 4 - 3 = t + 1 ∧ t + 4 - 4 = t ∧ t + 1 + 1 = t + 2 ∧ t + 1 + 2 = t + 3 ∧
      t + 1 + 3 = t + 4 := ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  rw [h1, h2, h3, h4]; constructor
  · intro h
    have h3eq : eulerState4 X (t + 1) 3 = eulerState4 X t 3 +
        (-ar4ToCar4 β 3 * eulerState4 X t 0 - ar4ToCar4 β 2 * eulerState4 X t 1 -
          ar4ToCar4 β 1 * eulerState4 X t 2 - ar4ToCar4 β 0 * eulerState4 X t 3) +
        e (t + 4) * carUnitFour 3 := congrFun h 3
    simp only [eulerState4_zero, eulerState4_one, eulerState4_two, eulerState4_three,
      carUnitFour_apply, ↓reduceIte, mul_one, ar4ToCar4_zero, ar4ToCar4_one, ar4ToCar4_two,
      ar4ToCar4_three, h11, h12, h13] at h3eq; ring_nf at h3eq ⊢; linarith
  · intro h; ext i; fin_cases i
    · change eulerState4 X (t + 1) 0 =
      eulerState4 X t 0 + eulerState4 X t 1 + e (t + 4) * carUnitFour 0
      simp only [eulerState4_zero, eulerState4_one, carUnitFour_apply]; norm_num
    · change eulerState4 X (t + 1) 1 =
      eulerState4 X t 1 + eulerState4 X t 2 + e (t + 4) * carUnitFour 1
      simp only [eulerState4_one, eulerState4_two, carUnitFour_apply, h11]; norm_num; ring
    · change eulerState4 X (t + 1) 2 =
      eulerState4 X t 2 + eulerState4 X t 3 + e (t + 4) * carUnitFour 2
      simp only [eulerState4_two, eulerState4_three, carUnitFour_apply, h11, h12]; norm_num; ring
    · change eulerState4 X (t + 1) 3 = eulerState4 X t 3 +
          (-ar4ToCar4 β 3 * eulerState4 X t 0 - ar4ToCar4 β 2 * eulerState4 X t 1 -
            ar4ToCar4 β 1 * eulerState4 X t 2 - ar4ToCar4 β 0 * eulerState4 X t 3) +
          e (t + 4) * carUnitFour 3
      simp only [eulerState4_zero, eulerState4_one, eulerState4_two, eulerState4_three,
        carUnitFour_apply, ↓reduceIte, mul_one, ar4ToCar4_zero, ar4ToCar4_one, ar4ToCar4_two,
        ar4ToCar4_three, h11, h12, h13]; ring_nf at h ⊢; linarith

/-- **Intra-month Euler discretization correspondence**. -/
theorem intra_month_eulerState4_step_iff (βMonth : Fin 12 → Fin 4 → ℝ) {M : Fin 12} {t : ℤ}
    (ht : monthOfTime (t : ℝ) = M) (X e : ℤ → ℝ) :
    eulerState4 X (t + 1) =
        (1 + monthlyStepCar4Matrix βMonth (t : ℝ)) *ᵥ eulerState4 X t + e (t + 4) • carUnitFour ↔
      X (t + 4) = arPredictor (βMonth M) X (t + 4) + e (t + 4) := by
  rw [monthlyStepCar4Matrix_apply, monthlyStepCar4_apply, ht]
  exact eulerState4_step_at_iff_ar4 (βMonth M) X e t

/-- Same-month interval criterion for `[t, t + 1]`. -/
theorem intra_month_step_of_mem_Ico (βMonth : Fin 12 → Fin 4 → ℝ) {M : Fin 12} {t q : ℤ}
    (hlo : (monthStartDay M : ℝ) ≤ (t : ℝ) - 365 * (q : ℝ))
    (hhi : (t : ℝ) - 365 * (q : ℝ) + 1 < (monthEndDay M : ℝ)) (X e : ℤ → ℝ) :
    monthOfTime (t : ℝ) = M ∧ monthOfTime ((t + 1 : ℤ) : ℝ) = M ∧
      (∀ s ∈ Set.Icc (t : ℝ) ((t + 1 : ℤ) : ℝ),
        monthlyStepCar4Matrix βMonth s = carMatrix (ar4ToCar4 (βMonth M))) ∧
      (eulerState4 X (t + 1) =
          (1 + monthlyStepCar4Matrix βMonth (t : ℝ)) *ᵥ eulerState4 X t + e (t + 4) • carUnitFour ↔
        X (t + 4) = arPredictor (βMonth M) X (t + 4) + e (t + 4)) := by
  have hm0 : monthOfTime (t : ℝ) = M := by
    rw [show (t : ℝ) = ((t : ℝ) - 365 * (q : ℝ)) + (q : ℝ) * 365 by ring, monthOfTime_add_mul_365]
    exact monthOfTime_eq_of_mem_Ico hlo (by linarith)
  have hm1 : monthOfTime ((t + 1 : ℤ) : ℝ) = M := by
    rw [show ((t + 1 : ℤ) : ℝ) = ((t : ℝ) - 365 * (q : ℝ) + 1) + (q : ℝ) * 365 by push_cast; ring,
      monthOfTime_add_mul_365]; exact monthOfTime_eq_of_mem_Ico (by linarith) hhi
  refine ⟨hm0, hm1, fun s hs ↦ ?_, intra_month_eulerState4_step_iff βMonth hm0 X e⟩
  have hs2 : s ≤ (t : ℝ) + 1 := by simpa using hs.2
  rw [monthlyStepCar4Matrix_apply, monthlyStepCar4_apply,
    show s = (s - (q : ℝ) * 365) + (q : ℝ) * 365 by ring, monthOfTime_add_mul_365]
  exact congrArg (fun m ↦ carMatrix (ar4ToCar4 (βMonth m)))
    (monthOfTime_eq_of_mem_Ico (by linarith [hs.1]) (by linarith))

/-- The 13 calendar month boundary knots `[0, 31, 59, ..., 334, 365]`. -/
def calendarKnots : Fin 13 → ℝ :=
  fun i ↦ if h : i.val < 12 then (monthStartDay ⟨i.val, h⟩ : ℝ) else 365
theorem calendarKnots_def : calendarKnots =
    fun i : Fin 13 ↦ if h : i.val < 12 then (monthStartDay ⟨i.val, h⟩ : ℝ) else 365 := by rfl
@[simp] theorem calendarKnots_zero : calendarKnots 0 = 0 := by
  simp [calendarKnots, monthStartDay_zero]
@[simp] theorem calendarKnots_last : calendarKnots (Fin.last 12) = 365 := by simp [calendarKnots]
@[simp] theorem calendarKnots_castSucc (M : Fin 12) :
    calendarKnots M.castSucc = (monthStartDay M : ℝ) := by simp [calendarKnots, M.isLt]
@[simp] theorem calendarKnots_succ (M : Fin 12) : calendarKnots M.succ = (monthEndDay M : ℝ) := by
  by_cases h : M.val + 1 < 12
  · simp only [calendarKnots, Fin.val_succ, h, ↓reduceDIte]
    exact_mod_cast monthStartDay_succ ⟨M.val, by omega⟩
  · have hM11 : M = 11 := Fin.ext (by omega); subst hM11; simp [calendarKnots, monthEndDay_last]
/-- Each calendar knot step length equals the corresponding month length. -/
theorem calendarKnots_succ_sub (M : Fin 12) :
    calendarKnots M.succ - calendarKnots M.castSucc = (monthLengths M : ℝ) := by
  rw [calendarKnots_succ, calendarKnots_castSucc, monthEndDay_def]; push_cast; ring

/-- The 12 monthly constant CAR(4) companion matrices `carMatrix (ar4ToCar4 (βMonth M))`. -/
def monthlyStepMatrices (βMonth : Fin 12 → Fin 4 → ℝ) : Fin 12 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun M ↦ carMatrix (ar4ToCar4 (βMonth M))
theorem monthlyStepMatrices_def (βMonth : Fin 12 → Fin 4 → ℝ) :
    monthlyStepMatrices βMonth = fun M ↦ carMatrix (ar4ToCar4 (βMonth M)) := by rfl
@[simp, grind =] theorem monthlyStepMatrices_apply (βMonth : Fin 12 → Fin 4 → ℝ) (M : Fin 12) :
    monthlyStepMatrices βMonth M = carMatrix (ar4ToCar4 (βMonth M)) := by rfl
/-- On `[calendarKnots M.castSucc, calendarKnots M.succ)`, `monthlyStepCar4Matrix` equals
`monthlyStepMatrices βMonth M`. -/
theorem monthlyStepCar4Matrix_eq_monthlyStepMatrices_on_knot (βMonth : Fin 12 → Fin 4 → ℝ)
    {M : Fin 12} {t : ℝ} (ht : t ∈ Ico (calendarKnots M.castSucc) (calendarKnots M.succ)) :
    monthlyStepCar4Matrix βMonth t = monthlyStepMatrices βMonth M := by
  rw [calendarKnots_castSucc, calendarKnots_succ] at ht
  exact monthlyStepCar4Matrix_eq_on_month βMonth ht
/-- **12-Month Piecewise-Constant Annual Solution** (correcting Eq. (12) for Section 4 drift). -/
theorem annual_piecewiseConst_solution (βMonth : Fin 12 → Fin 4 → ℝ)
    {Z : ℝ → Fin 4 → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    {X : ℝ → Fin 4 → ℝ} (hXint : ∀ a b, IntervalIntegrable X volume a b)
    (hstep : ∀ M : Fin 12,
      IsLinearLevyOUSolOn (fun _ ↦ monthlyStepMatrices βMonth M) Z (X (calendarKnots M.castSucc))
        (calendarKnots M.castSucc) (uIcc (calendarKnots M.castSucc) (calendarKnots M.succ)) X) :
    X 365 = piecewiseConstLevyOUSol calendarKnots (monthlyStepMatrices βMonth) Z (X 0) := by
  simpa only [calendarKnots_last, calendarKnots_zero] using
    eq_piecewiseConstLevyOUSol_of_isLinearLevyOUSolOn calendarKnots
      (monthlyStepMatrices βMonth) hZ hXint hstep
/-- **Liouville determinant of the 12-month propagator**. -/
theorem det_annual_piecewiseConstPropagator (βMonth : Fin 12 → Fin 4 → ℝ) :
    (piecewiseConstPropagator calendarKnots (monthlyStepMatrices βMonth)).det =
      Real.exp (-∑ M : Fin 12, (monthLengths M : ℝ) * ar4ToCar4 (βMonth M) 0) := by
  rw [det_piecewiseConstPropagator]; congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [calendarKnots_succ_sub, monthlyStepMatrices_apply, trace_carMatrix_fin_four]; ring
/-- When `0 < ar4ToCar4 (βMonth M) 0` for all `M`, the annual propagator has `0 < det < 1`. -/
theorem det_annual_piecewiseConstPropagator_lt_one (βMonth : Fin 12 → Fin 4 → ℝ)
    (hpos : ∀ M : Fin 12, 0 < ar4ToCar4 (βMonth M) 0) :
    0 < (piecewiseConstPropagator calendarKnots (monthlyStepMatrices βMonth)).det ∧
      (piecewiseConstPropagator calendarKnots (monthlyStepMatrices βMonth)).det < 1 := by
  rw [det_annual_piecewiseConstPropagator]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ?_)⟩
  refine Finset.sum_pos (fun M _ ↦ mul_pos ?_ (hpos M)) Finset.univ_nonempty
  rw [monthLengths_def]; fin_cases M <;> norm_num
/-- **Month-by-month Hurwitz stability** across all days `t : ℝ`. -/
theorem monthlyStepCar4Matrix_isHurwitzStable_of_months (βMonth : Fin 12 → Fin 4 → ℝ)
    (hM : ∀ M : Fin 12, (carMatrix (ar4ToCar4 (βMonth M))).IsHurwitzStable) (t : ℝ) :
    (monthlyStepCar4Matrix βMonth t).IsHurwitzStable := by
  rw [monthlyStepCar4Matrix_apply, monthlyStepCar4_apply]; exact hM (monthOfTime t)
/-- **Quartic Routh–Hurwitz characterization** of global daily Hurwitz stability. -/
theorem isHurwitzStable_monthlyStepCar4Matrix_iff_routhHurwitz (βMonth : Fin 12 → Fin 4 → ℝ) :
    (∀ t : ℝ, (monthlyStepCar4Matrix βMonth t).IsHurwitzStable) ↔
      ∀ M : Fin 12, let α := ar4ToCar4 (βMonth M)
        0 < α 0 ∧ 0 < α 1 ∧ 0 < α 2 ∧ 0 < α 3 ∧
          α 2 < α 0 * α 1 ∧ α 2 ^ 2 + α 0 ^ 2 * α 3 < α 0 * α 1 * α 2 := by
  have hcar : ∀ α : Fin 4 → ℝ, (carMatrix α).IsHurwitzStable ↔ 0 < α 0 ∧ 0 < α 1 ∧ 0 < α 2 ∧
      0 < α 3 ∧ α 2 < α 0 * α 1 ∧ α 2 ^ 2 + α 0 ^ 2 * α 3 < α 0 * α 1 * α 2 :=
    fun α ↦ Matrix.isHurwitzStable_fin_four_iff_of_charpoly (charpoly_carMatrix_fin_four α)
  refine ⟨fun hall M ↦ ?_, fun hrh t ↦ monthlyStepCar4Matrix_isHurwitzStable_of_months βMonth
    (fun M ↦ (hcar _).mpr (hrh M)) t⟩
  have h := hall (monthStartDay M : ℝ)
  rw [monthlyStepCar4Matrix_apply, monthlyStepCar4_apply, monthOfTime_monthStartDay] at h
  exact (hcar _).mp h

end MonthlyPiecewiseConstantCar4

/-! ### 4. Unconditional Non-Degenerate Seasonally Modulated Witness -/

section SeasonalWitness

/-- Concrete `12 × 40 × 4` seasonally modulated monthly AR(4) array centered on `table3Ar4`. -/
def seasonalExampleMonthlyAr4 (M : Fin 12) (y : Fin 40) (k : Fin 4) : ℝ :=
  let δ : ℝ := if M.val < 3 ∨ 9 ≤ M.val then 1 / 20 else -(1 / 2)
  let η : ℝ := if y.val < 20 then 1 / 100 else -(1 / 100)
  match k with
  | 0 => table3Ar4 0 + δ + η | 1 => table3Ar4 1 - δ - η
  | 2 => table3Ar4 2 + η | 3 => table3Ar4 3 - η
theorem seasonalExampleMonthlyAr4_def (M : Fin 12) (y : Fin 40) (k : Fin 4) :
    seasonalExampleMonthlyAr4 M y k =
      let δ : ℝ := if M.val < 3 ∨ 9 ≤ M.val then 1 / 20 else -(1 / 2)
      let η : ℝ := if y.val < 20 then 1 / 100 else -(1 / 100)
      match k with
      | 0 => table3Ar4 0 + δ + η | 1 => table3Ar4 1 - δ - η
      | 2 => table3Ar4 2 + η | 3 => table3Ar4 3 - η := by rfl
private lemma sum_year_fluctuation :
    ∑ y : Fin 40, (if y.val < 20 then (1 / 100 : ℝ) else -(1 / 100 : ℝ)) = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin 40 ↦ y.val < 20)]
  have hc1 : (Finset.univ.filter (fun y : Fin 40 ↦ y.val < 20)).card = 20 := by decide
  have hc2 : (Finset.univ.filter (fun y : Fin 40 ↦ ¬ y.val < 20)).card = 20 := by decide
  rw [Finset.sum_congr rfl fun y hy ↦ ite_eq_left_iff.mpr fun hn ↦
        absurd (Finset.mem_filter.mp hy).2 hn,
    Finset.sum_congr rfl fun y hy ↦ ite_eq_right_iff.mpr fun hp ↦
      absurd hp (Finset.mem_filter.mp hy).2,
    Finset.sum_const, hc1, Finset.sum_const, hc2, nsmul_eq_mul, nsmul_eq_mul]; norm_num

private lemma monthlyMeanAr4_seasonalExample (M : Fin 12) :
    monthlyMeanAr4 seasonalExampleMonthlyAr4 M =
      let δ : ℝ := if M.val < 3 ∨ 9 ≤ M.val then 1 / 20 else -(1 / 2)
      ![table3Ar4 0 + δ, table3Ar4 1 - δ, table3Ar4 2, table3Ar4 3] := by
  have h40 : ∀ c s : ℝ, (1 / 40 : ℝ) * ∑ y : Fin 40,
      (c + s * (if y.val < 20 then (1 / 100 : ℝ) else -(1 / 100 : ℝ))) = c := fun c s ↦ by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_year_fluctuation, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have ha : ∀ c : ℝ, (1 / 40 : ℝ) * ∑ y : Fin 40,
      (c + (if y.val < 20 then (1 / 100 : ℝ) else -(1 / 100 : ℝ))) = c := fun c ↦ by
    simpa only [one_mul] using h40 c 1
  have hs : ∀ c : ℝ, (1 / 40 : ℝ) * ∑ y : Fin 40,
      (c - (if y.val < 20 then (1 / 100 : ℝ) else -(1 / 100 : ℝ))) = c := fun c ↦ by
    simpa only [neg_one_mul, sub_eq_add_neg] using h40 c (-1)
  ext k; rw [monthlyMeanAr4_apply]; fin_cases k <;> simp only [seasonalExampleMonthlyAr4_def]
  · exact ha _
  · exact hs _
  · exact ha _
  · exact hs _
private lemma ar4ToCar4_seasonalExample (M : Fin 12) :
    ar4ToCar4 (monthlyMeanAr4 seasonalExampleMonthlyAr4 M) =
      if M.val < 3 ∨ 9 ≤ M.val then ![(240 / 100 : ℝ), 200 / 100, 52 / 100, 3 / 100]
      else ![(295 / 100 : ℝ), 310 / 100, 107 / 100, 3 / 100] := by
  rw [monthlyMeanAr4_seasonalExample]
  split_ifs <;> (ext i; fin_cases i <;> simp [table3Ar4_apply] <;> norm_num)
private noncomputable def seasonalExampleMonthState (βMonth : Fin 12 → Fin 4 → ℝ)
    (x₀ : Fin 4 → ℝ) : ℕ → Fin 4 → ℝ
  | 0 => x₀
  | m + 1 => if hm : m < 12 then let M : Fin 12 := ⟨m, hm⟩
      linearLevyOUSol (fun _ ↦ monthlyStepMatrices βMonth M) 0
        (seasonalExampleMonthState βMonth x₀ m) (calendarKnots M.castSucc) (calendarKnots M.succ)
    else seasonalExampleMonthState βMonth x₀ m
private lemma seasonalExampleMonthState_succ (βMonth : Fin 12 → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ)
    (M : Fin 12) : seasonalExampleMonthState βMonth x₀ (M.val + 1) =
      linearLevyOUSol (fun _ ↦ monthlyStepMatrices βMonth M) 0
        (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc)
        (calendarKnots M.succ) := by rw [seasonalExampleMonthState]; simp [M.isLt]
private noncomputable def seasonalExampleTrajectory (βMonth : Fin 12 → Fin 4 → ℝ)
    (x₀ : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  (Ici (365 : ℝ)).indicator (fun _ ↦ seasonalExampleMonthState βMonth x₀ 12) t +
    ∑ M : Fin 12, (Ico (calendarKnots M.castSucc) (calendarKnots M.succ)).indicator
      (fun s ↦ linearLevyOUSol (fun _ ↦ monthlyStepMatrices βMonth M) 0
        (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc) s) t
private lemma calendarKnots_le (M : Fin 12) :
    calendarKnots M.castSucc ≤ calendarKnots M.succ := by
  rw [calendarKnots_castSucc,
    calendarKnots_succ]; exact_mod_cast (monthStartDay_lt_monthEndDay M).le
private lemma seasonalExampleTrajectory_eq_on_month (βMonth : Fin 12 → Fin 4 → ℝ)
    (x₀ : Fin 4 → ℝ) (M : Fin 12) {t : ℝ}
    (ht : t ∈ uIcc (calendarKnots M.castSucc) (calendarKnots M.succ)) :
    seasonalExampleTrajectory βMonth x₀ t = linearLevyOUSol (fun _ ↦ monthlyStepMatrices βMonth M)
      0 (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc) t := by
  have hle := calendarKnots_le M; rw [uIcc_of_le hle] at ht
  have hdisj : ∀ M₁ M₂ : Fin 12, M₁ ≠ M₂ → Disjoint
      (Ico (calendarKnots M₁.castSucc) (calendarKnots M₁.succ))
      (Ico (calendarKnots M₂.castSucc) (calendarKnots M₂.succ)) := fun M₁ M₂ hne ↦ by
    rw [calendarKnots_castSucc, calendarKnots_succ, calendarKnots_castSucc, calendarKnots_succ,
      disjoint_left]
    exact fun _ h1 h2 ↦ hne ((monthOfTime_eq_of_mem_Ico h1.1 h1.2).symm.trans
      (monthOfTime_eq_of_mem_Ico h2.1 h2.2))
  rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
  · have hmem : t ∈ Ico (calendarKnots M.castSucc) (calendarKnots M.succ) := ⟨ht.1, ht_lt⟩
    have hlt365 : t < 365 := lt_of_lt_of_le ht_lt
      (by rw [calendarKnots_succ]; exact_mod_cast monthEndDay_le_365 M)
    rw [seasonalExampleTrajectory, indicator_of_notMem (not_le.mpr hlt365), zero_add,
      Finset.sum_eq_single M (fun M' _ hM' ↦ indicator_of_notMem (disjoint_left.mp
        (hdisj M M' hM'.symm) hmem) _) (fun h ↦ (h (Finset.mem_univ M)).elim),
      indicator_of_mem hmem]
  · by_cases hM11 : M.val + 1 < 12
    · let M' : Fin 12 := ⟨M.val + 1, hM11⟩
      have hknot : calendarKnots M.succ = calendarKnots M'.castSucc := by
        rw [calendarKnots_succ, calendarKnots_castSucc]
        exact_mod_cast (monthStartDay_succ ⟨M.val, by omega⟩).symm
      have hmem' : calendarKnots M.succ ∈ Ico (calendarKnots M'.castSucc)
          (calendarKnots M'.succ) := by
        rw [hknot, calendarKnots_castSucc, calendarKnots_succ]
        exact ⟨le_rfl, by exact_mod_cast monthStartDay_lt_monthEndDay M'⟩
      have hlt365 : calendarKnots M.succ < 365 := by
        rw [hknot, calendarKnots_castSucc]
        exact_mod_cast lt_of_lt_of_le (monthStartDay_lt_monthEndDay M') (monthEndDay_le_365 M')
      rw [seasonalExampleTrajectory, indicator_of_notMem (not_le.mpr hlt365), zero_add,
        Finset.sum_eq_single M' (fun M'' _ hM'' ↦ indicator_of_notMem (disjoint_left.mp
          (hdisj M' M'' hM''.symm) hmem') _) (fun h ↦ (h (Finset.mem_univ M')).elim),
        indicator_of_mem hmem', hknot, linearLevyOUSol_at_initial continuous_const]
      change seasonalExampleMonthState βMonth x₀ (M.val + 1) = _
      rw [seasonalExampleMonthState_succ, hknot]
    · have hM_eq : M = 11 := Fin.ext (by omega); subst hM_eq
      have h365 : calendarKnots (11 : Fin 12).succ = 365 := by
        rw [calendarKnots_succ, monthEndDay_last]; norm_num
      rw [seasonalExampleTrajectory, h365, indicator_of_mem (mem_Ici.mpr le_rfl),
        Finset.sum_eq_zero fun M' _ ↦ indicator_of_notMem (fun hm ↦ by
          rw [calendarKnots_succ] at hm
          exact not_lt_of_ge (by exact_mod_cast monthEndDay_le_365 M') hm.2) _, add_zero]
      change seasonalExampleMonthState βMonth x₀ ((11 : Fin 12).val + 1) = _
      rw [seasonalExampleMonthState_succ, h365]
private lemma seasonalExampleTrajectory_isSolOn (βMonth : Fin 12 → Fin 4 → ℝ) (x₀ : Fin 4 → ℝ)
    (M : Fin 12) : IsLinearLevyOUSolOn (fun _ ↦ monthlyStepMatrices βMonth M) 0
      (seasonalExampleTrajectory βMonth x₀ (calendarKnots M.castSucc)) (calendarKnots M.castSucc)
      (uIcc (calendarKnots M.castSucc) (calendarKnots M.succ))
      (seasonalExampleTrajectory βMonth x₀) := by
  rw [isLinearLevyOUSolOn_def]; intro t ht
  have hY := (isLinearLevyOUSol_def _ (0 : ℝ → Fin 4 → ℝ) _ _ _).mp
    (isLinearLevyOUSol_linearLevyOUSol (A := fun _ ↦ monthlyStepMatrices βMonth M) continuous_const
      (Z := (0 : ℝ → Fin 4 → ℝ)) (fun _ _ ↦ intervalIntegrable_const)
      (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc)) t
  have hXs : seasonalExampleTrajectory βMonth x₀ (calendarKnots M.castSucc) =
      seasonalExampleMonthState βMonth x₀ M.val := by
    rw [seasonalExampleTrajectory_eq_on_month _ _ M left_mem_uIcc,
      linearLevyOUSol_at_initial continuous_const]
  have hint : (∫ s in calendarKnots M.castSucc..t,
        monthlyStepMatrices βMonth M *ᵥ seasonalExampleTrajectory βMonth x₀ s) =
      ∫ s in calendarKnots M.castSucc..t, monthlyStepMatrices βMonth M *ᵥ
        linearLevyOUSol (fun _ ↦ monthlyStepMatrices βMonth M) 0
          (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hle := calendarKnots_le M; rw [uIcc_of_le hle] at ht; rw [uIcc_of_le ht.1] at hs
    rw [seasonalExampleTrajectory_eq_on_month _ _ M (uIcc_of_le hle ▸ ⟨hs.1, le_trans hs.2 ht.2⟩)]
  rw [seasonalExampleTrajectory_eq_on_month _ _ M ht, hXs, hint]; exact hY
private lemma intervalIntegrable_indicator {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {s : Set ℝ} {a b : ℝ} (hs : MeasurableSet s) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (s.indicator f) volume a b := ⟨hf.1.indicator hs, hf.2.indicator hs⟩
private lemma intervalIntegrable_seasonalExampleTrajectory (βMonth : Fin 12 → Fin 4 → ℝ)
    (x₀ : Fin 4 → ℝ) (a b : ℝ) :
    IntervalIntegrable (seasonalExampleTrajectory βMonth x₀) volume a b := by
  have hsum : IntervalIntegrable (∑ M : Fin 12,
      (Ico (calendarKnots M.castSucc) (calendarKnots M.succ)).indicator
        (linearLevyOUSol (fun _ ↦ monthlyStepMatrices βMonth M) 0
          (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc)))
      volume a b :=
    IntervalIntegrable.sum Finset.univ fun M _ ↦ intervalIntegrable_indicator
      (s := Ico (calendarKnots M.castSucc) (calendarKnots M.succ)) measurableSet_Ico
      (intervalIntegrable_linearLevyOUSol (A := fun _ ↦ monthlyStepMatrices βMonth M)
        continuous_const (Z := (0 : ℝ → Fin 4 → ℝ)) (fun _ _ ↦ intervalIntegrable_const)
        (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc) a b)
  have hsum' : IntervalIntegrable (fun t ↦ ∑ M : Fin 12,
      (Ico (calendarKnots M.castSucc) (calendarKnots M.succ)).indicator
        (fun s ↦ linearLevyOUSol (fun _ ↦ monthlyStepMatrices βMonth M) 0
          (seasonalExampleMonthState βMonth x₀ M.val) (calendarKnots M.castSucc) s) t)
      volume a b := by
    convert hsum using 1; ext t; simp only [Finset.sum_apply]
  exact (intervalIntegrable_indicator measurableSet_Ici intervalIntegrable_const).add hsum'

/-- **Unconditional non-degenerate seasonally modulated Section 4 witness**. -/
theorem seasonal_mean_reversion_nonvacuous_witness :
    let βMonth := monthlyMeanAr4 seasonalExampleMonthlyAr4
    (∀ t : ℝ, (monthlyStepCar4Matrix βMonth t).IsHurwitzStable) ∧
    (0 < withinMonthVar seasonalExampleMonthlyAr4 0 ∧
      0 < betweenMonthVar seasonalExampleMonthlyAr4 0 ∧
      withinMonthVar seasonalExampleMonthlyAr4 0 < pooledMonthlyVar seasonalExampleMonthlyAr4 0 ∧
      Real.sqrt (withinMonthVar seasonalExampleMonthlyAr4 0) /
          |pooledMonthlyMean seasonalExampleMonthlyAr4 0| <
        |empiricalVariationCoeff (pooledMonthlyAr4 seasonalExampleMonthlyAr4 0)|) ∧
    ¬ Commute (monthlyStepMatrices βMonth 0) (monthlyStepMatrices βMonth 6) ∧
    (0 < (piecewiseConstPropagator calendarKnots (monthlyStepMatrices βMonth)).det ∧
      (piecewiseConstPropagator calendarKnots (monthlyStepMatrices βMonth)).det < 1) ∧
    (∃ X : ℝ → Fin 4 → ℝ, X 0 ≠ 0 ∧ X 365 ≠ 0 ∧
      (∀ M : Fin 12, IsLinearLevyOUSolOn (fun _ ↦ monthlyStepMatrices βMonth M) 0
        (X (calendarKnots M.castSucc)) (calendarKnots M.castSucc)
        (uIcc (calendarKnots M.castSucc) (calendarKnots M.succ)) X) ∧
      X 365 = piecewiseConstLevyOUSol calendarKnots (monthlyStepMatrices βMonth) 0 (X 0)) ∧
    (let Xd : ℤ → ℝ := fun t ↦ (t : ℝ); let e : ℤ → ℝ := arResidual (βMonth 0) Xd
     e 4 ≠ 0 ∧ monthOfTime (0 : ℝ) = 0 ∧ monthOfTime ((0 + 1 : ℤ) : ℝ) = 0 ∧
     eulerState4 Xd (0 + 1) = (1 + monthlyStepCar4Matrix βMonth (0 : ℝ)) *ᵥ eulerState4 Xd 0 +
       e (0 + 4) • carUnitFour) := by
  intro βMonth
  have hRH : ∀ M : Fin 12, let α := ar4ToCar4 (βMonth M); 0 < α 0 ∧ 0 < α 1 ∧ 0 < α 2 ∧
      0 < α 3 ∧ α 2 < α 0 * α 1 ∧ α 2 ^ 2 + α 0 ^ 2 * α 3 < α 0 * α 1 * α 2 := fun M ↦ by
    rw [ar4ToCar4_seasonalExample M]; split_ifs <;> norm_num
  have hwithin : 0 < withinMonthVar seasonalExampleMonthlyAr4 0 := by
    rw [withinMonthVar_apply]; refine mul_pos (by norm_num) (Finset.sum_pos (fun M _ ↦
      Finset.sum_pos (fun y _ ↦ ?_) Finset.univ_nonempty) Finset.univ_nonempty)
    rw [monthlyMeanAr4_seasonalExample]; dsimp only [seasonalExampleMonthlyAr4]
    split_ifs <;> norm_num
  have hvar : ¬ ∀ M₁ M₂ : Fin 12, βMonth M₁ 0 = βMonth M₂ 0 := fun h ↦ by
    have h06 := h 0 6; simp only [βMonth, monthlyMeanAr4_seasonalExample] at h06
    norm_num [table3Ar4_apply] at h06
  have hbetween : 0 < betweenMonthVar seasonalExampleMonthlyAr4 0 := by
    have hlt := (withinMonthVar_lt_pooledMonthlyVar_iff seasonalExampleMonthlyAr4 0).mpr hvar
    rw [pooledMonthlyVar_eq_within_add_between] at hlt; linarith
  have hmean_ne : pooledMonthlyMean seasonalExampleMonthlyAr4 0 ≠ 0 := by
    rw [pooledMonthlyMean_eq_mean_monthlyMeanAr4, empiricalMean_apply]
    refine ne_of_gt (mul_pos (by norm_num) (Finset.sum_pos (fun M _ ↦ ?_) Finset.univ_nonempty))
    simp only [monthlyMeanAr4_seasonalExample]; split_ifs <;> norm_num [table3Ar4_apply]
  have hcomm : ¬ Commute (monthlyStepMatrices βMonth 0) (monthlyStepMatrices βMonth 6) := by
    intro hc
    have hrow : ∀ (γ δ : Fin 4 → ℝ), (carMatrix γ * carMatrix δ) 2 3 = -δ 0 := fun γ δ ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [carMatrix_apply]
    have hc23 := congr_fun (congr_fun hc.eq 2) 3
    simp only [monthlyStepMatrices_apply] at hc23; rw [hrow, hrow] at hc23
    have h0 : ar4ToCar4 (βMonth 0) 0 = 240 / 100 := by
      dsimp only [βMonth]; rw [ar4ToCar4_seasonalExample 0]; simp
    have h6 : ar4ToCar4 (βMonth 6) 0 = 295 / 100 := by
      dsimp only [βMonth]; rw [ar4ToCar4_seasonalExample 6]; simp
    rw [h0, h6] at hc23; norm_num at hc23
  have hdet := det_annual_piecewiseConstPropagator_lt_one βMonth fun M ↦ (hRH M).1
  let Xc : ℝ → Fin 4 → ℝ := seasonalExampleTrajectory βMonth (carUnitFirst 4)
  have hXc0 : Xc 0 = carUnitFirst 4 := by
    rw [show Xc 0 = seasonalExampleTrajectory βMonth (carUnitFirst 4)
        (calendarKnots (0 : Fin 12).castSucc) by simp [Xc],
      seasonalExampleTrajectory_eq_on_month _ _ 0 left_mem_uIcc,
      linearLevyOUSol_at_initial continuous_const]; rfl
  have hXc365_eq := annual_piecewiseConst_solution βMonth (Z := (0 : ℝ → Fin 4 → ℝ))
    (fun _ _ ↦ intervalIntegrable_const) (intervalIntegrable_seasonalExampleTrajectory βMonth _)
    (seasonalExampleTrajectory_isSolOn βMonth (carUnitFirst 4))
  have hXc0_ne : Xc 0 ≠ 0 := fun h0 ↦ by
    have hz := congrFun h0 0; rw [hXc0, carUnitFirst_apply] at hz; norm_num at hz
  have hXc365_ne : Xc 365 ≠ 0 := by
    change seasonalExampleTrajectory βMonth (carUnitFirst 4) 365 ≠ 0
    rw [hXc365_eq, piecewiseConstLevyOUSol_zero_driver]; intro h0; apply hXc0_ne
    have hdu : IsUnit (piecewiseConstPropagator calendarKnots (monthlyStepMatrices βMonth)).det :=
      isUnit_iff_ne_zero.mpr hdet.1.ne'
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdu] using
      congrArg (piecewiseConstPropagator calendarKnots (monthlyStepMatrices βMonth))⁻¹.mulVec h0
  have hm0 : monthOfTime (0 : ℝ) = 0 := monthOfTime_eq_of_mem_Ico
    (by rw [monthStartDay_zero]; norm_num) (by rw [monthEndDay_zero]; norm_num)
  have hm1 : monthOfTime ((0 + 1 : ℤ) : ℝ) = 0 := monthOfTime_eq_of_mem_Ico
    (by rw [monthStartDay_zero]; norm_num) (by rw [monthEndDay_zero]; norm_num)
  have he4 : arResidual (βMonth 0) (fun t : ℤ ↦ (t : ℝ)) 4 ≠ 0 := by
    rw [arResidual_apply, arPredictor_apply, Fin.sum_univ_four]
    simp only [βMonth, monthlyMeanAr4_seasonalExample, Fin.val_zero, Nat.cast_zero, zero_add,
      Fin.val_one, Nat.cast_one, Fin.val_two, Nat.cast_ofNat]; norm_num [table3Ar4_apply]
  refine ⟨(isHurwitzStable_monthlyStepCar4Matrix_iff_routhHurwitz βMonth).mpr hRH,
    ⟨hwithin, hbetween,
      (withinMonthVar_lt_pooledMonthlyVar_iff seasonalExampleMonthlyAr4 0).mpr hvar,
      abs_empiricalVariationCoeff_seasonal_inflation seasonalExampleMonthlyAr4 0 hmean_ne hvar⟩,
    hcomm, hdet, ⟨Xc, hXc0_ne, hXc365_ne, seasonalExampleTrajectory_isSolOn βMonth (carUnitFirst 4),
      hXc365_eq⟩, he4, hm0, hm1, ?_⟩
  simpa only [Int.cast_zero] using (intra_month_eulerState4_step_iff βMonth (t := (0 : ℤ))
    (by simpa only [Int.cast_zero] using hm0) (fun t : ℤ ↦ (t : ℝ))
    (arResidual (βMonth 0) fun t : ℤ ↦ (t : ℝ))).mpr (by rw [arResidual_apply]; ring)
end SeasonalWitness

end Papers.arxiv_2107_00825
