module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leigh A Roberts, "On the derivation of the
   Khmaladze transforms", arXiv:2101.07795, https://arxiv.org/abs/2101.07795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2101_07795.BridgeProjection
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Higher-Dimensional Khmaladze Rotations, Colour-Blind Symmetrization, and KT1 Regression

This module formalizes Section 2.8 and Section 3 of Leigh A Roberts, *On the derivation of the
Khmaladze transforms* (`arXiv:2101.07795`), under standard Lean axioms. Building on
`Papers.arxiv_2101_07795.BridgeProjection` and `TauCeti.Probability.Process.EmpiricalMeasure`,
we formalize two- and three-dimensional empirical processes, Brownian pillows, colour-blind
rectangle symmetrization and the $N(N+1)/2$ simplex folding reduction, two-covariate population
linear regression (centered and uncentered predictors), the empirical sample-mean covariance
formula, and the derivation of the first Khmaladze transform (KT1) innovation via survival and
score regressors.

## Main declarations

- **Section 2.8.1**: `Papers.arxiv_2101_07795.rect2D`, `Papers.arxiv_2101_07795.rect3D`,
  `Papers.arxiv_2101_07795.empiricalCdf2D`,
  `Papers.arxiv_2101_07795.empiricalCdf2D_succ_eq_measureReal_empiricalMeasure`,
  `Papers.arxiv_2101_07795.empiricalProcess2D`,
  `Papers.arxiv_2101_07795.brownianPillow2D`,
  `Papers.arxiv_2101_07795.covariance_brownianPillow2D`,
  `Papers.arxiv_2101_07795.exists_brownianPillow2D_witness`,
  `Papers.arxiv_2101_07795.brownianPillow3D`, `Papers.arxiv_2101_07795.card_prod_fin`,
  `Papers.arxiv_2101_07795.card_pi_fin`.
- **Section 2.8.2**: `Papers.arxiv_2101_07795.symRect2D`,
  `Papers.arxiv_2101_07795.mem_symRect2D_iff_min_max`,
  `Papers.arxiv_2101_07795.symRect3D`, `Papers.arxiv_2101_07795.mem_symRect3D_comp_perm`,
  `Papers.arxiv_2101_07795.UpperPair`, `Papers.arxiv_2101_07795.card_upperPair`,
  `Papers.arxiv_2101_07795.foldedSimplex`,
  `Papers.arxiv_2101_07795.probInner_foldedSimplex_eq`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_foldedSimplex_eq`.
- **Section 3.1**: `Papers.arxiv_2101_07795.twoRegCovMatrix`,
  `Papers.arxiv_2101_07795.twoRegCovMatrix_det`,
  `Papers.arxiv_2101_07795.twoRegCenteredPredictor`,
  `Papers.arxiv_2101_07795.cov_fst_sub_twoRegCenteredPredictor_eq_zero`,
  `Papers.arxiv_2101_07795.cov_snd_sub_twoRegCenteredPredictor_eq_zero`,
  `Papers.arxiv_2101_07795.twoRegUncenteredPredictor`,
  `Papers.arxiv_2101_07795.twoRegUncenteredPredictor_eq_centered_of_integral_eq_zero`.
- **Sections 3.2–3.3**: `Papers.arxiv_2101_07795.empSampleMean`,
  `Papers.arxiv_2101_07795.empSampleMean_succ_eq_integral_empiricalMeasure`,
  `Papers.arxiv_2101_07795.cov_empSampleMean_eq`,
  `Papers.arxiv_2101_07795.intervalCountRegressand`,
  `Papers.arxiv_2101_07795.survivalRegressor`, `Papers.arxiv_2101_07795.scoreRegressor`,
  `Papers.arxiv_2101_07795.condSurvivalScore`,
  `Papers.arxiv_2101_07795.centeredScoreRegressor`,
  `Papers.arxiv_2101_07795.integral_centeredScoreRegressor_eq_zero`,
  `Papers.arxiv_2101_07795.cov_survivalRegressor_centeredScoreRegressor_eq_zero`,
  `Papers.arxiv_2101_07795.cov_survivalRegressor_scoreRegressor`,
  `Papers.arxiv_2101_07795.variance_survivalRegressor`,
  `Papers.arxiv_2101_07795.cov_intervalCountRegressand_scoreRegressor`,
  `Papers.arxiv_2101_07795.cov_intervalCountRegressand_survivalRegressor`,
  `Papers.arxiv_2101_07795.kt1Innovation`,
  `Papers.arxiv_2101_07795.cov_survivalRegressor_kt1Innovation_eq_zero`,
  `Papers.arxiv_2101_07795.cov_scoreRegressor_kt1Innovation_eq_zero`,
  `Papers.arxiv_2101_07795.empSampleMean_eq_zero_iff_sum_counts_mul_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2101.07795`):

- Section 2.8.1 (``, lines 784–832):
  `Papers.arxiv_2101_07795.rect2D`, `Papers.arxiv_2101_07795.rect3D`,
  `Papers.arxiv_2101_07795.empiricalCdf2D`,
  `Papers.arxiv_2101_07795.empiricalCdf2D_succ_eq_measureReal_empiricalMeasure`,
  `Papers.arxiv_2101_07795.empiricalProcess2D`,
  `Papers.arxiv_2101_07795.brownianPillow2D`,
  `Papers.arxiv_2101_07795.brownianPillow2D_zero_left`,
  `Papers.arxiv_2101_07795.brownianPillow2D_one_left`,
  `Papers.arxiv_2101_07795.brownianPillow2D_zero_right`,
  `Papers.arxiv_2101_07795.brownianPillow2D_one_right`,
  `Papers.arxiv_2101_07795.covariance_brownianPillow2D`,
  `Papers.arxiv_2101_07795.exists_brownianPillow2D_witness`,
  `Papers.arxiv_2101_07795.brownianPillow3D`,
  `Papers.arxiv_2101_07795.brownianPillow3D_one_left`,
  `Papers.arxiv_2101_07795.brownianPillow3D_one_mid`,
  `Papers.arxiv_2101_07795.brownianPillow3D_one_right`,
  `Papers.arxiv_2101_07795.card_prod_fin`, `Papers.arxiv_2101_07795.card_pi_fin`.
- Section 2.8.2 (``, lines 834–858):
  `Papers.arxiv_2101_07795.symRect2D`, `Papers.arxiv_2101_07795.symRect2D_comm`,
  `Papers.arxiv_2101_07795.mem_symRect2D_swap`,
  `Papers.arxiv_2101_07795.mem_symRect2D_iff_min_max`,
  `Papers.arxiv_2101_07795.symRect3D`, `Papers.arxiv_2101_07795.mem_symRect3D_comp_perm`,
  `Papers.arxiv_2101_07795.UpperPair`, `Papers.arxiv_2101_07795.card_upperPair`,
  `Papers.arxiv_2101_07795.foldedSimplex`,
  `Papers.arxiv_2101_07795.probInner_foldedSimplex_eq`,
  `Papers.arxiv_2101_07795.covariance_bbFunc_foldedSimplex_eq`.
- Section 3.1 (``, ``, lines 866–914):
  `Papers.arxiv_2101_07795.twoRegCovMatrix`,
  `Papers.arxiv_2101_07795.twoRegCovMatrix_det`,
  `Papers.arxiv_2101_07795.twoRegCenteredPredictor`,
  `Papers.arxiv_2101_07795.cov_fst_sub_twoRegCenteredPredictor_eq_zero`,
  `Papers.arxiv_2101_07795.cov_snd_sub_twoRegCenteredPredictor_eq_zero`,
  `Papers.arxiv_2101_07795.twoRegUncenteredPredictor`,
  `Papers.arxiv_2101_07795.twoRegUncenteredPredictor_eq_centered_of_integral_eq_zero`.
- Sections 3.2–3.3 (``, ``, ``, ``,
  lines 915–1064):
  `Papers.arxiv_2101_07795.empSampleMean`,
  `Papers.arxiv_2101_07795.empSampleMean_succ_eq_integral_empiricalMeasure`,
  `Papers.arxiv_2101_07795.cov_empSampleMean_eq`,
  `Papers.arxiv_2101_07795.intervalCountRegressand`,
  `Papers.arxiv_2101_07795.survivalRegressor`, `Papers.arxiv_2101_07795.scoreRegressor`,
  `Papers.arxiv_2101_07795.condSurvivalScore`,
  `Papers.arxiv_2101_07795.centeredScoreRegressor`,
  `Papers.arxiv_2101_07795.integral_centeredScoreRegressor_eq_zero`,
  `Papers.arxiv_2101_07795.cov_survivalRegressor_centeredScoreRegressor_eq_zero`,
  `Papers.arxiv_2101_07795.cov_survivalRegressor_scoreRegressor`,
  `Papers.arxiv_2101_07795.variance_survivalRegressor`,
  `Papers.arxiv_2101_07795.cov_intervalCountRegressand_scoreRegressor`,
  `Papers.arxiv_2101_07795.cov_intervalCountRegressand_survivalRegressor`,
  `Papers.arxiv_2101_07795.kt1Innovation`,
  `Papers.arxiv_2101_07795.cov_fst_kt1Innovation_eq_zero`,
  `Papers.arxiv_2101_07795.cov_snd_kt1Innovation_eq_zero`,
  `Papers.arxiv_2101_07795.cov_survivalRegressor_kt1Innovation_eq_zero`,
  `Papers.arxiv_2101_07795.cov_scoreRegressor_kt1Innovation_eq_zero`,
  `Papers.arxiv_2101_07795.cellCount`,
  `Papers.arxiv_2101_07795.empSampleMean_eq_zero_iff_sum_counts_mul_eq_zero`.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2101_07795

/-! ### Section 2.8.1: Higher-Dimensional Rectangles, 2D Empirical Process, and Brownian Pillows -/

section HigherDimPillow

/-- Lower-left closed quadrant rectangle $R(a, b) = \{(x, y) : x \le a,\; y \le b\}$. -/
def rect2D (a b : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ a ∧ p.2 ≤ b}

lemma rect2D_def (a b : ℝ) : rect2D a b = {p | p.1 ≤ a ∧ p.2 ≤ b} := by
  unfold rect2D; rfl

@[simp, grind =] lemma mem_rect2D (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ rect2D a b ↔ p.1 ≤ a ∧ p.2 ≤ b := by
  rw [rect2D_def]; rfl

/-- Indicator of `rect2D a b` evaluated at `(x, y)` factors as a product of step indicators. -/
lemma indicator_rect2D_apply (a b x y : ℝ) :
    (rect2D a b).indicator (1 : ℝ × ℝ → ℝ) (x, y) =
      (if x ≤ a then (1 : ℝ) else 0) * (if y ≤ b then 1 else 0) := by
  by_cases hx : x ≤ a <;> by_cases hy : y ≤ b <;> simp [mem_rect2D, hx, hy]

/-- Three-dimensional lower-left orthant $R(a_1, a_2, a_3) = \{(x, y, z) :
x \le a_1,\; y \le a_2,\; z \le a_3\}$. -/
def rect3D (a₁ a₂ a₃ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ≤ a₁ ∧ p.2.1 ≤ a₂ ∧ p.2.2 ≤ a₃}

lemma rect3D_def (a₁ a₂ a₃ : ℝ) :
    rect3D a₁ a₂ a₃ = {p | p.1 ≤ a₁ ∧ p.2.1 ≤ a₂ ∧ p.2.2 ≤ a₃} := by
  unfold rect3D; rfl

@[simp, grind =] lemma mem_rect3D (a₁ a₂ a₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ rect3D a₁ a₂ a₃ ↔ p.1 ≤ a₁ ∧ p.2.1 ≤ a₂ ∧ p.2.2 ≤ a₃ := by
  rw [rect3D_def]; rfl

/-- Two-dimensional empirical distribution function
$H_n(x, y) = \frac{1}{n} \sum_{i=0}^{n-1} \mathbf{1}_{\{X_i \le x\}} \mathbf{1}_{\{Y_i \le y\}}$. -/
def empiricalCdf2D {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x y : ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
    (if X i ω ≤ x then (1 : ℝ) else 0) * (if Y i ω ≤ y then 1 else 0)

lemma empiricalCdf2D_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x y : ℝ) (ω : Ω) :
    empiricalCdf2D X Y n x y ω = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      (if X i ω ≤ x then (1 : ℝ) else 0) * (if Y i ω ≤ y then 1 else 0) := by
  unfold empiricalCdf2D; rfl

lemma empiricalCdf2D_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x y : ℝ) (ω : Ω) :
    0 ≤ empiricalCdf2D X Y n x y ω := by
  rw [empiricalCdf2D_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

lemma empiricalCdf2D_le_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x y : ℝ) (ω : Ω) :
    empiricalCdf2D X Y n x y ω ≤ 1 := by
  rw [empiricalCdf2D_def]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ∑ i ∈ Finset.range n,
        (if X i ω ≤ x then (1 : ℝ) else 0) * (if Y i ω ≤ y then 1 else 0) ≤ n := by
      calc
        ∑ i ∈ Finset.range n,
            (if X i ω ≤ x then (1 : ℝ) else 0) * (if Y i ω ≤ y then 1 else 0)
          ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs <;> norm_num
        _ = n := by simp
    calc
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
          (if X i ω ≤ x then (1 : ℝ) else 0) * (if Y i ω ≤ y then 1 else 0)
        ≤ (1 / (n : ℝ)) * n := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'

/-- Bridge from `empiricalCdf2D X Y (n + 1)` to the empirical measure of `(X i ω, Y i ω)` on
`rect2D x y`. -/
theorem empiricalCdf2D_succ_eq_measureReal_empiricalMeasure {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (n : ℕ) (x y : ℝ) (ω : Ω) :
    empiricalCdf2D X Y (n + 1) x y ω =
      ((TauCeti.Probability.empiricalMeasure (fun i ↦ (X i ω, Y i ω)) n :
        Measure (ℝ × ℝ)).real (rect2D x y)) := by
  have hrect : rect2D x y = Set.Iic x ×ˢ Set.Iic y := by
    ext p
    simp [mem_rect2D, Prod.le_def]
  have hmeas : MeasurableSet (rect2D x y) := hrect ▸ measurableSet_Iic.prod measurableSet_Iic
  rw [empiricalCdf2D_def, measureReal_def,
    TauCeti.Probability.empiricalMeasure_apply_toReal hmeas, one_div]
  refine congrArg (((n + 1 : ℕ) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (indicator_rect2D_apply x y (X i ω) (Y i ω)).symm

/-- Two-dimensional empirical process $v_n(x, y) = H_n(x, y) - H(x, y)$. -/
def empiricalProcess2D {Ω : Type*} (X Y : ℕ → Ω → ℝ) (H : ℝ → ℝ → ℝ)
    (n : ℕ) (x y : ℝ) (ω : Ω) : ℝ :=
  empiricalCdf2D X Y n x y ω - H x y

lemma empiricalProcess2D_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (H : ℝ → ℝ → ℝ)
    (n : ℕ) (x y : ℝ) (ω : Ω) :
    empiricalProcess2D X Y H n x y ω = empiricalCdf2D X Y n x y ω - H x y := by
  unfold empiricalProcess2D; rfl

/-- Two-dimensional Brownian pillow operator
$v(x, y) = w(x, y) - x\,w(1, y) - y\,w(x, 1) + x\,y\,w(1, 1)$. -/
def brownianPillow2D (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  w x y - x * w 1 y - y * w x 1 + x * y * w 1 1

lemma brownianPillow2D_def (w : ℝ → ℝ → ℝ) (x y : ℝ) :
    brownianPillow2D w x y = w x y - x * w 1 y - y * w x 1 + x * y * w 1 1 := by
  unfold brownianPillow2D; rfl

/-- Left-edge vanishing $v(0, y) = 0$ when $w(0, y) = w(0, 1) = 0$. -/
theorem brownianPillow2D_zero_left {w : ℝ → ℝ → ℝ} {y : ℝ}
    (hw0y : w 0 y = 0) (hw01 : w 0 1 = 0) :
    brownianPillow2D w 0 y = 0 := by
  simp [brownianPillow2D_def, hw0y, hw01]

/-- Right-edge vanishing $v(1, y) = 0$. -/
@[simp] theorem brownianPillow2D_one_left (w : ℝ → ℝ → ℝ) (y : ℝ) :
    brownianPillow2D w 1 y = 0 := by
  rw [brownianPillow2D_def]; ring

/-- Bottom-edge vanishing $v(x, 0) = 0$ when $w(x, 0) = w(1, 0) = 0$. -/
theorem brownianPillow2D_zero_right {w : ℝ → ℝ → ℝ} {x : ℝ}
    (hwx0 : w x 0 = 0) (hw10 : w 1 0 = 0) :
    brownianPillow2D w x 0 = 0 := by
  simp [brownianPillow2D_def, hwx0, hw10]

/-- Top-edge vanishing $v(x, 1) = 0$. -/
@[simp] theorem brownianPillow2D_one_right (w : ℝ → ℝ → ℝ) (x : ℝ) :
    brownianPillow2D w x 1 = 0 := by
  rw [brownianPillow2D_def]; ring

/-- Mean zero of the 2D Brownian pillow when `w` is centered. -/
theorem integral_brownianPillow2D {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (w : ℝ → ℝ → Ω → ℝ) (hw_int : ∀ a b, Integrable (w a b) P)
    (hw_mean : ∀ a b, ∫ ω, w a b ω ∂P = 0) (x y : ℝ) :
    ∫ ω, brownianPillow2D (fun a b ↦ w a b ω) x y ∂P = 0 := by
  simp only [brownianPillow2D_def]
  have h1 : Integrable (fun ω ↦ w x y ω - x * w 1 y ω) P :=
    (hw_int x y).sub ((hw_int 1 y).const_mul x)
  have h2 : Integrable (fun ω ↦ w x y ω - x * w 1 y ω - y * w x 1 ω) P :=
    h1.sub ((hw_int x 1).const_mul y)
  rw [integral_add h2 ((hw_int 1 1).const_mul (x * y)),
    integral_sub h1 ((hw_int x 1).const_mul y),
    integral_sub (hw_int x y) ((hw_int 1 y).const_mul x),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hw_mean x y, hw_mean 1 y, hw_mean x 1, hw_mean 1 1]
  ring

private lemma covariance_pillow_linear_left {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {A₁ A₂ A₃ A₄ Z : Ω → ℝ} (c₂ c₃ c₄ : ℝ)
    (h1 : MemLp A₁ 2 P) (h2 : MemLp A₂ 2 P) (h3 : MemLp A₃ 2 P) (h4 : MemLp A₄ 2 P)
    (hZ : MemLp Z 2 P) :
    cov[fun ω ↦ A₁ ω - c₂ * A₂ ω - c₃ * A₃ ω + c₄ * A₄ ω, Z; P] =
      cov[A₁, Z; P] - c₂ * cov[A₂, Z; P] - c₃ * cov[A₃, Z; P] + c₄ * cov[A₄, Z; P] := by
  have hc2 : MemLp (fun ω ↦ c₂ * A₂ ω) 2 P := h2.const_mul c₂
  have hc3 : MemLp (fun ω ↦ c₃ * A₃ ω) 2 P := h3.const_mul c₃
  have hc4 : MemLp (fun ω ↦ c₄ * A₄ ω) 2 P := h4.const_mul c₄
  have h12 : MemLp (fun ω ↦ A₁ ω - c₂ * A₂ ω) 2 P := h1.sub hc2
  have h123 : MemLp (fun ω ↦ A₁ ω - c₂ * A₂ ω - c₃ * A₃ ω) 2 P := h12.sub hc3
  change cov[(fun ω ↦ A₁ ω - c₂ * A₂ ω - c₃ * A₃ ω) + (fun ω ↦ c₄ * A₄ ω), Z; P] = _
  rw [covariance_add_left h123 hc4 hZ]
  change cov[(fun ω ↦ A₁ ω - c₂ * A₂ ω) - (fun ω ↦ c₃ * A₃ ω), Z; P] +
      cov[fun ω ↦ c₄ * A₄ ω, Z; P] = _
  rw [covariance_sub_left h12 hc3 hZ, covariance_fun_sub_left h1 hc2 hZ,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left]

private lemma covariance_pillow_linear_right {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Z B₁ B₂ B₃ B₄ : Ω → ℝ} (d₂ d₃ d₄ : ℝ)
    (hZ : MemLp Z 2 P) (h1 : MemLp B₁ 2 P) (h2 : MemLp B₂ 2 P) (h3 : MemLp B₃ 2 P)
    (h4 : MemLp B₄ 2 P) :
    cov[Z, fun ω ↦ B₁ ω - d₂ * B₂ ω - d₃ * B₃ ω + d₄ * B₄ ω; P] =
      cov[Z, B₁; P] - d₂ * cov[Z, B₂; P] - d₃ * cov[Z, B₃; P] + d₄ * cov[Z, B₄; P] := by
  rw [covariance_comm, covariance_pillow_linear_left d₂ d₃ d₄ h1 h2 h3 h4 hZ]
  simp_rw [covariance_comm _ Z]

/-- Covariance of the 2D Brownian pillow on $[0, 1]^2$:
$\mathrm{Cov}(v(x, y), v(x', y')) = (\min(x, x') - x x')(\min(y, y') - y y')$. -/
theorem covariance_brownianPillow2D {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (w : ℝ → ℝ → Ω → ℝ)
    (hw_memLp : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, MemLp (w a b) 2 P)
    (hw_cov : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      ∀ a' ∈ Set.Icc (0 : ℝ) 1, ∀ b' ∈ Set.Icc (0 : ℝ) 1,
        cov[w a b, w a' b'; P] = min a a' * min b b')
    {x y x' y' : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1) :
    cov[fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) x y,
        fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) x' y'; P] =
      (min x x' - x * x') * (min y y' - y * y') := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hR : MemLp (fun ω ↦ w x' y' ω - x' * w 1 y' ω - y' * w x' 1 ω + x' * y' * w 1 1 ω) 2 P :=
    (((hw_memLp x' hx' y' hy').sub ((hw_memLp 1 h1 y' hy').const_mul x')).sub
      ((hw_memLp x' hx' 1 h1).const_mul y')).add ((hw_memLp 1 h1 1 h1).const_mul (x' * y'))
  simp only [brownianPillow2D_def]
  rw [covariance_pillow_linear_left x y (x * y)
    (hw_memLp x hx y hy) (hw_memLp 1 h1 y hy) (hw_memLp x hx 1 h1) (hw_memLp 1 h1 1 h1) hR]
  rw [covariance_pillow_linear_right x' y' (x' * y')
    (hw_memLp x hx y hy) (hw_memLp x' hx' y' hy') (hw_memLp 1 h1 y' hy')
    (hw_memLp x' hx' 1 h1) (hw_memLp 1 h1 1 h1)]
  rw [covariance_pillow_linear_right x' y' (x' * y')
    (hw_memLp 1 h1 y hy) (hw_memLp x' hx' y' hy') (hw_memLp 1 h1 y' hy')
    (hw_memLp x' hx' 1 h1) (hw_memLp 1 h1 1 h1)]
  rw [covariance_pillow_linear_right x' y' (x' * y')
    (hw_memLp x hx 1 h1) (hw_memLp x' hx' y' hy') (hw_memLp 1 h1 y' hy')
    (hw_memLp x' hx' 1 h1) (hw_memLp 1 h1 1 h1)]
  rw [covariance_pillow_linear_right x' y' (x' * y')
    (hw_memLp 1 h1 1 h1) (hw_memLp x' hx' y' hy') (hw_memLp 1 h1 y' hy')
    (hw_memLp x' hx' 1 h1) (hw_memLp 1 h1 1 h1)]
  rw [hw_cov x hx y hy x' hx' y' hy', hw_cov x hx y hy 1 h1 y' hy',
    hw_cov x hx y hy x' hx' 1 h1, hw_cov x hx y hy 1 h1 1 h1,
    hw_cov 1 h1 y hy x' hx' y' hy', hw_cov 1 h1 y hy 1 h1 y' hy',
    hw_cov 1 h1 y hy x' hx' 1 h1, hw_cov 1 h1 y hy 1 h1 1 h1,
    hw_cov x hx 1 h1 x' hx' y' hy', hw_cov x hx 1 h1 1 h1 y' hy',
    hw_cov x hx 1 h1 x' hx' 1 h1, hw_cov x hx 1 h1 1 h1 1 h1,
    hw_cov 1 h1 1 h1 x' hx' y' hy', hw_cov 1 h1 1 h1 1 h1 y' hy',
    hw_cov 1 h1 1 h1 x' hx' 1 h1, hw_cov 1 h1 1 h1 1 h1 1 h1]
  simp only [min_eq_left hx.2, min_eq_right hx'.2, min_eq_left hy.2, min_eq_right hy'.2, min_self]
  ring

/-- Non-degenerate Brownian pillow witness on `Bool × unitInterval × unitInterval` satisfying all
hypotheses of `integral_brownianPillow2D` and `covariance_brownianPillow2D`, with variance
`1 / 16` at `(1 / 2, 1 / 2)`. -/
theorem exists_brownianPillow2D_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (w : ℝ → ℝ → Ω → ℝ),
      (∀ a b, Integrable (w a b) P) ∧
      (∀ a b, ∫ ω, w a b ω ∂P = 0) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, MemLp (w a b) 2 P) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        ∀ a' ∈ Set.Icc (0 : ℝ) 1, ∀ b' ∈ Set.Icc (0 : ℝ) 1,
          cov[w a b, w a' b'; P] = min a a' * min b b') ∧
      Var[fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) (1 / 2) (1 / 2); P] = 1 / 16 := by
  let μBool : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμBool : IsProbabilityMeasure μBool := ⟨by
    simp only [μBool, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : Measure (Bool × unitInterval × unitInterval) :=
    μBool.prod ((volume : Measure unitInterval).prod (volume : Measure unitInterval))
  have hP : IsProbabilityMeasure P := inferInstance
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let w : ℝ → ℝ → (Bool × unitInterval × unitInterval) → ℝ := fun a b ω ↦
    if a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 then
      sgn ω.1 * (if (ω.2.1 : ℝ) ≤ a then 1 else 0) * (if (ω.2.2 : ℝ) ≤ b then 1 else 0)
    else 0
  have hw_pos : ∀ {a b}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → ∀ ω, w a b ω =
      sgn ω.1 * (if (ω.2.1 : ℝ) ≤ a then 1 else 0) * (if (ω.2.2 : ℝ) ≤ b then 1 else 0) :=
    fun ha hb ω ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb⟩ h
  have hw_neg : ∀ {a b}, ¬(a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1) → ∀ ω, w a b ω = 0 :=
    fun hab ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hab
  have hw_meas : ∀ a b, Measurable (w a b) := fun a b ↦ by
    by_cases hab : a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1
    · rw [funext (hw_pos hab.1 hab.2)]
      have h1 : Measurable (fun ω : Bool × unitInterval × unitInterval ↦
          if (ω.2.1 : ℝ) ≤ a then (1 : ℝ) else 0) := Measurable.ite (measurableSet_le
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)) measurable_const)
        measurable_const measurable_const
      have h2 : Measurable (fun ω : Bool × unitInterval × unitInterval ↦
          if (ω.2.2 : ℝ) ≤ b then (1 : ℝ) else 0) := Measurable.ite (measurableSet_le
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)) measurable_const)
        measurable_const measurable_const
      exact (((measurable_of_finite sgn).comp measurable_fst).mul h1).mul h2
    · rw [funext (hw_neg hab)]; exact measurable_const
  have hw_memLp_all : ∀ a b, MemLp (w a b) 2 P := fun a b ↦
    MemLp.of_bound (hw_meas a b).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      dsimp [w, sgn]; cases ω.1 <;> split_ifs <;> norm_num)
  have hint_sgn : ∫ x, sgn x ∂μBool = 0 := by
    have hsgn_sm : StronglyMeasurable sgn := (measurable_of_finite sgn).stronglyMeasurable
    have hdt : Integrable sgn ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    have hdf : Integrable sgn ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by norm_num)).smul_measure (by simp)
    rw [show μBool = _ from rfl, integral_add_measure hdt hdf, integral_smul_measure,
      integral_smul_measure, integral_dirac' sgn true hsgn_sm, integral_dirac' sgn false hsgn_sm]
    norm_num [sgn]
  have hw_mean : ∀ a b, ∫ ω, w a b ω ∂P = 0 := fun a b ↦ by
    by_cases hab : a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1
    · have heq : w a b = fun ω ↦ sgn ω.1 * ((if (ω.2.1 : ℝ) ≤ a then (1 : ℝ) else 0) *
          (if (ω.2.2 : ℝ) ≤ b then (1 : ℝ) else 0)) :=
        funext fun ω ↦ by rw [hw_pos hab.1 hab.2, mul_assoc]
      rw [heq, show P = μBool.prod (volume.prod volume) from rfl,
        integral_prod_mul sgn (fun p : unitInterval × unitInterval ↦
          (if (p.1 : ℝ) ≤ a then (1 : ℝ) else 0) * (if (p.2 : ℝ) ≤ b then (1 : ℝ) else 0)),
        hint_sgn, zero_mul]
    · rw [funext (hw_neg hab), integral_zero]
  have hw_memLp : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, MemLp (w a b) 2 P :=
    fun a _ b _ ↦ hw_memLp_all a b
  have hint_Iic : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 →
      ∫ u : unitInterval, (if (u : ℝ) ≤ c then (1 : ℝ) else 0) ∂volume = c := by
    intro c hc
    let c' : unitInterval := ⟨c, hc⟩
    have hind : (fun u : unitInterval ↦ if (u : ℝ) ≤ c then (1 : ℝ) else 0) =
        (Set.Iic c').indicator (1 : unitInterval → ℝ) := funext fun u ↦ by
      by_cases hu : u ≤ c'
      · have hle : (u : ℝ) ≤ c := hu; simp [hu, hle]
      · have hlt : ¬ (u : ℝ) ≤ c := hu; simp [hu, hlt]
    rw [hind, integral_indicator measurableSet_Iic]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, unitInterval.volume_Iic]
    exact ENNReal.toReal_ofReal hc.1
  have hmin_ite (u x y : ℝ) : (if u ≤ x then (1 : ℝ) else 0) * (if u ≤ y then 1 else 0) =
      if u ≤ min x y then 1 else 0 := by
    by_cases h1 : u ≤ x <;> by_cases h2 : u ≤ y <;> simp [h1, h2, le_min_iff]
  have hw_cov : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      ∀ a' ∈ Set.Icc (0 : ℝ) 1, ∀ b' ∈ Set.Icc (0 : ℝ) 1,
        cov[w a b, w a' b'; P] = min a a' * min b b' := by
    intro a ha b hb a' ha' b' hb'
    rw [covariance_eq_sub (hw_memLp a ha b hb) (hw_memLp a' ha' b' hb'),
      hw_mean a b, hw_mean a' b', zero_mul, sub_zero]
    have hprod : (w a b * w a' b') = fun ω : Bool × (unitInterval × unitInterval) ↦
        (1 : ℝ) * ((if (ω.2.1 : ℝ) ≤ min a a' then (1 : ℝ) else 0) *
          (if (ω.2.2 : ℝ) ≤ min b b' then (1 : ℝ) else 0)) := funext fun ω ↦ by
      have hsgn_sq : sgn ω.1 * sgn ω.1 = 1 := by cases ω.1 <;> norm_num [sgn]
      simp only [Pi.mul_apply, hw_pos ha hb, hw_pos ha' hb']
      rw [show sgn ω.1 * (if (ω.2.1 : ℝ) ≤ a then 1 else 0) *
          (if (ω.2.2 : ℝ) ≤ b then 1 else 0) *
          (sgn ω.1 * (if (ω.2.1 : ℝ) ≤ a' then 1 else 0) *
            (if (ω.2.2 : ℝ) ≤ b' then 1 else 0)) =
          (sgn ω.1 * sgn ω.1) * (((if (ω.2.1 : ℝ) ≤ a then 1 else 0) *
            (if (ω.2.1 : ℝ) ≤ a' then 1 else 0)) * ((if (ω.2.2 : ℝ) ≤ b then 1 else 0) *
            (if (ω.2.2 : ℝ) ≤ b' then 1 else 0))) by ring, hsgn_sq, hmin_ite, hmin_ite]
    rw [hprod, show P = μBool.prod (volume.prod volume) from rfl,
      integral_prod_mul (fun _ : Bool ↦ (1 : ℝ)) (fun p : unitInterval × unitInterval ↦
        (if (p.1 : ℝ) ≤ min a a' then (1 : ℝ) else 0) *
          (if (p.2 : ℝ) ≤ min b b' then (1 : ℝ) else 0)),
      integral_prod_mul (fun u : unitInterval ↦ if (u : ℝ) ≤ min a a' then (1 : ℝ) else 0)
        (fun v : unitInterval ↦ if (v : ℝ) ≤ min b b' then (1 : ℝ) else 0),
      integral_const, probReal_univ, one_smul, one_mul,
      hint_Iic ⟨le_min ha.1 ha'.1, min_le_of_left_le ha.2⟩,
      hint_Iic ⟨le_min hb.1 hb'.1, min_le_of_left_le hb.2⟩]
  refine ⟨Bool × unitInterval × unitInterval, inferInstance, P, hP, w,
    fun a b ↦ (hw_memLp_all a b).integrable one_le_two, hw_mean, hw_memLp, hw_cov, ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem : MemLp (fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) (1 / 2) (1 / 2)) 2 P := by
    simp only [brownianPillow2D_def]
    exact (((hw_memLp _ hhalf _ hhalf).sub ((hw_memLp _ h1 _ hhalf).const_mul _)).sub
      ((hw_memLp _ hhalf _ h1).const_mul _)).add ((hw_memLp _ h1 _ h1).const_mul _)
  rw [← covariance_self hmem.aemeasurable,
    covariance_brownianPillow2D w hw_memLp hw_cov hhalf hhalf hhalf hhalf]
  norm_num

/-- Three-dimensional Brownian pillow operator (lines 817–823). -/
def brownianPillow3D (w : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  w x y z - z * w x y 1 - y * w x 1 z - x * w 1 y z +
    y * z * w x 1 1 + x * z * w 1 y 1 + x * y * w 1 1 z - x * y * z * w 1 1 1

lemma brownianPillow3D_def (w : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    brownianPillow3D w x y z =
      w x y z - z * w x y 1 - y * w x 1 z - x * w 1 y z +
        y * z * w x 1 1 + x * z * w 1 y 1 + x * y * w 1 1 z - x * y * z * w 1 1 1 := by
  unfold brownianPillow3D; rfl

/-- Face vanishing $z(1, y, z) = 0$. -/
@[simp] theorem brownianPillow3D_one_left (w : ℝ → ℝ → ℝ → ℝ) (y z : ℝ) :
    brownianPillow3D w 1 y z = 0 := by
  rw [brownianPillow3D_def]; ring

/-- Face vanishing $z(x, 1, z) = 0$. -/
@[simp] theorem brownianPillow3D_one_mid (w : ℝ → ℝ → ℝ → ℝ) (x z : ℝ) :
    brownianPillow3D w x 1 z = 0 := by
  rw [brownianPillow3D_def]; ring

/-- Face vanishing $z(x, y, 1) = 0$. -/
@[simp] theorem brownianPillow3D_one_right (w : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    brownianPillow3D w x y 1 = 0 := by
  rw [brownianPillow3D_def]; ring

/-- Origin-face vanishing $z(0, y, z) = 0$ when $w$ vanishes on the $x = 0$ faces. -/
theorem brownianPillow3D_zero_left {w : ℝ → ℝ → ℝ → ℝ} {y z : ℝ}
    (h1 : w 0 y z = 0) (h2 : w 0 y 1 = 0) (h3 : w 0 1 z = 0) (h4 : w 0 1 1 = 0) :
    brownianPillow3D w 0 y z = 0 := by
  simp [brownianPillow3D_def, h1, h2, h3, h4]

/-- Vectorized planar grid cardinality $|\mathrm{Fin}\,N \times \mathrm{Fin}\,N| = N^2$. -/
theorem card_prod_fin (N : ℕ) : Fintype.card (Fin N × Fin N) = N ^ 2 := by
  simp [sq]

/-- Vectorized $d$-dimensional grid cardinality $|\mathrm{Fin}\,d \to \mathrm{Fin}\,N| = N^d$. -/
theorem card_pi_fin (d N : ℕ) : Fintype.card (Fin d → Fin N) = N ^ d := by
  simp

end HigherDimPillow

/-! ### Section 2.8.2: Colour-Blind Symmetrization and $N(N+1)/2$ Folding Reduction -/

section ColourBlind

/-- Symmetrized planar rectangle $S(a, b) = R(a, b) \cup R(b, a)$. -/
def symRect2D (a b : ℝ) : Set (ℝ × ℝ) := rect2D a b ∪ rect2D b a

lemma symRect2D_def (a b : ℝ) : symRect2D a b = rect2D a b ∪ rect2D b a := by
  unfold symRect2D; rfl

@[simp, grind =] lemma mem_symRect2D (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ symRect2D a b ↔ (p.1 ≤ a ∧ p.2 ≤ b) ∨ (p.1 ≤ b ∧ p.2 ≤ a) := by
  rw [symRect2D_def]; rfl

/-- Symmetry $S(a, b) = S(b, a)$. -/
theorem symRect2D_comm (a b : ℝ) : symRect2D a b = symRect2D b a :=
  Set.union_comm _ _

/-- Colour-blind invariance $(y, x) \in S(a, b) \iff (x, y) \in S(a, b)$. -/
theorem mem_symRect2D_swap (a b x y : ℝ) :
    (y, x) ∈ symRect2D a b ↔ (x, y) ∈ symRect2D a b := by
  simp only [mem_symRect2D]; tauto

/-- Order-statistic characterization $(x, y) \in S(a, b) \iff \min(x, y) \le \min(a, b) \land
\max(x, y) \le \max(a, b)$. -/
theorem mem_symRect2D_iff_min_max (a b x y : ℝ) :
    (x, y) ∈ symRect2D a b ↔ min x y ≤ min a b ∧ max x y ≤ max a b := by
  rcases le_total x y with hxy | hyx <;> rcases le_total a b with hab | hba
  · simp only [mem_symRect2D, min_eq_left hxy, max_eq_right hxy, min_eq_left hab, max_eq_right hab]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩⟩
  · simp only [mem_symRect2D, min_eq_left hxy, max_eq_right hxy, min_eq_right hba, max_eq_left hba]
    exact ⟨by rintro (⟨_, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩⟩
  · simp only [mem_symRect2D, min_eq_right hyx, max_eq_left hyx, min_eq_left hab, max_eq_right hab]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩⟩
  · simp only [mem_symRect2D, min_eq_right hyx, max_eq_left hyx, min_eq_right hba, max_eq_left hba]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩

/-- Three-dimensional $S_3$-symmetrized rectangle
$S(a_1, a_2, a_3) = \bigcup_{\sigma \in S_3} R(a_{\sigma 1}, a_{\sigma 2}, a_{\sigma 3})$
(`\eqref{e 31}`, line 855). -/
def symRect3D (a : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  ⋃ σ : Equiv.Perm (Fin 3), {x | ∀ i, x i ≤ a (σ i)}

lemma symRect3D_def (a : Fin 3 → ℝ) :
    symRect3D a = ⋃ σ : Equiv.Perm (Fin 3), {x | ∀ i, x i ≤ a (σ i)} := by
  unfold symRect3D; rfl

@[simp, grind =] lemma mem_symRect3D (a x : Fin 3 → ℝ) :
    x ∈ symRect3D a ↔ ∃ σ : Equiv.Perm (Fin 3), ∀ i, x i ≤ a (σ i) := by
  rw [symRect3D_def]; simp

/-- Permutation invariance $x \circ \tau \in S(a) \iff x \in S(a)$ for $\tau \in S_3$. -/
theorem mem_symRect3D_comp_perm (a x : Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)) :
    (x ∘ τ) ∈ symRect3D a ↔ x ∈ symRect3D a := by
  simp only [mem_symRect3D, Function.comp_apply]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ * τ⁻¹, fun i ↦ ?_⟩
    simpa [Equiv.Perm.mul_apply] using hσ (τ⁻¹ i)
  · rintro ⟨σ, hσ⟩
    exact ⟨σ * τ, fun i ↦ hσ (τ i)⟩

/-- Upper-triangular index pairs $\{(i, j) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N : i \le j\}$
for colour-blind folding. -/
abbrev UpperPair (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}

/-- Cardinality of the folded upper-triangular index set is $N(N+1)/2$ (line 851). -/
theorem card_upperPair (N : ℕ) : Fintype.card (UpperPair N) = N * (N + 1) / 2 := by
  classical
  let sLe : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let sEq : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 = p.2
  let sLt : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sGt : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hLe : sLe = sEq ∪ sLt := by
    ext p; simp only [sLe, sEq, sLt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, le_iff_eq_or_lt]
  have hDisjEqLt : Disjoint sEq sLt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [sEq, sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact (ne_of_lt hp2) hp1
  have hCardEq : sEq.card = N := by
    trans (Finset.univ : Finset (Fin N)).card
    · refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _; exact ⟨(i, i), by simp [sEq], rfl⟩
    · exact Finset.card_fin N
  have hCardLtGt : sLt.card = sGt.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro q hq
      simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q.swap, by simp [sLt, hq], Prod.swap_swap q⟩
  have hUniv : (Finset.univ : Finset (Fin N × Fin N)) = sLe ∪ sGt := by
    ext p
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, sLe, sGt, Finset.mem_filter, true_and]
    exact le_or_gt p.1 p.2
  have hDisjLeGt : Disjoint sLe sGt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [sLe, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact not_le_of_gt hp2 hp1
  have hCardUniv : (Finset.univ : Finset (Fin N × Fin N)).card = N * N := by simp
  have hCardLe : sLe.card = sEq.card + sLt.card := by
    rw [hLe, Finset.card_union_of_disjoint hDisjEqLt]
  have hTotal : N * N = sLe.card + sGt.card := by
    rw [← hCardUniv, hUniv, Finset.card_union_of_disjoint hDisjLeGt]
  rw [Fintype.card_subtype]
  change sLe.card = N * (N + 1) / 2
  have h2 : 2 * sLe.card = N * (N + 1) := by
    have : N * (N + 1) = N + N * N := by ring
    omega
  omega

private def foldPair {N : ℕ} (p : Fin N × Fin N) : UpperPair N :=
  if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨p.swap, (not_le.mp h).le⟩

private lemma foldPair_of_le {N : ℕ} {p : Fin N × Fin N} (h : p.1 ≤ p.2) :
    foldPair p = ⟨p, h⟩ := by
  unfold foldPair; split_ifs; rfl

private lemma foldPair_of_not_le {N : ℕ} {p : Fin N × Fin N} (h : ¬ p.1 ≤ p.2) :
    foldPair p = ⟨p.swap, (not_le.mp h).le⟩ := by
  unfold foldPair; split_ifs; rfl

private lemma sum_prod_fin_eq_sum_upperPair {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin N × Fin N → M) :
    ∑ p : Fin N × Fin N, f p =
      ∑ u : UpperPair N, if u.1.1 = u.1.2 then f u.1 else f u.1 + f u.1.swap := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := foldPair)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases heq : u.1.1 = u.1.2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    have hfib : Finset.univ.filter (fun p : Fin N × Fin N ↦ foldPair p = u) = {u.1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        by_cases hle : p.1 ≤ p.2
        · rw [foldPair_of_le hle] at hp; exact congrArg Subtype.val hp
        · rw [foldPair_of_not_le hle] at hp
          have hswap : p.swap = u.1 := congrArg Subtype.val hp
          have hp_eq : p = u.1.swap := by rw [← hswap, Prod.swap_swap]
          rw [hp_eq]
          exact Prod.ext heq.symm heq
      · rintro rfl; exact foldPair_of_le u.2
    rw [hfib, Finset.sum_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have hlt : u.1.1 < u.1.2 := lt_of_le_of_ne u.2 heq
    have hne_swap : u.1 ≠ u.1.swap := by
      intro h; exact heq (congrArg Prod.fst h)
    have hfib : Finset.univ.filter (fun p : Fin N × Fin N ↦ foldPair p = u) =
        {u.1, u.1.swap} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hp
        by_cases hle : p.1 ≤ p.2
        · rw [foldPair_of_le hle] at hp; exact Or.inl (congrArg Subtype.val hp)
        · rw [foldPair_of_not_le hle] at hp
          have hswap : p.swap = u.1 := congrArg Subtype.val hp
          exact Or.inr (by rw [← hswap, Prod.swap_swap])
      · rintro (rfl | rfl)
        · exact foldPair_of_le u.2
        · exact foldPair_of_not_le (not_le_of_gt hlt)
    rw [hfib, Finset.sum_pair hne_swap]

/-- Folded probability simplex on `UpperPair N` obtained by symmetrizing a joint distribution
$h$ on $\mathrm{Fin}\,N \times \mathrm{Fin}\,N$ across unordered pairs $\{i, j\}$. -/
def foldedSimplex {N : ℕ} (h : StdSimplex ℝ≥0 (Fin N × Fin N)) :
    StdSimplex ℝ≥0 (UpperPair N) where
  weights := Finsupp.equivFunOnFinite.symm fun u ↦
    if u.1.1 = u.1.2 then h.weights u.1 else h.weights u.1 + h.weights u.1.swap
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← sum_prod_fin_eq_sum_upperPair (fun p ↦ h.weights p)]
    exact h.total_of_fintype

lemma foldedSimplex_weights_apply {N : ℕ} (h : StdSimplex ℝ≥0 (Fin N × Fin N))
    (u : UpperPair N) :
    (foldedSimplex h).weights u =
      if u.1.1 = u.1.2 then h.weights u.1 else h.weights u.1 + h.weights u.1.swap := by
  unfold foldedSimplex; rfl

/-- Invariance of the $L^2$-inner product under colour-blind simplex folding for symmetric
functions $\varphi, \psi$. -/
theorem probInner_foldedSimplex_eq {N : ℕ} (h : StdSimplex ℝ≥0 (Fin N × Fin N))
    {φ ψ : Fin N × Fin N → ℝ}
    (hφ : ∀ i j, φ (i, j) = φ (j, i)) (hψ : ∀ i j, ψ (i, j) = ψ (j, i)) :
    probInner (foldedSimplex h) (fun u ↦ φ u.1) (fun u ↦ ψ u.1) = probInner h φ ψ := by
  rw [probInner_eq_sum, probInner_eq_sum,
    sum_prod_fin_eq_sum_upperPair (fun p ↦ (h.weights p : ℝ) * (φ p * ψ p))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [foldedSimplex_weights_apply]
  by_cases heq : u.1.1 = u.1.2
  · simp [heq]
  · simp only [heq, ↓reduceIte, NNReal.coe_add]
    have hφs : φ u.1.swap = φ u.1 := hφ u.1.2 u.1.1
    have hψs : ψ u.1.swap = ψ u.1 := hψ u.1.2 u.1.1
    rw [hφs, hψs]
    ring

/-- Covariance invariance of the projected $P$-Brownian bridge under colour-blind folding from
$\mathrm{Fin}\,N \times \mathrm{Fin}\,N$ (dimension $N^2$) to `UpperPair N`
(dimension $N(N+1)/2$). -/
theorem covariance_bbFunc_foldedSimplex_eq {N : ℕ} (h : StdSimplex ℝ≥0 (Fin N × Fin N))
    {φ ψ : Fin N × Fin N → ℝ}
    (hφ : ∀ i j, φ (i, j) = φ (j, i)) (hψ : ∀ i j, ψ (i, j) = ψ (j, i)) :
    cov[bbFunc (foldedSimplex h) (fun u ↦ φ u.1),
        bbFunc (foldedSimplex h) (fun u ↦ ψ u.1);
        stdGaussian (EuclideanSpace ℝ (UpperPair N))] =
      cov[bbFunc h φ, bbFunc h ψ;
          stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))] := by
  have h1 : ∀ i j : Fin N, onesVec (Fin N × Fin N) (i, j) = onesVec (Fin N × Fin N) (j, i) :=
    fun _ _ ↦ rfl
  have hones : (fun u : UpperPair N ↦ onesVec (Fin N × Fin N) u.1) = onesVec (UpperPair N) := rfl
  rw [covariance_bbFunc, covariance_bbFunc,
    probInner_foldedSimplex_eq h hφ hψ,
    ← hones, probInner_foldedSimplex_eq h hφ h1, probInner_foldedSimplex_eq h hψ h1]

end ColourBlind

/-! ### Section 3.1: Two-Regressor Linear Projection Equations -/

section LinearRegression

/-- $2 \times 2$ covariance matrix $\mathrm{Covar}(X_1, X_2)$ of two real random variables
(line 889). -/
def twoRegCovMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ : Ω → ℝ) (P : Measure Ω) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Var[X₁; P], cov[X₁, X₂; P]; cov[X₂, X₁; P], Var[X₂; P]]

lemma twoRegCovMatrix_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ : Ω → ℝ) (P : Measure Ω) :
    twoRegCovMatrix X₁ X₂ P =
      !![Var[X₁; P], cov[X₁, X₂; P]; cov[X₂, X₁; P], Var[X₂; P]] := by
  unfold twoRegCovMatrix; rfl

@[simp, grind =] lemma twoRegCovMatrix_zero_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ : Ω → ℝ) (P : Measure Ω) : twoRegCovMatrix X₁ X₂ P 0 0 = Var[X₁; P] := by
  rw [twoRegCovMatrix_def]; rfl

@[simp, grind =] lemma twoRegCovMatrix_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ : Ω → ℝ) (P : Measure Ω) : twoRegCovMatrix X₁ X₂ P 0 1 = cov[X₁, X₂; P] := by
  rw [twoRegCovMatrix_def]; rfl

@[simp, grind =] lemma twoRegCovMatrix_one_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ : Ω → ℝ) (P : Measure Ω) : twoRegCovMatrix X₁ X₂ P 1 0 = cov[X₂, X₁; P] := by
  rw [twoRegCovMatrix_def]; rfl

@[simp, grind =] lemma twoRegCovMatrix_one_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ : Ω → ℝ) (P : Measure Ω) : twoRegCovMatrix X₁ X₂ P 1 1 = Var[X₂; P] := by
  rw [twoRegCovMatrix_def]; rfl

/-- Determinant $\det \mathrm{Covar}(X_1, X_2) = \mathrm{Var}(X_1)\mathrm{Var}(X_2) -
\mathrm{Cov}(X_1, X_2)^2$. -/
theorem twoRegCovMatrix_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ : Ω → ℝ) (P : Measure Ω) :
    (twoRegCovMatrix X₁ X₂ P).det = Var[X₁; P] * Var[X₂; P] - cov[X₁, X₂; P] ^ 2 := by
  rw [twoRegCovMatrix_def, Matrix.det_fin_two_of, covariance_comm X₂ X₁, sq]

/-- Centered linear regression predictor (`\eqref{e 45}`, line 901):
$\widehat{y}_t = \begin{pmatrix}x_{1t} & x_{2t}\end{pmatrix} \mathrm{Covar}(x_{1t}, x_{2t})^{-1}
\begin{pmatrix}E[(x_{1t}-Ex_{1t})y_t] \\ E[(x_{2t}-Ex_{2t})y_t]\end{pmatrix}$. -/
def twoRegCenteredPredictor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ Y : Ω → ℝ) (P : Measure Ω) (ω : Ω) : ℝ :=
  ![X₁ ω, X₂ ω] ⬝ᵥ
    ((twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
      ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P])

lemma twoRegCenteredPredictor_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ Y : Ω → ℝ) (P : Measure Ω) (ω : Ω) :
    twoRegCenteredPredictor X₁ X₂ Y P ω =
      ![X₁ ω, X₂ ω] ⬝ᵥ
        ((twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
          ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P]) := by
  unfold twoRegCenteredPredictor; rfl

private lemma integral_sub_mean_mul_eq_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (X ω - P[X]) * Y ω ∂P = cov[X, Y; P] := by
  have h1 : Integrable (fun ω ↦ (X ω - P[X]) * (Y ω - P[Y])) P :=
    (hX.sub (memLp_const _)).integrable_mul (hY.sub (memLp_const _))
  have h2 : Integrable (fun ω ↦ (X ω - P[X]) * P[Y]) P :=
    ((hX.integrable one_le_two).sub (integrable_const _)).mul_const _
  have h_eq : (fun ω ↦ (X ω - P[X]) * Y ω) =
      fun ω ↦ (X ω - P[X]) * (Y ω - P[Y]) + (X ω - P[X]) * P[Y] := by
    ext ω; ring
  rw [h_eq, integral_add h1 h2, integral_mul_const,
    integral_sub (hX.integrable one_le_two) (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self, zero_mul, add_zero]
  rfl

private lemma twoRegCovMatrix_mulVec_beta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ Y : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P)
    (hdet : (twoRegCovMatrix X₁ X₂ P).det ≠ 0) :
    twoRegCovMatrix X₁ X₂ P *ᵥ
      ((twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
        ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P]) =
      ![cov[X₁, Y; P], cov[X₂, Y; P]] := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec,
    integral_sub_mean_mul_eq_cov hX₁ hY, integral_sub_mean_mul_eq_cov hX₂ hY]

/-- Normal equation orthogonality $\mathrm{Cov}(X_1, Y - \widehat{Y}) = 0$ for `\eqref{e 45}`. -/
theorem cov_fst_sub_twoRegCenteredPredictor_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ Y : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P)
    (hdet : (twoRegCovMatrix X₁ X₂ P).det ≠ 0) :
    cov[X₁, fun ω ↦ Y ω - twoRegCenteredPredictor X₁ X₂ Y P ω; P] = 0 := by
  let β := (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
    ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P]
  have hpred : twoRegCenteredPredictor X₁ X₂ Y P = fun ω ↦ β 0 * X₁ ω + β 1 * X₂ ω := by
    ext ω
    simp only [twoRegCenteredPredictor_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, β]
    ring
  have hmem : MemLp (twoRegCenteredPredictor X₁ X₂ Y P) 2 P := by
    rw [hpred]; exact (hX₁.const_mul (β 0)).add (hX₂.const_mul (β 1))
  rw [covariance_fun_sub_right hX₁ hY hmem, hpred]
  have hcov_pred : cov[X₁, fun ω ↦ β 0 * X₁ ω + β 1 * X₂ ω; P] =
      Var[X₁; P] * β 0 + cov[X₁, X₂; P] * β 1 := by
    change cov[X₁, (fun ω ↦ β 0 * X₁ ω) + (fun ω ↦ β 1 * X₂ ω); P] = _
    rw [covariance_add_right hX₁ (hX₁.const_mul (β 0)) (hX₂.const_mul (β 1)),
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_self hX₁.aemeasurable]
    ring
  have hnorm0 : Var[X₁; P] * β 0 + cov[X₁, X₂; P] * β 1 = cov[X₁, Y; P] := by
    have h0 := congrFun (twoRegCovMatrix_mulVec_beta hX₁ hX₂ hY hdet) 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two, β] using h0
  rw [hcov_pred, hnorm0, sub_self]

/-- Normal equation orthogonality $\mathrm{Cov}(X_2, Y - \widehat{Y}) = 0$ for `\eqref{e 45}`. -/
theorem cov_snd_sub_twoRegCenteredPredictor_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ Y : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P)
    (hdet : (twoRegCovMatrix X₁ X₂ P).det ≠ 0) :
    cov[X₂, fun ω ↦ Y ω - twoRegCenteredPredictor X₁ X₂ Y P ω; P] = 0 := by
  let β := (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
    ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P]
  have hpred : twoRegCenteredPredictor X₁ X₂ Y P = fun ω ↦ β 0 * X₁ ω + β 1 * X₂ ω := by
    ext ω
    simp only [twoRegCenteredPredictor_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, β]
    ring
  have hmem : MemLp (twoRegCenteredPredictor X₁ X₂ Y P) 2 P := by
    rw [hpred]; exact (hX₁.const_mul (β 0)).add (hX₂.const_mul (β 1))
  rw [covariance_fun_sub_right hX₂ hY hmem, hpred]
  have hcov_pred : cov[X₂, fun ω ↦ β 0 * X₁ ω + β 1 * X₂ ω; P] =
      cov[X₂, X₁; P] * β 0 + Var[X₂; P] * β 1 := by
    change cov[X₂, (fun ω ↦ β 0 * X₁ ω) + (fun ω ↦ β 1 * X₂ ω); P] = _
    rw [covariance_add_right hX₂ (hX₁.const_mul (β 0)) (hX₂.const_mul (β 1)),
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_self hX₂.aemeasurable]
    ring
  have hnorm1 : cov[X₂, X₁; P] * β 0 + Var[X₂; P] * β 1 = cov[X₂, Y; P] := by
    have h1 := congrFun (twoRegCovMatrix_mulVec_beta hX₁ hX₂ hY hdet) 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two, β] using h1
  rw [hcov_pred, hnorm1, sub_self]

/-- Uncentered linear regression predictor (`\eqref{e 28}`, line 910):
$\widehat{y}_t = \begin{pmatrix}x_{1t} & x_{2t}\end{pmatrix} \mathrm{Covar}(x_{1t}, x_{2t})^{-1}
\begin{pmatrix}E[x_{1t} y_t] \\ E[x_{2t} y_t]\end{pmatrix}$. -/
def twoRegUncenteredPredictor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ Y : Ω → ℝ) (P : Measure Ω) (ω : Ω) : ℝ :=
  ![X₁ ω, X₂ ω] ⬝ᵥ
    ((twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ ![∫ ω', X₁ ω' * Y ω' ∂P, ∫ ω', X₂ ω' * Y ω' ∂P])

lemma twoRegUncenteredPredictor_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ Y : Ω → ℝ) (P : Measure Ω) (ω : Ω) :
    twoRegUncenteredPredictor X₁ X₂ Y P ω =
      ![X₁ ω, X₂ ω] ⬝ᵥ
        ((twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
          ![∫ ω', X₁ ω' * Y ω' ∂P, ∫ ω', X₂ ω' * Y ω' ∂P]) := by
  unfold twoRegUncenteredPredictor; rfl

/-- When $E[Y] = 0$, the uncentered predictor `\eqref{e 28}` and centered predictor `\eqref{e 45}`
coincide identically. -/
theorem twoRegUncenteredPredictor_eq_centered_of_integral_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {X₁ X₂ Y : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P)
    (hY_mean : ∫ ω', Y ω' ∂P = 0) (ω : Ω) :
    twoRegUncenteredPredictor X₁ X₂ Y P ω = twoRegCenteredPredictor X₁ X₂ Y P ω := by
  have h_id (X : Ω → ℝ) (hX : MemLp X 2 P) :
      ∫ ω', (X ω' - P[X]) * Y ω' ∂P = ∫ ω', X ω' * Y ω' ∂P := by
    have hXY : Integrable (fun ω' ↦ X ω' * Y ω') P := hX.integrable_mul hY
    have h_eq : (fun ω' ↦ (X ω' - P[X]) * Y ω') = fun ω' ↦ X ω' * Y ω' - P[X] * Y ω' := by
      ext ω'; ring
    rw [h_eq, integral_sub hXY ((hY.integrable one_le_two).const_mul _),
      integral_const_mul, hY_mean, mul_zero, sub_zero]
  rw [twoRegUncenteredPredictor_def, twoRegCenteredPredictor_def, h_id X₁ hX₁, h_id X₂ hX₂]

end LinearRegression

/-! ### Sections 3.2–3.3: Empirical Sample Mean Covariance and KT1 via Linear Regression -/

section KT1Regression

/-- Empirical sample mean $\int g(x)\,d\widehat{F}_n(x) = \frac{1}{n} \sum_{i=0}^{n-1} g(X_i)$. -/
def empSampleMean {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (g : α → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g (X i ω)

lemma empSampleMean_def {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (g : α → ℝ) (ω : Ω) :
    empSampleMean X n g ω = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g (X i ω) := by
  unfold empSampleMean; rfl

/-- Bridge from `empSampleMean X (n + 1)` to integration against
`TauCeti.Probability.empiricalMeasure`. -/
theorem empSampleMean_succ_eq_integral_empiricalMeasure {α Ω : Type*} [MeasurableSpace α]
    (X : ℕ → Ω → α) (n : ℕ) {g : α → ℝ} (hg : StronglyMeasurable g) (ω : Ω) :
    empSampleMean X (n + 1) g ω =
      ∫ y, g y ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure α) := by
  rw [TauCeti.Probability.integral_empiricalMeasure hg, smul_eq_mul, empSampleMean_def, one_div]

private lemma covariance_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {U U' V V' : Ω → ℝ} (hU : U =ᵐ[P] U') (hV : V =ᵐ[P] V') :
    cov[U, V; P] = cov[U', V'; P] := by
  simp only [covariance, integral_congr_ae hU, integral_congr_ae hV]
  refine integral_congr_ae ?_
  filter_upwards [hU, hV] with ω hωU hωV
  rw [hωU, hωV]

private lemma memLp_empSampleMean {α Ω : Type*} {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure α} {X : ℕ → Ω → α}
    (hlaw : ∀ i, HasLaw (X i) μ P) {g : α → ℝ} (hg : MemLp g 2 μ) (n : ℕ) :
    MemLp (empSampleMean X n g) 2 P := by
  have hsum : MemLp (∑ i ∈ Finset.range n, fun ω ↦ g (X i ω)) 2 P :=
    memLp_finsetSum' (Finset.range n) fun i _ ↦ (hlaw i).memLp_fun_comp hg
  have h_eq : empSampleMean X n g =
      fun ω ↦ (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, fun ω' ↦ g (X i ω')) ω := by
    ext ω; simp [empSampleMean_def]
  rw [h_eq]
  exact hsum.const_mul (1 / (n : ℝ))

private lemma integrable_sum_range_comp {α Ω : Type*} {mα : MeasurableSpace α}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure α} {X : ℕ → Ω → α}
    (hlaw : ∀ i, HasLaw (X i) μ P) {g : α → ℝ} (hg : Integrable g μ) (n : ℕ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range n, g (X i ω)) P := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((hlaw k).integrable_fun_comp hg)

private lemma integral_sum_range_comp {α Ω : Type*} {mα : MeasurableSpace α}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure α} {X : ℕ → Ω → α}
    (hlaw : ∀ i, HasLaw (X i) μ P) {g : α → ℝ} (hg : Integrable g μ) (n : ℕ) :
    ∫ ω, ∑ i ∈ Finset.range n, g (X i ω) ∂P = (n : ℝ) * ∫ x, g x ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    have hcomp : ∫ ω, g (X k ω) ∂P = ∫ x, g x ∂μ := by
      simpa [Function.comp_apply] using (hlaw k).integral_comp hg.aestronglyMeasurable
    rw [integral_add (integrable_sum_range_comp hlaw hg k)
      ((hlaw k).integrable_fun_comp hg), ih, hcomp]
    push_cast
    ring

private lemma integral_empSampleMean {α Ω : Type*} {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure α} {X : ℕ → Ω → α}
    (hlaw : ∀ i, HasLaw (X i) μ P) {g : α → ℝ} (hg : Integrable g μ)
    {n : ℕ} (hn : 0 < n) :
    ∫ ω, empSampleMean X n g ω ∂P = ∫ x, g x ∂μ := by
  simp only [empSampleMean_def]
  rw [integral_const_mul, integral_sum_range_comp hlaw hg n, one_div,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Empirical sample-mean covariance identity (`\eqref{e 24}`, line 950):
$\mathrm{Cov}\left(\int g_1\,d\widehat{F}_n,\; \int g_2\,d\widehat{F}_n\right) =
\frac{1}{n}\left(\int g_1 g_2\,d\mu - \int g_1\,d\mu \int g_2\,d\mu\right)$. -/
theorem cov_empSampleMean_eq {α Ω : Type*} {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {g₁ g₂ : α → ℝ} (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ)
    {n : ℕ} (hn : 0 < n) :
    cov[empSampleMean X n g₁, empSampleMean X n g₂; P] =
      (1 / (n : ℝ)) * ((∫ x, g₁ x * g₂ x ∂μ) - (∫ x, g₁ x ∂μ) * (∫ x, g₂ x ∂μ)) := by
  have hm₁ : empSampleMean X n g₁ =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g₁ (X i ω) :=
    funext fun ω ↦ empSampleMean_def X n g₁ ω
  have hm₂ : empSampleMean X n g₂ =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g₂ (X i ω) :=
    funext fun ω ↦ empSampleMean_def X n g₂ ω
  rw [hm₁, hm₂, covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum'
      (fun i _ ↦ (hlaw i).memLp_fun_comp hg₁) (fun j _ ↦ (hlaw j).memLp_fun_comp hg₂)]
  have hoff (i j : ℕ) (hij : i ≠ j) :
      cov[fun ω ↦ g₁ (X i ω), fun ω ↦ g₂ (X j ω); P] = 0 := by
    let g₁' := hg₁.aemeasurable.mk g₁
    let g₂' := hg₂.aemeasurable.mk g₂
    have hae₁ : (fun ω ↦ g₁ (X i ω)) =ᵐ[P] (fun ω ↦ g₁' (X i ω)) :=
      ae_of_ae_map (p := fun y ↦ g₁ y = g₁' y) (hlaw i).aemeasurable
        (by rw [(hlaw i).map_eq]; exact hg₁.aemeasurable.ae_eq_mk)
    have hae₂ : (fun ω ↦ g₂ (X j ω)) =ᵐ[P] (fun ω ↦ g₂' (X j ω)) :=
      ae_of_ae_map (p := fun y ↦ g₂ y = g₂' y) (hlaw j).aemeasurable
        (by rw [(hlaw j).map_eq]; exact hg₂.aemeasurable.ae_eq_mk)
    have hind_ij : IndepFun (g₁' ∘ X i) (g₂' ∘ X j) P :=
      (hind.indepFun hij).comp hg₁.aemeasurable.measurable_mk hg₂.aemeasurable.measurable_mk
    have hm₁' : MemLp g₁' 2 μ := hg₁.ae_eq hg₁.aemeasurable.ae_eq_mk
    have hm₂' : MemLp g₂' 2 μ := hg₂.ae_eq hg₂.aemeasurable.ae_eq_mk
    rw [covariance_congr_ae hae₁ hae₂]
    exact hind_ij.covariance_eq_zero
      ((hlaw i).memLp_comp hm₁') ((hlaw j).memLp_comp hm₂')
  have hdiag (i : ℕ) :
      cov[fun ω ↦ g₁ (X i ω), fun ω ↦ g₂ (X i ω); P] =
        (∫ x, g₁ x * g₂ x ∂μ) - (∫ x, g₁ x ∂μ) * (∫ x, g₂ x ∂μ) := by
    rw [(hlaw i).covariance_fun_comp hg₁.aemeasurable hg₂.aemeasurable,
      covariance_eq_sub hg₁ hg₂]
    rfl
  have hinner (i : ℕ) (hi : i ∈ Finset.range n) :
      ∑ j ∈ Finset.range n, cov[fun ω ↦ g₁ (X i ω), fun ω ↦ g₂ (X j ω); P] =
        (∫ x, g₁ x * g₂ x ∂μ) - (∫ x, g₁ x ∂μ) * (∫ x, g₂ x ∂μ) := by
    rw [Finset.sum_eq_single i]
    · exact hdiag i
    · intro j _ hji; exact hoff i j hji.symm
    · intro hni; exact absurd hi hni
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Interval death-count regressand $y_t = \int_t^{t+\Delta t} d\widehat{F}_n(x)$ (line 959). -/
def intervalCountRegressand {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t Δt : ℝ) (ω : Ω) : ℝ :=
  empSampleMean X n ((Set.Ioc t (t + Δt)).indicator 1) ω

lemma intervalCountRegressand_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t Δt : ℝ) (ω : Ω) :
    intervalCountRegressand X n t Δt ω =
      empSampleMean X n ((Set.Ioc t (t + Δt)).indicator 1) ω := by
  unfold intervalCountRegressand; rfl

/-- Survivor-proportion regressor $x_{1t} = \int_t^\infty d\widehat{F}_n(x)$ (line 960). -/
def survivalRegressor {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  empSampleMean X n ((Set.Ioi t).indicator 1) ω

lemma survivalRegressor_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    survivalRegressor X n t ω = empSampleMean X n ((Set.Ioi t).indicator 1) ω := by
  unfold survivalRegressor; rfl

/-- Future-score regressor $x_{2t} = \int_t^\infty h(x, \theta)\,d\widehat{F}_n(x)$ (line 963). -/
def scoreRegressor {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (h : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  empSampleMean X n ((Set.Ioi t).indicator h) ω

lemma scoreRegressor_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (h : ℝ → ℝ) (t : ℝ) (ω : Ω) :
    scoreRegressor X n h t ω = empSampleMean X n ((Set.Ioi t).indicator h) ω := by
  unfold scoreRegressor; rfl

/-- Conditional expectation of the score upon surviving past time $t$:
$E_\theta^t = \frac{\int_t^\infty h(x, \theta)\,dF_\theta(x)}{1 - F_\theta(t)}$ (line 968). -/
def condSurvivalScore (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x, (Set.Ioi t).indicator h x ∂μ) / (1 - μ.real (Set.Iic t))

lemma condSurvivalScore_def (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) :
    condSurvivalScore μ h t =
      (∫ x, (Set.Ioi t).indicator h x ∂μ) / (1 - μ.real (Set.Iic t)) := by
  unfold condSurvivalScore; rfl

/-- Centered future-score regressor
$x_{2t}^* = \int_t^\infty [h(x, \theta) - E_\theta^t]\,d\widehat{F}_n(x)$ (line 964). -/
def centeredScoreRegressor {Ω : Type*} (μ : Measure ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (h : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  empSampleMean X n ((Set.Ioi t).indicator fun x ↦ h x - condSurvivalScore μ h t) ω

lemma centeredScoreRegressor_def {Ω : Type*} (μ : Measure ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (h : ℝ → ℝ) (t : ℝ) (ω : Ω) :
    centeredScoreRegressor μ X n h t ω =
      empSampleMean X n ((Set.Ioi t).indicator fun x ↦ h x - condSurvivalScore μ h t) ω := by
  unfold centeredScoreRegressor; rfl

private lemma integral_indicator_Ioi_one_eq_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : ℝ) :
    ∫ x, (Set.Ioi t).indicator (1 : ℝ → ℝ) x ∂μ = 1 - μ.real (Set.Iic t) := by
  have hcompl := measureReal_add_measureReal_compl (μ := μ) (s := Set.Iic t) measurableSet_Iic
  rw [probReal_univ] at hcompl
  rw [integral_indicator measurableSet_Ioi]
  simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, ← Set.compl_Iic]
  linarith

private lemma integral_indicator_Ioi_sub_condSurvivalScore_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh : Integrable h μ) {t : ℝ}
    (hsurv : 1 - μ.real (Set.Iic t) ≠ 0) :
    ∫ x, (Set.Ioi t).indicator (fun x ↦ h x - condSurvivalScore μ h t) x ∂μ = 0 := by
  let c := condSurvivalScore μ h t
  have h_eq : (fun x ↦ (Set.Ioi t).indicator (fun y ↦ h y - c) x) =
      fun x ↦ (Set.Ioi t).indicator h x - (Set.Ioi t).indicator (fun _ ↦ c) x := by
    ext x; by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
  have hint1 : Integrable ((Set.Ioi t).indicator h) μ := hh.indicator measurableSet_Ioi
  have hint2 : Integrable ((Set.Ioi t).indicator (fun _ : ℝ ↦ c)) μ :=
    (integrable_const c).indicator measurableSet_Ioi
  have hc_int : ∫ x, (Set.Ioi t).indicator (fun _ : ℝ ↦ c) x ∂μ =
      c * (1 - μ.real (Set.Iic t)) := by
    have hsmul : (Set.Ioi t).indicator (fun _ : ℝ ↦ c) =
        fun x ↦ c * (Set.Ioi t).indicator (1 : ℝ → ℝ) x := by
      ext x; by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
    rw [hsmul, integral_const_mul, integral_indicator_Ioi_one_eq_one_sub]
  rw [h_eq, integral_sub hint1 hint2, hc_int]
  dsimp [c]
  rw [condSurvivalScore_def, div_mul_cancel₀ _ hsurv, sub_self]

/-- Zero expectation of the centered score regressor $E[x_{2t}^*] = 0$ (`\eqref{e 26}`,
line 977). -/
theorem integral_centeredScoreRegressor_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P) {h : ℝ → ℝ} (hh : Integrable h μ)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (hsurv : 1 - μ.real (Set.Iic t) ≠ 0) :
    ∫ ω, centeredScoreRegressor μ X n h t ω ∂P = 0 := by
  have hsub_int :
      Integrable ((Set.Ioi t).indicator fun x ↦ h x - condSurvivalScore μ h t) μ :=
    (hh.sub (integrable_const _)).indicator measurableSet_Ioi
  simp_rw [centeredScoreRegressor_def]
  rw [integral_empSampleMean hlaw hsub_int hn,
    integral_indicator_Ioi_sub_condSurvivalScore_eq_zero hh hsurv]

/-- Vanishing covariance $\mathrm{Cov}(x_{1t}, x_{2t}^*) = 0$ (lines 982–993), diagonalizing
the regressor covariance matrix. -/
theorem cov_survivalRegressor_centeredScoreRegressor_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (hsurv : 1 - μ.real (Set.Iic t) ≠ 0) :
    cov[survivalRegressor X n t, centeredScoreRegressor μ X n h t; P] = 0 := by
  let g₁ : ℝ → ℝ := (Set.Ioi t).indicator 1
  let g₂ : ℝ → ℝ := (Set.Ioi t).indicator fun x ↦ h x - condSurvivalScore μ h t
  have hg₁ : MemLp g₁ 2 μ := (memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet
  have hg₂ : MemLp g₂ 2 μ :=
    (hh.sub (memLp_const _)).indicator measurableSet_Ioi.nullMeasurableSet
  have hprod : ∀ x, g₁ x * g₂ x = g₂ x := by
    intro x; dsimp [g₁, g₂]; by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
  have hint₂ : ∫ x, g₂ x ∂μ = 0 :=
    integral_indicator_Ioi_sub_condSurvivalScore_eq_zero (hh.integrable one_le_two) hsurv
  have h1 : survivalRegressor X n t = empSampleMean X n g₁ :=
    funext fun ω ↦ survivalRegressor_def X n t ω
  have h2 : centeredScoreRegressor μ X n h t = empSampleMean X n g₂ :=
    funext fun ω ↦ centeredScoreRegressor_def μ X n h t ω
  rw [h1, h2, cov_empSampleMean_eq hind hlaw hg₁ hg₂ hn]
  simp_rw [hprod]
  rw [hint₂, mul_zero, sub_self, mul_zero]

/-- Covariance $\mathrm{Cov}(x_{1t}, x_{2t}) = \frac{1}{n} F_\theta(t)
\int_t^\infty h(x, \theta)\,dF_\theta(x)$ (line 1006). -/
theorem cov_survivalRegressor_scoreRegressor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    cov[survivalRegressor X n t, scoreRegressor X n h t; P] =
      (1 / (n : ℝ)) * (μ.real (Set.Iic t) * ∫ x, (Set.Ioi t).indicator h x ∂μ) := by
  let g₁ : ℝ → ℝ := (Set.Ioi t).indicator 1
  let g₂ : ℝ → ℝ := (Set.Ioi t).indicator h
  have hg₁ : MemLp g₁ 2 μ := (memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet
  have hg₂ : MemLp g₂ 2 μ := hh.indicator measurableSet_Ioi.nullMeasurableSet
  have hprod : ∀ x, g₁ x * g₂ x = g₂ x := by
    intro x; dsimp [g₁, g₂]; by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
  have h1 : survivalRegressor X n t = empSampleMean X n g₁ :=
    funext fun ω ↦ survivalRegressor_def X n t ω
  have h2 : scoreRegressor X n h t = empSampleMean X n g₂ :=
    funext fun ω ↦ scoreRegressor_def X n h t ω
  rw [h1, h2, cov_empSampleMean_eq hind hlaw hg₁ hg₂ hn]
  simp_rw [hprod]
  rw [integral_indicator_Ioi_one_eq_one_sub t]
  congr 1; ring

/-- Variance $\mathrm{Var}(x_{1t}) = \frac{1}{n} (1 - F_\theta(t)) F_\theta(t)$. -/
theorem variance_survivalRegressor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Var[survivalRegressor X n t; P] =
      (1 / (n : ℝ)) * ((1 - μ.real (Set.Iic t)) * μ.real (Set.Iic t)) := by
  let g₁ : ℝ → ℝ := (Set.Ioi t).indicator 1
  have hg₁ : MemLp g₁ 2 μ := (memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet
  have hprod : ∀ x, g₁ x * g₁ x = g₁ x := by
    intro x; dsimp [g₁]; by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
  have h1 : survivalRegressor X n t = empSampleMean X n g₁ :=
    funext fun ω ↦ survivalRegressor_def X n t ω
  have hmeas : AEMeasurable (survivalRegressor X n t) P := by
    rw [h1]; exact (memLp_empSampleMean hlaw hg₁ n).aemeasurable
  rw [← covariance_self hmeas, h1, cov_empSampleMean_eq hind hlaw hg₁ hg₁ hn]
  simp_rw [hprod]
  rw [integral_indicator_Ioi_one_eq_one_sub t]
  congr 1; ring

private lemma integral_indicator_Ioc_one_eq_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    {t Δt : ℝ} (hΔ : 0 ≤ Δt) :
    ∫ x, (Set.Ioc t (t + Δt)).indicator (1 : ℝ → ℝ) x ∂μ =
      μ.real (Set.Iic (t + Δt)) - μ.real (Set.Iic t) := by
  have hdisj : Disjoint (Set.Iic t) (Set.Ioc t (t + Δt)) := Set.Iic_disjoint_Ioc le_rfl
  have hunion : Set.Iic t ∪ Set.Ioc t (t + Δt) = Set.Iic (t + Δt) :=
    Set.Iic_union_Ioc_eq_Iic (by linarith)
  have hmeas := measureReal_union (μ := μ) hdisj measurableSet_Ioc
  rw [hunion] at hmeas
  rw [integral_indicator measurableSet_Ioc]
  simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  linarith

/-- Covariance $\mathrm{Cov}(y_t, x_{2t}) = \frac{1}{n}\left(\int_t^{t+\Delta t} h(x, \theta)\,
dF_\theta(x) - [F_\theta(t+\Delta t) - F_\theta(t)]\int_t^\infty h(x, \theta)\,dF_\theta(x)\right)$
(line 1014). -/
theorem cov_intervalCountRegressand_scoreRegressor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) {n : ℕ} (hn : 0 < n) {t Δt : ℝ} (hΔ : 0 ≤ Δt) :
    cov[intervalCountRegressand X n t Δt, scoreRegressor X n h t; P] =
      (1 / (n : ℝ)) *
        ((∫ x, (Set.Ioc t (t + Δt)).indicator h x ∂μ) -
          (μ.real (Set.Iic (t + Δt)) - μ.real (Set.Iic t)) *
            (∫ x, (Set.Ioi t).indicator h x ∂μ)) := by
  let g₁ : ℝ → ℝ := (Set.Ioc t (t + Δt)).indicator 1
  let g₂ : ℝ → ℝ := (Set.Ioi t).indicator h
  have hg₁ : MemLp g₁ 2 μ := (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  have hg₂ : MemLp g₂ 2 μ := hh.indicator measurableSet_Ioi.nullMeasurableSet
  have hprod : ∀ x, g₁ x * g₂ x = (Set.Ioc t (t + Δt)).indicator h x := by
    intro x
    dsimp [g₁, g₂]
    by_cases hx : x ∈ Set.Ioc t (t + Δt)
    · have hx_gt : x ∈ Set.Ioi t := hx.1
      simp [hx, hx_gt]
    · simp [hx]
  have h1 : intervalCountRegressand X n t Δt = empSampleMean X n g₁ :=
    funext fun ω ↦ intervalCountRegressand_def X n t Δt ω
  have h2 : scoreRegressor X n h t = empSampleMean X n g₂ :=
    funext fun ω ↦ scoreRegressor_def X n h t ω
  rw [h1, h2, cov_empSampleMean_eq hind hlaw hg₁ hg₂ hn]
  simp_rw [hprod]
  rw [integral_indicator_Ioc_one_eq_sub hΔ]

/-- Covariance $\mathrm{Cov}(y_t, x_{1t}) = \frac{1}{n}\left([F_\theta(t+\Delta t) - F_\theta(t)] -
[F_\theta(t+\Delta t) - F_\theta(t)][1 - F_\theta(t)]\right)$ (line 1026). -/
theorem cov_intervalCountRegressand_survivalRegressor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {n : ℕ} (hn : 0 < n) {t Δt : ℝ} (hΔ : 0 ≤ Δt) :
    cov[intervalCountRegressand X n t Δt, survivalRegressor X n t; P] =
      (1 / (n : ℝ)) *
        ((μ.real (Set.Iic (t + Δt)) - μ.real (Set.Iic t)) -
          (μ.real (Set.Iic (t + Δt)) - μ.real (Set.Iic t)) * (1 - μ.real (Set.Iic t))) := by
  let g₁ : ℝ → ℝ := (Set.Ioc t (t + Δt)).indicator 1
  let g₂ : ℝ → ℝ := (Set.Ioi t).indicator 1
  have hg₁ : MemLp g₁ 2 μ := (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  have hg₂ : MemLp g₂ 2 μ := (memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet
  have hprod : ∀ x, g₁ x * g₂ x = g₁ x := by
    intro x
    dsimp [g₁, g₂]
    by_cases hx : x ∈ Set.Ioc t (t + Δt)
    · have hx_gt : x ∈ Set.Ioi t := hx.1
      simp [hx, hx_gt]
    · simp [hx]
  have h1 : intervalCountRegressand X n t Δt = empSampleMean X n g₁ :=
    funext fun ω ↦ intervalCountRegressand_def X n t Δt ω
  have h2 : survivalRegressor X n t = empSampleMean X n g₂ :=
    funext fun ω ↦ survivalRegressor_def X n t ω
  rw [h1, h2, cov_empSampleMean_eq hind hlaw hg₁ hg₂ hn]
  simp_rw [hprod]
  rw [integral_indicator_Ioc_one_eq_sub hΔ, integral_indicator_Ioi_one_eq_one_sub t]

/-- First Khmaladze transform (KT1) innovation increment
$dw_{n\theta}(t) = \sqrt{n}(y_t - \widehat{y}_t)$ (`\eqref{e 29}`, line 1044). -/
def kt1Innovation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ Y : Ω → ℝ) (P : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt n * (Y ω - twoRegCenteredPredictor X₁ X₂ Y P ω)

lemma kt1Innovation_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X₁ X₂ Y : Ω → ℝ) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    kt1Innovation X₁ X₂ Y P n ω =
      Real.sqrt n * (Y ω - twoRegCenteredPredictor X₁ X₂ Y P ω) := by
  unfold kt1Innovation; rfl

/-- Orthogonality of the KT1 innovation to the first regressor $\mathrm{Cov}(X_1, dw_{n\theta}) = 0$
(line 1046). -/
theorem cov_fst_kt1Innovation_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ Y : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P)
    (hdet : (twoRegCovMatrix X₁ X₂ P).det ≠ 0) (n : ℕ) :
    cov[X₁, kt1Innovation X₁ X₂ Y P n; P] = 0 := by
  have hkt : kt1Innovation X₁ X₂ Y P n =
      fun ω ↦ Real.sqrt n * (Y ω - twoRegCenteredPredictor X₁ X₂ Y P ω) :=
    funext fun ω ↦ kt1Innovation_def X₁ X₂ Y P n ω
  rw [hkt, covariance_const_mul_right,
    cov_fst_sub_twoRegCenteredPredictor_eq_zero hX₁ hX₂ hY hdet, mul_zero]

/-- Orthogonality of the KT1 innovation to the second regressor
$\mathrm{Cov}(X_2, dw_{n\theta}) = 0$ (line 1046). -/
theorem cov_snd_kt1Innovation_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ Y : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P)
    (hdet : (twoRegCovMatrix X₁ X₂ P).det ≠ 0) (n : ℕ) :
    cov[X₂, kt1Innovation X₁ X₂ Y P n; P] = 0 := by
  have hkt : kt1Innovation X₁ X₂ Y P n =
      fun ω ↦ Real.sqrt n * (Y ω - twoRegCenteredPredictor X₁ X₂ Y P ω) :=
    funext fun ω ↦ kt1Innovation_def X₁ X₂ Y P n ω
  rw [hkt, covariance_const_mul_right,
    cov_snd_sub_twoRegCenteredPredictor_eq_zero hX₁ hX₂ hY hdet, mul_zero]

/-- The KT1 innovation is uncorrelated with the future survival regressor $x_{1t}$
(line 1046). -/
theorem cov_survivalRegressor_kt1Innovation_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P) {h : ℝ → ℝ} (hh : MemLp h 2 μ)
    {n : ℕ} {t Δt : ℝ}
    (hdet : (twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P).det ≠ 0) :
    cov[survivalRegressor X n t,
        kt1Innovation (survivalRegressor X n t) (scoreRegressor X n h t)
          (intervalCountRegressand X n t Δt) P n; P] = 0 := by
  have hx₁ : MemLp (survivalRegressor X n t) 2 P := by
    have heq : survivalRegressor X n t = empSampleMean X n ((Set.Ioi t).indicator 1) :=
      funext fun ω ↦ survivalRegressor_def X n t ω
    rw [heq]
    exact memLp_empSampleMean hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet) n
  have hx₂ : MemLp (scoreRegressor X n h t) 2 P := by
    have heq : scoreRegressor X n h t = empSampleMean X n ((Set.Ioi t).indicator h) :=
      funext fun ω ↦ scoreRegressor_def X n h t ω
    rw [heq]
    exact memLp_empSampleMean hlaw (hh.indicator measurableSet_Ioi.nullMeasurableSet) n
  have hy : MemLp (intervalCountRegressand X n t Δt) 2 P := by
    have heq : intervalCountRegressand X n t Δt =
        empSampleMean X n ((Set.Ioc t (t + Δt)).indicator 1) :=
      funext fun ω ↦ intervalCountRegressand_def X n t Δt ω
    rw [heq]
    exact memLp_empSampleMean hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet) n
  exact cov_fst_kt1Innovation_eq_zero hx₁ hx₂ hy hdet n

/-- The KT1 innovation is uncorrelated with the future score regressor $x_{2t}$
(line 1046). -/
theorem cov_scoreRegressor_kt1Innovation_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P) {h : ℝ → ℝ} (hh : MemLp h 2 μ)
    {n : ℕ} {t Δt : ℝ}
    (hdet : (twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P).det ≠ 0) :
    cov[scoreRegressor X n h t,
        kt1Innovation (survivalRegressor X n t) (scoreRegressor X n h t)
          (intervalCountRegressand X n t Δt) P n; P] = 0 := by
  have hx₁ : MemLp (survivalRegressor X n t) 2 P := by
    have heq : survivalRegressor X n t = empSampleMean X n ((Set.Ioi t).indicator 1) :=
      funext fun ω ↦ survivalRegressor_def X n t ω
    rw [heq]
    exact memLp_empSampleMean hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet) n
  have hx₂ : MemLp (scoreRegressor X n h t) 2 P := by
    have heq : scoreRegressor X n h t = empSampleMean X n ((Set.Ioi t).indicator h) :=
      funext fun ω ↦ scoreRegressor_def X n h t ω
    rw [heq]
    exact memLp_empSampleMean hlaw (hh.indicator measurableSet_Ioi.nullMeasurableSet) n
  have hy : MemLp (intervalCountRegressand X n t Δt) 2 P := by
    have heq : intervalCountRegressand X n t Δt =
        empSampleMean X n ((Set.Ioc t (t + Δt)).indicator 1) :=
      funext fun ω ↦ intervalCountRegressand_def X n t Δt ω
    rw [heq]
    exact memLp_empSampleMean hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet) n
  exact cov_snd_kt1Innovation_eq_zero hx₁ hx₂ hy hdet n

/-- Population score orthogonality $\int h(x, \theta)\,dF_\theta(x) = 0$ implies mean-zero sample
score $E[\int h(x, \theta)\,d\widehat{F}_n(x)] = 0$ (line 1061). -/
theorem integral_empSampleMean_eq_zero_of_integral_eq_zero {α Ω : Type*}
    {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure α}
    {X : ℕ → Ω → α} (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : α → ℝ} (hh : Integrable h μ) (hh_mean : ∫ x, h x ∂μ = 0)
    {n : ℕ} (hn : 0 < n) :
    ∫ ω, empSampleMean X n h ω ∂P = 0 := by
  rw [integral_empSampleMean hlaw hh hn, hh_mean]

/-- Number of observations $\nu_j(\omega) = \#\{i < n : X_i(\omega) \in C_j\}$ falling into cell
$C_j$. -/
def cellCount {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (C : Set α) (ω : Ω) : ℕ :=
  by classical exact ((Finset.range n).filter fun i ↦ X i ω ∈ C).card

lemma cellCount_def {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (C : Set α) (ω : Ω) :
    cellCount X n C ω =
      by classical exact ((Finset.range n).filter fun i ↦ X i ω ∈ C).card := by
  unfold cellCount; rfl

/-- Sample maximum likelihood estimating equation (`\eqref{e 30}`, line 1056):
$\int h(x, \hat{\theta})\,d\widehat{F}_n(x) = 0 \iff \sum_j \nu_j Q_{1j}(\hat{\theta}) = 0$
whenever $h$ takes constant value $Q_{1j}(\hat{\theta})$ on disjoint covering cells $C_j$. -/
theorem empSampleMean_eq_zero_iff_sum_counts_mul_eq_zero {α Ω ι : Type*} [Fintype ι]
    (X : ℕ → Ω → α) {n : ℕ} (hn : 0 < n) (C : ι → Set α) (Q : ι → ℝ) (h : α → ℝ)
    (hcover : ∀ x, ∃! j, x ∈ C j) (hconst : ∀ j x, x ∈ C j → h x = Q j) (ω : Ω) :
    empSampleMean X n h ω = 0 ↔ ∑ j : ι, (cellCount X n (C j) ω : ℝ) * Q j = 0 := by
  classical
  have hn_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hsum_eq : ∑ i ∈ Finset.range n, h (X i ω) =
      ∑ j : ι, (cellCount X n (C j) ω : ℝ) * Q j := by
    have hpt (i : ℕ) : h (X i ω) = ∑ j : ι, if X i ω ∈ C j then Q j else 0 := by
      rcases hcover (X i ω) with ⟨j₀, hj₀, huniq⟩
      rw [hconst j₀ (X i ω) hj₀, Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj_ne
        have hnot : X i ω ∉ C j := fun hj ↦ hj_ne (huniq j hj)
        simp [hnot]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
  rw [empSampleMean_def, mul_eq_zero, or_iff_right hn_ne, hsum_eq]

end KT1Regression

end Papers.arxiv_2101_07795
