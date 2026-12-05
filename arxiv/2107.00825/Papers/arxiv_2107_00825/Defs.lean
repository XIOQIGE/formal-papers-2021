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
public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import PaperLib.Probability.Distributions.NormalInverseGaussian
public import PaperLib.Statistics.TimeSeries.ARMAFilter
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Stratospheric Temperature Modeling (`arXiv:2107.00825v1`)

Foundational definitions and `@[simp]` API for *Stochastic modeling of stratospheric temperature*
(Mari Dahl Eggen, Kristina Rognlien Dahl, Sven Peter Näsholm, Steffen Mæland, `arXiv:2107.00825v1`),
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 2.1**: additive temperature decomposition `stratosphericTemp`, `deseasonalizedTemp`.
* **Section 2.2**: CARMA/CAR companion matrix `carMatrix` (via `Matrix.kostantCompanion`),
  unit basis vectors `carUnitFirst`, `carUnitLast`, `carUnitFour`, CARMA weight predicate
  `IsValidCarmaWeight`, `carmaProcess`, `carProcess`, discrete AR(`p`) predictors/residuals
  `arPredictor`, `arResidual`, `IsARProcess`, lag polynomial `arLagPoly`, the AR(4)–CAR(4)
  affine bijection `ar4ToCar4Equiv`, and half-life expressions `ouHalfLife`,
  `carHalfLifeFunctional`.
* **Section 3**: scaled residuals `scaledResidual`, Fourier-plus-trend seasonality
  `seasonalityFunc`, empirical Table 2 and Table 3 parameter constants, symmetric local variance
  `localVariance` / `localVarianceWindow`, seasonal variance 2-harmonic Fourier series
  `seasonalVarFourier` with Table 4 parameters, and sigmoid transition blends `shiftedSigmoid`,
  `sigmoidBlend`, `threeSeasonConnect`.
* **Section 4**: variation coefficients `variationCoeff` / `empiricalVariationCoeff`, the 365-day
  non-leap calendar `monthLengths`, `monthStartDay`, `monthEndDay`, `monthOfTime`, monthly mean
  AR(4) parameters `monthlyMeanAr4`, and 12-level step CAR(4) drift `monthlyStepCar4`,
  `monthlyStepCar4Matrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_00825

open MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Section 2.1: Stratospheric Temperature Decomposition -/

section TemperatureDecomposition

/-- Stratospheric temperature decomposition $S(t,\omega) = \Lambda(t) + Y(t,\omega)$. -/
def stratosphericTemp {Ω : Type*} (Λ : ℝ → ℝ) (Y : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Λ t + Y t ω

theorem stratosphericTemp_def {Ω : Type*} (Λ : ℝ → ℝ) (Y : ℝ → Ω → ℝ) :
    stratosphericTemp Λ Y = fun t ω ↦ Λ t + Y t ω := by rfl

@[simp, grind =]
theorem stratosphericTemp_apply {Ω : Type*} (Λ : ℝ → ℝ) (Y : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    stratosphericTemp Λ Y t ω = Λ t + Y t ω := by rfl

/-- Deseasonalized stratospheric temperature $Y(t,\omega) = S(t,\omega) - \Lambda(t)$. -/
def deseasonalizedTemp {Ω : Type*} (Λ : ℝ → ℝ) (S : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  S t ω - Λ t

theorem deseasonalizedTemp_def {Ω : Type*} (Λ : ℝ → ℝ) (S : ℝ → Ω → ℝ) :
    deseasonalizedTemp Λ S = fun t ω ↦ S t ω - Λ t := by rfl

@[simp, grind =]
theorem deseasonalizedTemp_apply {Ω : Type*} (Λ : ℝ → ℝ) (S : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    deseasonalizedTemp Λ S t ω = S t ω - Λ t := by rfl

@[simp]
theorem deseasonalizedTemp_stratosphericTemp {Ω : Type*} (Λ : ℝ → ℝ) (Y : ℝ → Ω → ℝ) :
    deseasonalizedTemp Λ (stratosphericTemp Λ Y) = Y := by
  ext t ω
  simp [deseasonalizedTemp_apply, stratosphericTemp_apply]

@[simp]
theorem stratosphericTemp_deseasonalizedTemp {Ω : Type*} (Λ : ℝ → ℝ) (S : ℝ → Ω → ℝ) :
    stratosphericTemp Λ (deseasonalizedTemp Λ S) = S := by
  ext t ω
  simp [stratosphericTemp_apply, deseasonalizedTemp_apply]

end TemperatureDecomposition

/-! ### 2. Section 2.2: CARMA(p, q), CAR(p), AR(p), AR(4)–CAR(4), and Half-Life -/

section CarArDefinitions

/-- The `p × p` CAR/OU companion matrix with `1` on the superdiagonal and bottom row
`[-α_{p-1}, ..., -α_0]` (corresponding to `[-α_p, ..., -α_1]` in 1-indexed notation). -/
def carMatrix {p : ℕ} (α : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.kostantCompanion α

theorem carMatrix_def {p : ℕ} (α : Fin p → ℝ) :
    carMatrix α = Matrix.kostantCompanion α := by rfl

@[simp, grind =]
theorem carMatrix_apply {p : ℕ} (α : Fin p → ℝ) (i j : Fin p) :
    carMatrix α i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = p then -α (Fin.rev j) else 0 := by
  rw [carMatrix_def, Matrix.kostantCompanion_apply]

theorem carMatrix_apply_castSucc_succ {m : ℕ} (α : Fin (m + 1) → ℝ) (i : Fin m) :
    carMatrix α i.castSucc i.succ = 1 := by
  rw [carMatrix_def, Matrix.kostantCompanion_apply_castSucc_succ]

theorem carMatrix_apply_last {m : ℕ} (α : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    carMatrix α (Fin.last m) j = -α (Fin.rev j) := by
  rw [carMatrix_def, Matrix.kostantCompanion_apply_last]

theorem carMatrix_apply_of_val_succ_lt {p : ℕ} (α : Fin p → ℝ) {i j : Fin p} (hi : i.val + 1 < p)
    (hij : i.val + 1 ≠ j.val) : carMatrix α i j = 0 := by
  rw [carMatrix_def, Matrix.kostantCompanion_apply_of_val_succ_lt α hi hij]

/-- The characteristic polynomial of `carMatrix α` is
`X ^ p + ∑ j : Fin p, C (α (Fin.rev j)) * X ^ j.val`. -/
theorem charpoly_carMatrix {p : ℕ} (α : Fin p → ℝ) :
    (carMatrix α).charpoly =
      Polynomial.X ^ p + ∑ j : Fin p, Polynomial.C (α (Fin.rev j)) * Polynomial.X ^ j.val := by
  rw [carMatrix_def, Matrix.charpoly_kostantCompanion]

/-- Explicit quartic characteristic polynomial `X^4 + α₀ X^3 + α₁ X^2 + α₂ X + α₃` for `p = 4`. -/
theorem charpoly_carMatrix_fin_four (α : Fin 4 → ℝ) :
    (carMatrix α).charpoly =
      Polynomial.X ^ 4 + Polynomial.C (α 0) * Polynomial.X ^ 3 +
        Polynomial.C (α 1) * Polynomial.X ^ 2 + Polynomial.C (α 2) * Polynomial.X +
        Polynomial.C (α 3) := by
  rw [charpoly_carMatrix, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two]
  have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
  have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
  have hr2 : Fin.rev (2 : Fin 4) = 1 := rfl
  have hr3 : Fin.rev (3 : Fin 4) = 0 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hr0, hr1, hr2, hr3, hv3]
  ring

/-- First standard basis vector `e₁` in `Fin p → ℝ` (`p ≠ 0`). -/
def carUnitFirst (p : ℕ) [NeZero p] : Fin p → ℝ :=
  Pi.single 0 1

theorem carUnitFirst_def (p : ℕ) [NeZero p] :
    carUnitFirst p = Pi.single (0 : Fin p) (1 : ℝ) := by rfl

@[simp, grind =]
theorem carUnitFirst_apply (p : ℕ) [NeZero p] (i : Fin p) :
    carUnitFirst p i = if i = 0 then 1 else 0 := by
  rw [carUnitFirst_def, Pi.single_apply, eq_comm]

/-- Last standard basis vector `e_p` in `Fin p → ℝ` (`p ≠ 0`). -/
def carUnitLast (p : ℕ) [NeZero p] : Fin p → ℝ :=
  Pi.single (Fin.last (p - 1) |>.cast (Nat.sub_add_cancel (NeZero.pos p))) 1

theorem carUnitLast_def (p : ℕ) [NeZero p] :
    carUnitLast p =
      Pi.single ((Fin.last (p - 1)).cast (Nat.sub_add_cancel (NeZero.pos p))) 1 := by
  rfl

@[simp, grind =]
theorem carUnitLast_apply (p : ℕ) [NeZero p] (i : Fin p) :
    carUnitLast p i = if i.val = p - 1 then 1 else 0 := by
  rw [carUnitLast_def, Pi.single_apply]
  have hval : ((Fin.last (p - 1)).cast (Nat.sub_add_cancel (NeZero.pos p)) : Fin p).val =
      p - 1 := by simp
  by_cases hi : i.val = p - 1
  · have hEq : ((Fin.last (p - 1)).cast (Nat.sub_add_cancel (NeZero.pos p)) : Fin p) = i := by
      ext; omega
    simp [hi, hEq]
  · have hNe : i ≠ ((Fin.last (p - 1)).cast (Nat.sub_add_cancel (NeZero.pos p)) : Fin p) := by
      intro h; exact hi (by simpa [hval] using congrArg Fin.val h)
    simp [hi, hNe]

/-- Fourth standard basis vector `e₄` in `Fin 4 → ℝ`. -/
def carUnitFour : Fin 4 → ℝ :=
  Pi.single 3 1

theorem carUnitFour_def : carUnitFour = Pi.single (3 : Fin 4) (1 : ℝ) := by rfl

@[simp, grind =]
theorem carUnitFour_apply (i : Fin 4) : carUnitFour i = if i = 3 then 1 else 0 := by
  rw [carUnitFour_def, Pi.single_apply, eq_comm]

theorem carUnitLast_four : carUnitLast 4 = carUnitFour := by
  ext i
  fin_cases i <;> simp

/-- Validity predicate for 0-indexed CARMA(`p, q`) weight vectors: `q < p`, `b q ≠ 0`, and
`b j = 0` for all `j > q`. -/
def IsValidCarmaWeight {p : ℕ} (q : ℕ) (b : Fin p → ℝ) : Prop :=
  q < p ∧ (∃ hq : q < p, b ⟨q, hq⟩ ≠ 0) ∧ ∀ j : Fin p, q < j.val → b j = 0

theorem isValidCarmaWeight_def {p : ℕ} (q : ℕ) (b : Fin p → ℝ) :
    IsValidCarmaWeight q b =
      (q < p ∧ (∃ hq : q < p, b ⟨q, hq⟩ ≠ 0) ∧ ∀ j : Fin p, q < j.val → b j = 0) := by rfl

@[simp, grind =]
theorem isValidCarmaWeight_iff {p : ℕ} (q : ℕ) (b : Fin p → ℝ) :
    IsValidCarmaWeight q b ↔
      q < p ∧ (∃ hq : q < p, b ⟨q, hq⟩ ≠ 0) ∧ ∀ j : Fin p, q < j.val → b j = 0 := by rfl

theorem isValidCarmaWeight_carUnitFirst (p : ℕ) [NeZero p] :
    IsValidCarmaWeight 0 (carUnitFirst p) := by
  refine ⟨NeZero.pos p, ⟨NeZero.pos p, by simp⟩, fun j hj ↦ ?_⟩
  have hne : j ≠ 0 := fun h ↦ by simp [h] at hj
  simp [hne]

/-- CARMA(`p, q`) output process `Y(t, ω) = b ⬝ᵥ X(t, ω)`. -/
def carmaProcess {p : ℕ} {Ω : Type*} (b : Fin p → ℝ) (X : ℝ → Ω → Fin p → ℝ) (t : ℝ)
    (ω : Ω) : ℝ :=
  dotProduct b (X t ω)

theorem carmaProcess_def {p : ℕ} {Ω : Type*} (b : Fin p → ℝ) (X : ℝ → Ω → Fin p → ℝ) :
    carmaProcess b X = fun t ω ↦ dotProduct b (X t ω) := by rfl

@[simp, grind =]
theorem carmaProcess_apply {p : ℕ} {Ω : Type*} (b : Fin p → ℝ) (X : ℝ → Ω → Fin p → ℝ)
    (t : ℝ) (ω : Ω) : carmaProcess b X t ω = dotProduct b (X t ω) := by rfl

/-- CAR(`p`) output process `Y(t, ω) = X_0(t, ω)` (first coordinate `X₁(t, ω)`). -/
def carProcess {p : ℕ} [NeZero p] {Ω : Type*} (X : ℝ → Ω → Fin p → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  X t ω 0

theorem carProcess_def {p : ℕ} [NeZero p] {Ω : Type*} (X : ℝ → Ω → Fin p → ℝ) :
    carProcess X = fun t ω ↦ X t ω 0 := by rfl

@[simp, grind =]
theorem carProcess_apply {p : ℕ} [NeZero p] {Ω : Type*} (X : ℝ → Ω → Fin p → ℝ)
    (t : ℝ) (ω : Ω) : carProcess X t ω = X t ω 0 := by rfl

@[simp]
theorem carmaProcess_carUnitFirst {p : ℕ} [NeZero p] {Ω : Type*} (X : ℝ → Ω → Fin p → ℝ) :
    carmaProcess (carUnitFirst p) X = carProcess X := by
  ext t ω
  rw [carmaProcess_apply, carUnitFirst_def, single_dotProduct, one_mul, carProcess_apply]

/-- Discrete AR(`p`) one-step linear predictor `∑ k, β_k X(t - (k + 1))`. -/
def arPredictor {p : ℕ} (β : Fin p → ℝ) (X : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ k : Fin p, β k * X (t - ((k.val : ℤ) + 1))

theorem arPredictor_def {p : ℕ} (β : Fin p → ℝ) (X : ℤ → ℝ) :
    arPredictor β X = fun t ↦ ∑ k : Fin p, β k * X (t - ((k.val : ℤ) + 1)) := by rfl

@[simp, grind =]
theorem arPredictor_apply {p : ℕ} (β : Fin p → ℝ) (X : ℤ → ℝ) (t : ℤ) :
    arPredictor β X t = ∑ k : Fin p, β k * X (t - ((k.val : ℤ) + 1)) := by rfl

/-- Discrete AR(`p`) residual `e(t) = X(t) - arPredictor β X t`. -/
def arResidual {p : ℕ} (β : Fin p → ℝ) (X : ℤ → ℝ) (t : ℤ) : ℝ :=
  X t - arPredictor β X t

theorem arResidual_def {p : ℕ} (β : Fin p → ℝ) (X : ℤ → ℝ) :
    arResidual β X = fun t ↦ X t - arPredictor β X t := by rfl

@[simp, grind =]
theorem arResidual_apply {p : ℕ} (β : Fin p → ℝ) (X : ℤ → ℝ) (t : ℤ) :
    arResidual β X t = X t - arPredictor β X t := by rfl

/-- Discrete AR(`p`) equation `X(t) = ∑ k, β_k X(t - (k + 1)) + e(t)` for all `t : ℤ`. -/
def IsARProcess {p : ℕ} (β : Fin p → ℝ) (X e : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, X t = arPredictor β X t + e t

theorem isARProcess_def {p : ℕ} (β : Fin p → ℝ) (X e : ℤ → ℝ) :
    IsARProcess β X e = (∀ t : ℤ, X t = arPredictor β X t + e t) := by rfl

@[simp, grind =]
theorem isARProcess_iff_arResidual {p : ℕ} (β : Fin p → ℝ) (X e : ℤ → ℝ) :
    IsARProcess β X e ↔ ∀ t : ℤ, e t = arResidual β X t := by
  constructor
  · intro h t
    rw [arResidual_apply, h t]
    ring
  · intro h t
    rw [h t, arResidual_apply]
    ring

/-- Pointwise stochastic AR(`p`) predicate for processes `X e : ℤ → Ω → ℝ`. -/
def IsStochasticARProcess {p : ℕ} {Ω : Type*} (β : Fin p → ℝ) (X e : ℤ → Ω → ℝ) : Prop :=
  ∀ ω : Ω, IsARProcess β (fun t ↦ X t ω) (fun t ↦ e t ω)

theorem isStochasticARProcess_def {p : ℕ} {Ω : Type*} (β : Fin p → ℝ) (X e : ℤ → Ω → ℝ) :
    IsStochasticARProcess β X e =
      (∀ ω : Ω, IsARProcess β (fun t ↦ X t ω) (fun t ↦ e t ω)) := by rfl

@[simp, grind =]
theorem isStochasticARProcess_iff {p : ℕ} {Ω : Type*} (β : Fin p → ℝ) (X e : ℤ → Ω → ℝ) :
    IsStochasticARProcess β X e ↔ ∀ ω t, e t ω = arResidual β (fun s ↦ X s ω) t := by
  simp [isStochasticARProcess_def]

/-- Lag polynomial `1 - ∑ k : Fin p, C (β k) * X ^ (k.val + 1)` associated with AR(`p`)
coefficients `β`. -/
def arLagPoly {p : ℕ} (β : Fin p → ℝ) : Polynomial ℝ :=
  1 - ∑ k : Fin p, Polynomial.C (β k) * Polynomial.X ^ (k.val + 1)

theorem arLagPoly_def {p : ℕ} (β : Fin p → ℝ) :
    arLagPoly β = 1 - ∑ k : Fin p, Polynomial.C (β k) * Polynomial.X ^ (k.val + 1) := by rfl

@[simp]
theorem arLagPoly_coeff_zero {p : ℕ} (β : Fin p → ℝ) : (arLagPoly β).coeff 0 = 1 := by
  rw [arLagPoly_def, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl]
  have hsum : (∑ k : Fin p, Polynomial.C (β k) * Polynomial.X ^ (k.val + 1)).coeff 0 = 0 := by
    simp [Polynomial.coeff_X_pow]
  rw [hsum, sub_zero]

/-- AR(4)-to-CAR(4) coefficient transformation (Eq. `eq:ar_car_connection`). -/
def ar4ToCar4 (β : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![4 - β 0, -3 * β 0 - β 1 + 6, -3 * β 0 - 2 * β 1 - β 2 + 4, -β 0 - β 1 - β 2 - β 3 + 1]

theorem ar4ToCar4_def (β : Fin 4 → ℝ) :
    ar4ToCar4 β =
      ![4 - β 0, -3 * β 0 - β 1 + 6, -3 * β 0 - 2 * β 1 - β 2 + 4, -β 0 - β 1 - β 2 - β 3 + 1] := by
  rfl

@[simp, grind =]
theorem ar4ToCar4_zero (β : Fin 4 → ℝ) : ar4ToCar4 β 0 = 4 - β 0 := by rfl

@[simp, grind =]
theorem ar4ToCar4_one (β : Fin 4 → ℝ) : ar4ToCar4 β 1 = -3 * β 0 - β 1 + 6 := by rfl

@[simp, grind =]
theorem ar4ToCar4_two (β : Fin 4 → ℝ) : ar4ToCar4 β 2 = -3 * β 0 - 2 * β 1 - β 2 + 4 := by rfl

@[simp, grind =]
theorem ar4ToCar4_three (β : Fin 4 → ℝ) : ar4ToCar4 β 3 = -β 0 - β 1 - β 2 - β 3 + 1 := by rfl

/-- Explicit inverse CAR(4)-to-AR(4) coefficient transformation. -/
def car4ToAr4 (α : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![4 - α 0, 3 * α 0 - α 1 - 6, -3 * α 0 + 2 * α 1 - α 2 + 4, α 0 - α 1 + α 2 - α 3 - 1]

theorem car4ToAr4_def (α : Fin 4 → ℝ) :
    car4ToAr4 α =
      ![4 - α 0, 3 * α 0 - α 1 - 6, -3 * α 0 + 2 * α 1 - α 2 + 4, α 0 - α 1 + α 2 - α 3 - 1] := by
  rfl

@[simp, grind =]
theorem car4ToAr4_zero (α : Fin 4 → ℝ) : car4ToAr4 α 0 = 4 - α 0 := by rfl

@[simp, grind =]
theorem car4ToAr4_one (α : Fin 4 → ℝ) : car4ToAr4 α 1 = 3 * α 0 - α 1 - 6 := by rfl

@[simp, grind =]
theorem car4ToAr4_two (α : Fin 4 → ℝ) : car4ToAr4 α 2 = -3 * α 0 + 2 * α 1 - α 2 + 4 := by rfl

@[simp, grind =]
theorem car4ToAr4_three (α : Fin 4 → ℝ) : car4ToAr4 α 3 = α 0 - α 1 + α 2 - α 3 - 1 := by rfl

@[simp]
theorem ar4ToCar4_car4ToAr4 (α : Fin 4 → ℝ) : ar4ToCar4 (car4ToAr4 α) = α := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem car4ToAr4_ar4ToCar4 (β : Fin 4 → ℝ) : car4ToAr4 (ar4ToCar4 β) = β := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Equivalence `Fin 4 → ℝ ≃ Fin 4 → ℝ` between AR(4) parameters `β` and CAR(4) parameters `α`. -/
def ar4ToCar4Equiv : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) where
  toFun := ar4ToCar4
  invFun := car4ToAr4
  left_inv := car4ToAr4_ar4ToCar4
  right_inv := ar4ToCar4_car4ToAr4

@[simp, grind =]
theorem ar4ToCar4Equiv_apply (β : Fin 4 → ℝ) : ar4ToCar4Equiv β = ar4ToCar4 β := by rfl

@[simp, grind =]
theorem ar4ToCar4Equiv_symm_apply (α : Fin 4 → ℝ) : ar4ToCar4Equiv.symm α = car4ToAr4 α := by
  rfl

/-- One-dimensional Ornstein–Uhlenbeck half-life `ln(2) / α`. -/
def ouHalfLife (α : ℝ) : ℝ :=
  Real.log 2 / α

theorem ouHalfLife_def : ouHalfLife = fun α ↦ Real.log 2 / α := by rfl

@[simp, grind =]
theorem ouHalfLife_apply (α : ℝ) : ouHalfLife α = Real.log 2 / α := by rfl

/-- State-dependent CAR(`p`) half-life functional `e₁ᵀ (exp(u A) - (1/2) I) x`. -/
def carHalfLifeFunctional {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (u : ℝ) : ℝ :=
  dotProduct (carUnitFirst p)
    ((NormedSpace.exp (u • A) - (1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec x)

theorem carHalfLifeFunctional_def {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (u : ℝ) :
    carHalfLifeFunctional A x u =
      dotProduct (carUnitFirst p)
        ((NormedSpace.exp (u • A) - (1 / 2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec x) := by
  rfl

@[simp, grind =]
theorem carHalfLifeFunctional_apply {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (u : ℝ) :
    carHalfLifeFunctional A x u =
      (NormedSpace.exp (u • A) *ᵥ x) 0 - (1 / 2 : ℝ) * x 0 := by
  rw [carHalfLifeFunctional_def, carUnitFirst_def, single_dotProduct, one_mul,
    Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul]

end CarArDefinitions

/-! ### 3. Section 3: Seasonality, Empirical Tables, Local Variance & Volatility Blend -/

section SeasonalityAndVolatility

/-- Volatility-scaled residual `ε(t, ω) = e(t, ω) / σ(t, ω)`. -/
def scaledResidual {Ω : Type*} (σ e : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  e t ω / σ t ω

theorem scaledResidual_def {Ω : Type*} (σ e : ℝ → Ω → ℝ) :
    scaledResidual σ e = fun t ω ↦ e t ω / σ t ω := by rfl

@[simp, grind =]
theorem scaledResidual_apply {Ω : Type*} (σ e : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    scaledResidual σ e t ω = e t ω / σ t ω := by rfl

/-- Seasonality function `Λ(t) = c₀ + c₁ t + ∑_{k=1}^n (cCos k cos(kπt/365) + cSin k sin(kπt/365))`
using 0-indexed `k : Fin n` representing `k + 1`. -/
def seasonalityFunc {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) (t : ℝ) : ℝ :=
  c₀ + c₁ * t + ∑ k : Fin n,
    (cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365) +
      cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365))

theorem seasonalityFunc_def {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) :
    seasonalityFunc c₀ c₁ cCos cSin = fun t ↦
      c₀ + c₁ * t + ∑ k : Fin n,
        (cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365) +
          cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365)) := by rfl

@[simp, grind =]
theorem seasonalityFunc_apply {n : ℕ} (c₀ c₁ : ℝ) (cCos cSin : Fin n → ℝ) (t : ℝ) :
    seasonalityFunc c₀ c₁ cCos cSin t =
      c₀ + c₁ * t + ∑ k : Fin n,
        (cCos k * Real.cos (((k.val : ℝ) + 1) * Real.pi * t / 365) +
          cSin k * Real.sin (((k.val : ℝ) + 1) * Real.pi * t / 365)) := by rfl

/-- Table 2 intercept `c₀ = 226.15` (K). -/
def table2C0 : ℝ := 22615 / 100

theorem table2C0_def : table2C0 = (22615 / 100 : ℝ) := by rfl

/-- Table 2 linear cooling trend `c₁ = -0.000072` (K/day). -/
def table2C1 : ℝ := -72 / 1000000

theorem table2C1_def : table2C1 = (-72 / 1000000 : ℝ) := by rfl

/-- Table 2 cosine coefficients `c₂, c₄, ..., c₂₀`. -/
def table2Cos : Fin 10 → ℝ :=
  ![-5 / 100, -1209 / 100, 23 / 100, 188 / 100, 33 / 100,
    16 / 100, 13 / 100, -9 / 100, -15 / 100, -1 / 100]

theorem table2Cos_def :
    table2Cos =
      ![(-5 / 100 : ℝ), -1209 / 100, 23 / 100, 188 / 100, 33 / 100,
        16 / 100, 13 / 100, -9 / 100, -15 / 100, -1 / 100] := by rfl

/-- Table 2 sine coefficients `c₃, c₅, ..., c₂₁`. -/
def table2Sin : Fin 10 → ℝ :=
  ![-11 / 100, 163 / 100, -23 / 100, 281 / 100, -4 / 100,
    154 / 100, 14 / 100, 45 / 100, 5 / 100, 11 / 100]

theorem table2Sin_def :
    table2Sin =
      ![(-11 / 100 : ℝ), 163 / 100, -23 / 100, 281 / 100, -4 / 100,
        154 / 100, 14 / 100, 45 / 100, 5 / 100, 11 / 100] := by rfl

/-- Fitted 10-harmonic seasonality function `Λ(t)` from Table 2. -/
def table2Seasonality (t : ℝ) : ℝ :=
  seasonalityFunc table2C0 table2C1 table2Cos table2Sin t

theorem table2Seasonality_def :
    table2Seasonality = fun t ↦ seasonalityFunc table2C0 table2C1 table2Cos table2Sin t := by rfl

@[simp, grind =]
theorem table2Seasonality_apply (t : ℝ) :
    table2Seasonality t = seasonalityFunc table2C0 table2C1 table2Cos table2Sin t := by rfl

/-- Table 3 fitted AR(4) parameter vector `β = (1.55, -0.75, 0.28, -0.11)`. -/
def table3Ar4 : Fin 4 → ℝ :=
  ![155 / 100, -75 / 100, 28 / 100, -11 / 100]

theorem table3Ar4_def :
    table3Ar4 = ![(155 / 100 : ℝ), -75 / 100, 28 / 100, -11 / 100] := by rfl

@[simp, grind =]
theorem table3Ar4_apply (i : Fin 4) :
    table3Ar4 i = ![(155 / 100 : ℝ), -75 / 100, 28 / 100, -11 / 100] i := by rfl

/-- Table 3 CAR(4) parameter vector `α = (2.45, 2.10, 0.56, 0.03)`. -/
def table3Car4 : Fin 4 → ℝ :=
  ![245 / 100, 210 / 100, 56 / 100, 3 / 100]

theorem table3Car4_def :
    table3Car4 = ![(245 / 100 : ℝ), 210 / 100, 56 / 100, 3 / 100] := by rfl

@[simp, grind =]
theorem table3Car4_apply (i : Fin 4) :
    table3Car4 i = ![(245 / 100 : ℝ), 210 / 100, 56 / 100, 3 / 100] i := by rfl

/-- Sample mean-squared deviation `(1 / m) ∑ i, (x i - μ) ^ 2` for a finite window of size `m`. -/
def localVariance {m : ℕ} (x : Fin m → ℝ) (μ : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, (x i - μ) ^ 2

theorem localVariance_def {m : ℕ} (x : Fin m → ℝ) (μ : ℝ) :
    localVariance x μ = (1 / (m : ℝ)) * ∑ i : Fin m, (x i - μ) ^ 2 := by rfl

@[simp, grind =]
theorem localVariance_apply {m : ℕ} (x : Fin m → ℝ) (μ : ℝ) :
    localVariance x μ = (1 / (m : ℝ)) * ∑ i : Fin m, (x i - μ) ^ 2 := by rfl

/-- Symmetric window specialization `v(n)_k` of width `2 * n - 1` around index `k` in a
365-day daily variance sequence `V : Fin 365 → ℝ` (for `1 ≤ n` and `n - 1 ≤ k`, `k + n ≤ 365`),
taking `μ` as the window's empirical mean. -/
def localVarianceWindow (V : Fin 365 → ℝ) (n k : ℕ) : ℝ :=
  let w : Fin (2 * n - 1) → ℝ := fun i ↦
    V ⟨(k + i.val - (n - 1)) % 365, Nat.mod_lt _ (by decide)⟩
  let μ : ℝ := (1 / ((2 * n - 1 : ℕ) : ℝ)) * ∑ i : Fin (2 * n - 1), w i
  localVariance w μ

theorem localVarianceWindow_def (V : Fin 365 → ℝ) (n k : ℕ) :
    localVarianceWindow V n k =
      let w : Fin (2 * n - 1) → ℝ := fun i ↦
        V ⟨(k + i.val - (n - 1)) % 365, Nat.mod_lt _ (by decide)⟩
      localVariance w ((1 / ((2 * n - 1 : ℕ) : ℝ)) * ∑ i : Fin (2 * n - 1), w i) := by rfl

/-- Two-harmonic seasonal variance Fourier series
`w_f(t) = d₀ + ∑_{k=1}^2 (dCos k cos(f k π t / 365) + dSin k sin(f k π t / 365))`
(0-indexed `k : Fin 2` for `k + 1`). -/
def seasonalVarFourier (f d₀ : ℝ) (dCos dSin : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  d₀ + ∑ k : Fin 2,
    (dCos k * Real.cos (f * ((k.val : ℝ) + 1) * Real.pi * t / 365) +
      dSin k * Real.sin (f * ((k.val : ℝ) + 1) * Real.pi * t / 365))

theorem seasonalVarFourier_def (f d₀ : ℝ) (dCos dSin : Fin 2 → ℝ) :
    seasonalVarFourier f d₀ dCos dSin = fun t ↦
      d₀ + ∑ k : Fin 2,
        (dCos k * Real.cos (f * ((k.val : ℝ) + 1) * Real.pi * t / 365) +
          dSin k * Real.sin (f * ((k.val : ℝ) + 1) * Real.pi * t / 365)) := by rfl

@[simp, grind =]
theorem seasonalVarFourier_apply (f d₀ : ℝ) (dCos dSin : Fin 2 → ℝ) (t : ℝ) :
    seasonalVarFourier f d₀ dCos dSin t =
      d₀ + ∑ k : Fin 2,
        (dCos k * Real.cos (f * ((k.val : ℝ) + 1) * Real.pi * t / 365) +
          dSin k * Real.sin (f * ((k.val : ℝ) + 1) * Real.pi * t / 365)) := by rfl

/-- Table 4 winter/spring seasonal variance Fourier fit (`f = 0.44`). -/
def winterSpringVarFourier (t : ℝ) : ℝ :=
  seasonalVarFourier (44 / 100) (-50758 / 100)
    ![63329 / 100, -12482 / 100] ![26990 / 100, -13075 / 100] t

theorem winterSpringVarFourier_def :
    winterSpringVarFourier =
      seasonalVarFourier (44 / 100) (-50758 / 100)
        ![63329 / 100, -12482 / 100] ![26990 / 100, -13075 / 100] := by rfl

@[simp, grind =]
theorem winterSpringVarFourier_apply (t : ℝ) :
    winterSpringVarFourier t =
      seasonalVarFourier (44 / 100) (-50758 / 100)
        ![63329 / 100, -12482 / 100] ![26990 / 100, -13075 / 100] t := by rfl

/-- Table 4 summer seasonal variance Fourier fit (`f = 2.0`). -/
def summerVarFourier (t : ℝ) : ℝ :=
  seasonalVarFourier 2 (92 / 1000) ![107 / 1000, 34 / 1000] ![23 / 1000, 15 / 1000] t

theorem summerVarFourier_def :
    summerVarFourier =
      seasonalVarFourier 2 (92 / 1000) ![107 / 1000, 34 / 1000] ![23 / 1000, 15 / 1000] := by rfl

@[simp, grind =]
theorem summerVarFourier_apply (t : ℝ) :
    summerVarFourier t =
      seasonalVarFourier 2 (92 / 1000) ![107 / 1000, 34 / 1000] ![23 / 1000, 15 / 1000] t := by rfl

/-- Table 4 autumn/winter seasonal variance Fourier fit (`f = 0.44`). -/
def autumnWinterVarFourier (t : ℝ) : ℝ :=
  seasonalVarFourier (44 / 100) (1336 / 100)
    ![-26303 / 100, 9121 / 100] ![8600 / 100, 10250 / 100] t

theorem autumnWinterVarFourier_def :
    autumnWinterVarFourier =
      seasonalVarFourier (44 / 100) (1336 / 100)
        ![-26303 / 100, 9121 / 100] ![8600 / 100, 10250 / 100] := by rfl

@[simp, grind =]
theorem autumnWinterVarFourier_apply (t : ℝ) :
    autumnWinterVarFourier t =
      seasonalVarFourier (44 / 100) (1336 / 100)
        ![-26303 / 100, 9121 / 100] ![8600 / 100, 10250 / 100] t := by rfl

/-- Shifted and scaled logistic sigmoid `ω(x) = Real.sigmoid ((x - a) / b)`. -/
def shiftedSigmoid (a b x : ℝ) : ℝ :=
  Real.sigmoid ((x - a) / b)

theorem shiftedSigmoid_def (a b : ℝ) :
    shiftedSigmoid a b = fun x ↦ Real.sigmoid ((x - a) / b) := by rfl

@[simp, grind =]
theorem shiftedSigmoid_apply (a b x : ℝ) :
    shiftedSigmoid a b x = 1 / (1 + Real.exp (-((x - a) / b))) := by
  rw [shiftedSigmoid, Real.sigmoid_def, one_div]

/-- Smooth connective blend `ξ(x) = (1 - ω(x)) * f₁(x) + ω(x) * f₂(x)`. -/
def sigmoidBlend (a b : ℝ) (f₁ f₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - shiftedSigmoid a b x) * f₁ x + shiftedSigmoid a b x * f₂ x

theorem sigmoidBlend_def (a b : ℝ) (f₁ f₂ : ℝ → ℝ) :
    sigmoidBlend a b f₁ f₂ =
      fun x ↦ (1 - shiftedSigmoid a b x) * f₁ x + shiftedSigmoid a b x * f₂ x := by rfl

@[simp, grind =]
theorem sigmoidBlend_apply (a b : ℝ) (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    sigmoidBlend a b f₁ f₂ x =
      (1 - shiftedSigmoid a b x) * f₁ x + shiftedSigmoid a b x * f₂ x := by rfl

/-- Three-season smooth variance connector joining `f₁, f₂` at `(120, 2)` and then `f₃` at
`(304, 5)`. -/
def threeSeasonConnect (f₁ f₂ f₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sigmoidBlend 304 5 (sigmoidBlend 120 2 f₁ f₂) f₃ t

theorem threeSeasonConnect_def (f₁ f₂ f₃ : ℝ → ℝ) :
    threeSeasonConnect f₁ f₂ f₃ =
      fun t ↦ sigmoidBlend 304 5 (sigmoidBlend 120 2 f₁ f₂) f₃ t := by rfl

@[simp, grind =]
theorem threeSeasonConnect_apply (f₁ f₂ f₃ : ℝ → ℝ) (t : ℝ) :
    threeSeasonConnect f₁ f₂ f₃ t =
      sigmoidBlend 304 5 (sigmoidBlend 120 2 f₁ f₂) f₃ t := by rfl

end SeasonalityAndVolatility

/-! ### 4. Section 4: Variation Coefficient and 12-Month Calendar Step Mean Reversion -/

section MeanReversionDefinitions

/-- Distributional variation coefficient `Δ = √(Var[β; P]) / E[β; P]`. -/
def variationCoeff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : Ω → ℝ) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance β P) / ∫ ω, β ω ∂P

theorem variationCoeff_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : Ω → ℝ) :
    variationCoeff P β = Real.sqrt (ProbabilityTheory.variance β P) / ∫ ω, β ω ∂P := by rfl

@[simp, grind =]
theorem variationCoeff_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (β : Ω → ℝ) :
    variationCoeff P β = Real.sqrt (ProbabilityTheory.variance β P) / ∫ ω, β ω ∂P := by rfl

/-- Empirical finite-sample mean `(1 / N) ∑ i, v i`. -/
def empiricalMean {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, v i

theorem empiricalMean_def {N : ℕ} (v : Fin N → ℝ) :
    empiricalMean v = (1 / (N : ℝ)) * ∑ i : Fin N, v i := by rfl

@[simp, grind =]
theorem empiricalMean_apply {N : ℕ} (v : Fin N → ℝ) :
    empiricalMean v = (1 / (N : ℝ)) * ∑ i : Fin N, v i := by rfl

/-- Empirical finite-sample variance `(1 / N) ∑ i, (v i - empiricalMean v) ^ 2`. -/
def empiricalVar {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (v i - empiricalMean v) ^ 2

theorem empiricalVar_def {N : ℕ} (v : Fin N → ℝ) :
    empiricalVar v = (1 / (N : ℝ)) * ∑ i : Fin N, (v i - empiricalMean v) ^ 2 := by rfl

@[simp, grind =]
theorem empiricalVar_apply {N : ℕ} (v : Fin N → ℝ) :
    empiricalVar v = (1 / (N : ℝ)) * ∑ i : Fin N, (v i - empiricalMean v) ^ 2 := by rfl

/-- Empirical finite-sample variation coefficient `√(empiricalVar v) / empiricalMean v`. -/
def empiricalVariationCoeff {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Real.sqrt (empiricalVar v) / empiricalMean v

theorem empiricalVariationCoeff_def {N : ℕ} (v : Fin N → ℝ) :
    empiricalVariationCoeff v = Real.sqrt (empiricalVar v) / empiricalMean v := by rfl

@[simp, grind =]
theorem empiricalVariationCoeff_apply {N : ℕ} (v : Fin N → ℝ) :
    empiricalVariationCoeff v = Real.sqrt (empiricalVar v) / empiricalMean v := by rfl

/-- Non-leap 365-day month lengths `[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]`. -/
def monthLengths : Fin 12 → ℕ :=
  ![31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

theorem monthLengths_def :
    monthLengths = ![31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31] := by rfl

/-- Start day index (`0..334`) of month `M` in the 365-day non-leap calendar. -/
def monthStartDay (M : Fin 12) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < M), monthLengths j

theorem monthStartDay_def (M : Fin 12) :
    monthStartDay M = ∑ j ∈ Finset.univ.filter (· < M), monthLengths j := by rfl

/-- Exclusive upper day bound (`31..365`) of month `M` in the 365-day non-leap calendar. -/
def monthEndDay (M : Fin 12) : ℕ :=
  monthStartDay M + monthLengths M

theorem monthEndDay_def (M : Fin 12) :
    monthEndDay M = monthStartDay M + monthLengths M := by rfl

theorem monthStartDay_zero : monthStartDay 0 = 0 := by decide

theorem monthEndDay_zero : monthEndDay 0 = 31 := by decide

theorem monthEndDay_last : monthEndDay 11 = 365 := by decide

theorem monthStartDay_succ (M : Fin 11) :
    monthStartDay M.succ = monthEndDay M.castSucc := by
  fin_cases M <;> decide

theorem monthStartDay_lt_monthEndDay (M : Fin 12) :
    monthStartDay M < monthEndDay M := by
  fin_cases M <;> decide

theorem monthEndDay_le_365 (M : Fin 12) : monthEndDay M ≤ 365 := by
  fin_cases M <;> decide

private def monthOfDayNat (d : ℕ) : Fin 12 :=
  if h : ∃ M : Fin 12, d % 365 < monthEndDay M then
    Fin.find (fun M : Fin 12 ↦ d % 365 < monthEndDay M) h
  else
    11

private lemma exists_monthEndDay_gt (d : ℕ) : ∃ M : Fin 12, d % 365 < monthEndDay M :=
  ⟨11, by rw [monthEndDay_last]; exact Nat.mod_lt d (by decide)⟩

/-- Periodic non-leap calendar month index `M ∈ Fin 12` for continuous time `t : ℝ`,
mapping `[monthStartDay M, monthEndDay M)` modulo `365` to `M`. -/
def monthOfTime (t : ℝ) : Fin 12 :=
  monthOfDayNat (Int.floor t % 365).toNat

theorem monthOfTime_periodic : Function.Periodic monthOfTime (365 : ℝ) := by
  intro t
  have hfl : Int.floor (t + (365 : ℝ)) = Int.floor t + 365 := by
    exact_mod_cast Int.floor_add_intCast t 365
  simp only [monthOfTime, hfl, Int.add_emod_right]

theorem monthOfTime_eq_of_mem_Ico {M : Fin 12} {t : ℝ}
    (hlo : (monthStartDay M : ℝ) ≤ t) (hhi : t < (monthEndDay M : ℝ)) :
    monthOfTime t = M := by
  have h0 : (0 : ℝ) ≤ t := le_trans (by exact_mod_cast Nat.zero_le _) hlo
  have ht365 : t < (365 : ℝ) := lt_of_lt_of_le hhi (by exact_mod_cast monthEndDay_le_365 M)
  have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr h0
  have hfl_lo : monthStartDay M ≤ (Int.floor t).toNat := by
    have h1 : ((monthStartDay M : ℤ) : ℝ) ≤ t := by exact_mod_cast hlo
    have h2 : (monthStartDay M : ℤ) ≤ Int.floor t := Int.le_floor.mpr h1
    omega
  have hfl_hi : (Int.floor t).toNat < monthEndDay M := by
    have h1 : Int.floor t < (monthEndDay M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
    omega
  have hfl_lt365 : (Int.floor t).toNat < 365 := lt_of_lt_of_le hfl_hi (monthEndDay_le_365 M)
  have hmod_eq : (Int.floor t % 365).toNat = (Int.floor t).toNat := by
    have hmod_int : Int.floor t % 365 = Int.floor t :=
      Int.emod_eq_of_lt hfl_nonneg (by omega)
    rw [hmod_int]
  have hmod_nat : (Int.floor t).toNat % 365 = (Int.floor t).toNat :=
    Nat.mod_eq_of_lt hfl_lt365
  rw [monthOfTime, hmod_eq]
  unfold monthOfDayNat
  rw [dite_eq_left (exists_monthEndDay_gt _)]
  rw [Fin.find_eq_iff]
  refine ⟨by rw [hmod_nat]; exact hfl_hi, fun j hj hlt ↦ ?_⟩
  rw [hmod_nat] at hlt
  have hend_le : monthEndDay j ≤ monthStartDay M := by
    clear hlo hhi h0 ht365 hfl_nonneg hfl_lo hfl_hi hfl_lt365 hmod_eq hmod_nat hlt
    exact (by decide : ∀ a b : Fin 12, a < b → monthEndDay a ≤ monthStartDay b) j M hj
  omega

/-- Monthly aggregated AR(4) mean `β_k^M` over the 40 annual fits `1979–2018`. -/
def monthlyMeanAr4 (βMonthly : Fin 12 → Fin 40 → Fin 4 → ℝ)
    (M : Fin 12) (k : Fin 4) : ℝ :=
  empiricalMean (fun y ↦ βMonthly M y k)

theorem monthlyMeanAr4_def (βMonthly : Fin 12 → Fin 40 → Fin 4 → ℝ) (M : Fin 12) (k : Fin 4) :
    monthlyMeanAr4 βMonthly M k = empiricalMean (fun y ↦ βMonthly M y k) := by rfl

@[simp, grind =]
theorem monthlyMeanAr4_apply (βMonthly : Fin 12 → Fin 40 → Fin 4 → ℝ) (M : Fin 12) (k : Fin 4) :
    monthlyMeanAr4 βMonthly M k = (1 / (40 : ℝ)) * ∑ y : Fin 40, βMonthly M y k := by
  rw [monthlyMeanAr4_def, empiricalMean_apply]
  norm_num

/-- 12-level piecewise-constant CAR(4) drift vector `α(t) = ar4ToCar4 (βMonth (monthOfTime t))`. -/
def monthlyStepCar4 (βMonth : Fin 12 → Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ar4ToCar4 (βMonth (monthOfTime t))

theorem monthlyStepCar4_def (βMonth : Fin 12 → Fin 4 → ℝ) :
    monthlyStepCar4 βMonth = fun t ↦ ar4ToCar4 (βMonth (monthOfTime t)) := by rfl

@[simp, grind =]
theorem monthlyStepCar4_apply (βMonth : Fin 12 → Fin 4 → ℝ) (t : ℝ) :
    monthlyStepCar4 βMonth t = ar4ToCar4 (βMonth (monthOfTime t)) := by rfl

theorem monthlyStepCar4_periodic (βMonth : Fin 12 → Fin 4 → ℝ) :
    Function.Periodic (monthlyStepCar4 βMonth) (365 : ℝ) := by
  intro t
  simp [monthOfTime_periodic t]

/-- 12-level piecewise-constant `4 × 4` CAR(4) speed-of-mean-reversion matrix `A(t)`. -/
def monthlyStepCar4Matrix (βMonth : Fin 12 → Fin 4 → ℝ) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  carMatrix (monthlyStepCar4 βMonth t)

theorem monthlyStepCar4Matrix_def (βMonth : Fin 12 → Fin 4 → ℝ) :
    monthlyStepCar4Matrix βMonth = fun t ↦ carMatrix (monthlyStepCar4 βMonth t) := by rfl

@[simp, grind =]
theorem monthlyStepCar4Matrix_apply (βMonth : Fin 12 → Fin 4 → ℝ) (t : ℝ) :
    monthlyStepCar4Matrix βMonth t = carMatrix (monthlyStepCar4 βMonth t) := by rfl

theorem monthlyStepCar4Matrix_periodic (βMonth : Fin 12 → Fin 4 → ℝ) :
    Function.Periodic (monthlyStepCar4Matrix βMonth) (365 : ℝ) := by
  intro t
  simp [monthOfTime_periodic t]

end MeanReversionDefinitions

end Papers.arxiv_2107_00825
