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

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Probability.LevyProcess.LinearLevyOU
public import Papers.arxiv_2107_00825.Defs

import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# CAR(`p`), CARMA(`p, q`), AR(`p`), Euler Connection, and Half-Life Theory

Formalization of the stochastic temperature decomposition, continuous-time autoregressive
(CAR / CARMA) companion dynamics, discrete-time AR(`p`) lag-filter representation, the exact
AR(4)–CAR(4) forward-Euler state-space correspondence, and mean-reversion half-life theory from
*Stochastic modeling of stratospheric temperature* (`arXiv:2107.00825v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Temperature decomposition**: measurability, integrability, and expectation linearity of
  `stratosphericTemp` and `deseasonalizedTemp`.
* **Componentwise CAR/CARMA companion dynamics**: explicit coordinate action of `carMatrix`,
  componentwise equivalence of the multidimensional linear Lévy-driven OU equation, constant-drift
  variation-of-constants existence/uniqueness, and `C¹`-volatility scalar Lévy specialization.
* **Discrete AR(`p`) lag filter**: identification of `arResidual` with `polyLagFilter (arLagPoly β)`
  and equivalence with `IsARProcess`.
* **AR(4)–CAR(4) Euler connection**: forward-difference state vector `eulerState4`, exact step
  equivalence with `IsARProcess`, shifted characteristic polynomial identity, and quartic trace and
  determinant formulas.
* **Half-life formulas**: positivity, exact half-decay characterization, uniqueness, and strict
  antitonicity of `ouHalfLife`; exact reduction of `carHalfLifeFunctional` in dimension one to
  `ouHalfLife`; Hurwitz-stable asymptotic limit and IVT existence of a positive state-dependent
  half-life; and a concrete witness on `table3Ar4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_00825

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Temperature Decomposition: Measurability, Integrability, and Expectation -/

section TemperatureDecompositionTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Adding a deterministic seasonality function preserves measurability. -/
theorem measurable_stratosphericTemp {Λ : ℝ → ℝ} {Y : ℝ → Ω → ℝ} {t : ℝ}
    (hY : Measurable (Y t)) : Measurable (stratosphericTemp Λ Y t) := by
  have hfun : stratosphericTemp Λ Y t = fun ω ↦ Λ t + Y t ω :=
    funext (stratosphericTemp_apply Λ Y t)
  rw [hfun]
  exact measurable_const.add hY

/-- Subtracting a deterministic seasonality function preserves measurability. -/
theorem measurable_deseasonalizedTemp {Λ : ℝ → ℝ} {S : ℝ → Ω → ℝ} {t : ℝ}
    (hS : Measurable (S t)) : Measurable (deseasonalizedTemp Λ S t) := by
  have hfun : deseasonalizedTemp Λ S t = fun ω ↦ S t ω - Λ t :=
    funext (deseasonalizedTemp_apply Λ S t)
  rw [hfun]
  exact hS.sub measurable_const

/-- On a finite measure space, `stratosphericTemp Λ Y t` is integrable iff `Y t` is integrable. -/
theorem integrable_stratosphericTemp_iff {P : Measure Ω} [IsFiniteMeasure P]
    (Λ : ℝ → ℝ) (Y : ℝ → Ω → ℝ) (t : ℝ) :
    Integrable (stratosphericTemp Λ Y t) P ↔ Integrable (Y t) P := by
  constructor
  · intro hS
    have h := hS.sub (integrable_const (Λ t))
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [stratosphericTemp_apply]
  · intro hY
    have hfun : stratosphericTemp Λ Y t = fun ω ↦ Λ t + Y t ω :=
      funext (stratosphericTemp_apply Λ Y t)
    rw [hfun]
    exact (integrable_const (Λ t)).add hY

/-- On a finite measure space, `deseasonalizedTemp Λ S t` is integrable iff `S t` is integrable. -/
theorem integrable_deseasonalizedTemp_iff {P : Measure Ω} [IsFiniteMeasure P]
    (Λ : ℝ → ℝ) (S : ℝ → Ω → ℝ) (t : ℝ) :
    Integrable (deseasonalizedTemp Λ S t) P ↔ Integrable (S t) P := by
  constructor
  · intro hY
    have h := hY.add (integrable_const (Λ t))
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [deseasonalizedTemp_apply]
  · intro hS
    have hfun : deseasonalizedTemp Λ S t = fun ω ↦ S t ω - Λ t :=
      funext (deseasonalizedTemp_apply Λ S t)
    rw [hfun]
    exact hS.sub (integrable_const (Λ t))

/-- Expectation linearity for the additive stratospheric temperature decomposition. -/
theorem integral_stratosphericTemp {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : ℝ → ℝ} {Y : ℝ → Ω → ℝ} {t : ℝ} (hY : Integrable (Y t) P) :
    ∫ ω, stratosphericTemp Λ Y t ω ∂P = Λ t + ∫ ω, Y t ω ∂P := by
  have hc : Integrable (fun _ : Ω ↦ Λ t) P := integrable_const (Λ t)
  simp only [stratosphericTemp_apply]
  calc
    ∫ ω, (Λ t + Y t ω) ∂P
        = (∫ _ : Ω, Λ t ∂P) + ∫ ω, Y t ω ∂P := integral_add hc hY
    _ = Λ t + ∫ ω, Y t ω ∂P := by simp

/-- Expectation of the deseasonalized temperature equals `E[S(t)] - Λ(t)`. -/
theorem integral_deseasonalizedTemp {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : ℝ → ℝ} {S : ℝ → Ω → ℝ} {t : ℝ} (hS : Integrable (S t) P) :
    ∫ ω, deseasonalizedTemp Λ S t ω ∂P = (∫ ω, S t ω ∂P) - Λ t := by
  have hc : Integrable (fun _ : Ω ↦ Λ t) P := integrable_const (Λ t)
  simp only [deseasonalizedTemp_apply]
  calc
    ∫ ω, (S t ω - Λ t) ∂P
        = (∫ ω, S t ω ∂P) - ∫ _ : Ω, Λ t ∂P := integral_sub hS hc
    _ = (∫ ω, S t ω ∂P) - Λ t := by simp

/-- If the deseasonalized temperature has mean zero, then `E[S(t)] = Λ(t)`. -/
theorem integral_stratosphericTemp_of_mean_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : ℝ → ℝ} {Y : ℝ → Ω → ℝ} {t : ℝ} (hY : Integrable (Y t) P)
    (hmean : ∫ ω, Y t ω ∂P = 0) :
    ∫ ω, stratosphericTemp Λ Y t ω ∂P = Λ t := by
  rw [integral_stratosphericTemp hY, hmean, add_zero]

end TemperatureDecompositionTheory

/-! ### 2. Componentwise CARMA/CAR Companion Dynamics and Variation of Constants -/

section CarCompanionDynamics

/-- Upper rows (`i + 1 < p`) of `carMatrix α` shift the state vector by one coordinate. -/
theorem carMatrix_mulVec_apply_lt {p : ℕ} (α : Fin p → ℝ) (x : Fin p → ℝ)
    {i : Fin p} (hi : i.val + 1 < p) :
    (carMatrix α *ᵥ x) i = x ⟨i.val + 1, hi⟩ := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
  · simp [carMatrix_apply]
  · intro j _ hj
    have hne : i.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    rw [carMatrix_apply_of_val_succ_lt α hi hne, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Bottom row of `carMatrix α` forms the negated reversed linear combination of coordinates. -/
theorem carMatrix_mulVec_apply_last {m : ℕ} (α : Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ) :
    (carMatrix α *ᵥ x) (Fin.last m) = -∑ j : Fin (m + 1), α (Fin.rev j) * x j := by
  simp only [Matrix.mulVec, dotProduct, carMatrix_apply_last, neg_mul, Finset.sum_neg_distrib]

/-- Explicit four-dimensional companion drift `carMatrix α *ᵥ x`. -/
theorem carMatrix_fin_four_mulVec (α x : Fin 4 → ℝ) :
    carMatrix α *ᵥ x =
      ![x 1, x 2, x 3, -α 3 * x 0 - α 2 * x 1 - α 1 * x 2 - α 0 * x 3] := by
  ext i
  fin_cases i
  · simpa using carMatrix_mulVec_apply_lt α x (i := 0) (by decide)
  · simpa using carMatrix_mulVec_apply_lt α x (i := 1) (by decide)
  · simpa using carMatrix_mulVec_apply_lt α x (i := 2) (by decide)
  · change (carMatrix α *ᵥ x) (Fin.last 3) =
      -α 3 * x 0 - α 2 * x 1 - α 1 * x 2 - α 0 * x 3
    rw [carMatrix_mulVec_apply_last, Fin.sum_univ_four]
    have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
    have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
    have hr2 : Fin.rev (2 : Fin 4) = 1 := rfl
    have hr3 : Fin.rev (3 : Fin 4) = 0 := rfl
    rw [hr0, hr1, hr2, hr3]
    ring

private lemma intervalIntegral_apply {p : ℕ} {f : ℝ → Fin p → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin p) :
    (∫ s in a..b, f s) i = ∫ s in a..b, f s i := by
  simpa using (ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i) hf).symm

/-- Coordinate-by-coordinate equivalence of the vector CAR(`m + 1`) integral equation with its
component system. -/
theorem isLinearLevyOUSol_car_iff_components {m : ℕ} (α : Fin (m + 1) → ℝ)
    (Z : ℝ → Fin (m + 1) → ℝ) (x₀ : Fin (m + 1) → ℝ) (t₀ : ℝ)
    {X : ℝ → Fin (m + 1) → ℝ}
    (hXint : ∀ t, IntervalIntegrable (fun s ↦ carMatrix α *ᵥ X s) volume t₀ t) :
    IsLinearLevyOUSol (fun _ ↦ carMatrix α) Z x₀ t₀ X ↔
      (∀ t (i : Fin m),
        X t i.castSucc =
          x₀ i.castSucc + (∫ s in t₀..t, X s i.succ) +
            (Z t i.castSucc - Z t₀ i.castSucc)) ∧
      (∀ t,
        X t (Fin.last m) =
          x₀ (Fin.last m) -
            (∫ s in t₀..t, ∑ j : Fin (m + 1), α (Fin.rev j) * X s j) +
            (Z t (Fin.last m) - Z t₀ (Fin.last m))) := by
  rw [isLinearLevyOUSol_def]
  constructor
  · intro h
    refine ⟨fun t i ↦ ?_, fun t ↦ ?_⟩
    · have hti := congrFun (h t) i.castSucc
      simp only [Pi.add_apply, Pi.sub_apply] at hti
      rw [intervalIntegral_apply (hXint t) i.castSucc] at hti
      have hcoord : (fun s ↦ (carMatrix α *ᵥ X s) i.castSucc) = fun s ↦ X s i.succ := by
        ext s
        have hlt := carMatrix_mulVec_apply_lt α (X s) (i := i.castSucc) (Nat.succ_lt_succ i.isLt)
        rwa [show (⟨i.castSucc.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = i.succ from
          Fin.ext rfl] at hlt
      rwa [hcoord] at hti
    · have htl := congrFun (h t) (Fin.last m)
      simp only [Pi.add_apply, Pi.sub_apply] at htl
      rw [intervalIntegral_apply (hXint t) (Fin.last m)] at htl
      have hcoord :
          (fun s ↦ (carMatrix α *ᵥ X s) (Fin.last m)) =
            fun s ↦ -(∑ j : Fin (m + 1), α (Fin.rev j) * X s j) := by
        ext s
        exact carMatrix_mulVec_apply_last α (X s)
      rw [hcoord, intervalIntegral.integral_neg] at htl
      linarith
  · rintro ⟨hupper, hlast⟩ t
    ext k
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [intervalIntegral_apply (hXint t) k]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hcoord :
          (fun s ↦ (carMatrix α *ᵥ X s) (Fin.last m)) =
            fun s ↦ -(∑ j : Fin (m + 1), α (Fin.rev j) * X s j) := by
        ext s
        exact carMatrix_mulVec_apply_last α (X s)
      rw [hcoord, intervalIntegral.integral_neg]
      linarith [hlast t]
    · have hcoord : (fun s ↦ (carMatrix α *ᵥ X s) i.castSucc) = fun s ↦ X s i.succ := by
        ext s
        have hlt := carMatrix_mulVec_apply_lt α (X s) (i := i.castSucc) (Nat.succ_lt_succ i.isLt)
        rwa [show (⟨i.castSucc.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = i.succ from
          Fin.ext rfl] at hlt
      rw [hcoord]
      exact hupper t i

private lemma itoLevyC1Integral_carUnitLast_castSucc {m : ℕ} (σ L : ℝ → ℝ) (t₀ t : ℝ)
    (i : Fin m) :
    itoLevyC1Integral (fun u ↦ σ u • carUnitLast (m + 1)) L t₀ t i.castSucc = 0 := by
  have hne : (i : ℕ) ≠ m := ne_of_lt i.isLt
  have hzero : (fun u ↦ (σ u • carUnitLast (m + 1)) i.castSucc) = 0 := by
    ext u
    simp [carUnitLast_apply, hne]
  have hderiv :
      ∀ s, deriv (fun u ↦ σ u • carUnitLast (m + 1)) s i.castSucc = 0 := by
    intro s
    have hcomp :
        HasDerivAt (fun u ↦ (σ u • carUnitLast (m + 1)) i.castSucc) 0 s := by
      rw [hzero]
      exact hasDerivAt_const s (0 : ℝ)
    by_cases hd : DifferentiableAt ℝ (fun u ↦ σ u • carUnitLast (m + 1)) s
    · have hproj := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (m + 1) ↦ ℝ) i.castSucc).hasFDerivAt.comp_hasDerivAt s
        hd.hasDerivAt
      exact hproj.unique hcomp
    · simp [deriv_zero_of_not_differentiableAt hd]
  rw [itoLevyC1Integral_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, carUnitLast_apply, Nat.add_sub_cancel,
    Fin.val_castSucc, hne, ↓reduceIte, mul_zero]
  by_cases hint : IntervalIntegrable
      (fun s ↦ L s • deriv (fun u ↦ σ u • carUnitLast (m + 1)) s) volume t₀ t
  · rw [intervalIntegral_apply hint i.castSucc]
    simp [hderiv]
  · rw [intervalIntegral.integral_undef hint]
    simp

/-- For a noise driver along `carUnitLast`, the first `m` coordinates of the CAR(`m + 1`) system
are purely deterministic integrals `X_i(t) = x₀_i + ∫_{t₀}^t X_{i+1}(s) ds`. -/
theorem isLinearLevyOUSol_car_unitLast_iff_components {m : ℕ} (α : Fin (m + 1) → ℝ)
    (σ L : ℝ → ℝ) (x₀ : Fin (m + 1) → ℝ) (t₀ : ℝ) {X : ℝ → Fin (m + 1) → ℝ}
    (hXint : ∀ t, IntervalIntegrable (fun s ↦ carMatrix α *ᵥ X s) volume t₀ t) :
    IsLinearLevyOUSol (fun _ ↦ carMatrix α)
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitLast (m + 1)) L t₀ s) x₀ t₀ X ↔
      (∀ t (i : Fin m),
        X t i.castSucc = x₀ i.castSucc + ∫ s in t₀..t, X s i.succ) ∧
      (∀ t,
        X t (Fin.last m) =
          x₀ (Fin.last m) -
            (∫ s in t₀..t, ∑ j : Fin (m + 1), α (Fin.rev j) * X s j) +
            itoLevyC1Integral (fun u ↦ σ u • carUnitLast (m + 1)) L t₀ t (Fin.last m)) := by
  rw [isLinearLevyOUSol_car_iff_components α _ x₀ t₀ hXint]
  simp only [itoLevyC1Integral_carUnitLast_castSucc, itoLevyC1Integral_self, Pi.zero_apply,
    sub_zero, add_zero]

/-- Existence of the constant-coefficient CAR(`p`) variation-of-constants solution. -/
theorem isLinearLevyOUSol_car_const {p : ℕ} (α : Fin p → ℝ) {Z : ℝ → Fin p → ℝ}
    (hZ : ∀ a b, IntervalIntegrable Z volume a b) (x₀ : Fin p → ℝ) (t₀ : ℝ) :
    IsLinearLevyOUSol (fun _ ↦ carMatrix α) Z x₀ t₀
      (linearLevyOUSol (fun _ ↦ carMatrix α) Z x₀ t₀) :=
  isLinearLevyOUSol_linearLevyOUSol continuous_const hZ x₀ t₀

/-- Existence and uniqueness characterization of constant-coefficient CAR(`p`) solutions. -/
theorem isLinearLevyOUSol_car_const_iff {p : ℕ} (α : Fin p → ℝ) {Z : ℝ → Fin p → ℝ}
    (hZ : ∀ a b, IntervalIntegrable Z volume a b) {x₀ : Fin p → ℝ} {t₀ : ℝ}
    {X : ℝ → Fin p → ℝ} (hXint : ∀ a b, IntervalIntegrable X volume a b) :
    IsLinearLevyOUSol (fun _ ↦ carMatrix α) Z x₀ t₀ X ↔
      X = linearLevyOUSol (fun _ ↦ carMatrix α) Z x₀ t₀ :=
  isLinearLevyOUSol_iff_eq_linearLevyOUSol continuous_const hZ hXint

/-- Constant-coefficient CAR(`p`) state variation-of-constants formula for `C¹` volatility and a
scalar Lévy driver along `carUnitLast p`. -/
theorem carState_sol_const_of_itoLevyC1Integral {p : ℕ} [NeZero p] (α : Fin p → ℝ)
    {σ : ℝ → ℝ} {t s : ℝ} (hσ : ContDiffOn ℝ 1 σ (Set.uIcc t s))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume t s) (x : Fin p → ℝ) :
    linearLevyOUSol (fun _ ↦ carMatrix α)
        (fun r ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitLast p) L t r) x t s =
      NormedSpace.exp ((s - t) • carMatrix α) *ᵥ x +
        itoLevyC1Integral
          (fun u ↦ NormedSpace.exp ((s - u) • carMatrix α) *ᵥ (σ u • carUnitLast p)) L t s :=
  linearLevyOUSol_const_of_itoLevyC1Integral (carMatrix α) hσ (carUnitLast p) hL x

/-- Scalar CAR(`p`) output `Y(s) = X_0(s)` for the constant-coefficient `C¹`-volatility solution. -/
theorem carProcess_sol_const_of_itoLevyC1Integral {p : ℕ} [NeZero p] (α : Fin p → ℝ)
    {σ : ℝ → ℝ} {t s : ℝ} (hσ : ContDiffOn ℝ 1 σ (Set.uIcc t s))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume t s) (x : Fin p → ℝ) :
    linearLevyOUSol (fun _ ↦ carMatrix α)
        (fun r ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitLast p) L t r) x t s 0 =
      (NormedSpace.exp ((s - t) • carMatrix α) *ᵥ x) 0 +
        (itoLevyC1Integral
          (fun u ↦ NormedSpace.exp ((s - u) • carMatrix α) *ᵥ (σ u • carUnitLast p)) L t s) 0 := by
  have h := congrFun (carState_sol_const_of_itoLevyC1Integral α hσ hL x) 0
  simpa only [Pi.add_apply] using h

/-- Linearity of the CARMA(`p, q`) output `Y(s) = b ⬝ᵥ X(s)` under constant companion drift. -/
theorem carmaProcess_sol_const {p : ℕ} (α b : Fin p → ℝ) (Z : ℝ → Fin p → ℝ)
    (x : Fin p → ℝ) (t s : ℝ) :
    dotProduct b (linearLevyOUSol (fun _ ↦ carMatrix α) Z x t s) =
      dotProduct b (NormedSpace.exp ((s - t) • carMatrix α) *ᵥ x) +
        dotProduct b (NormedSpace.exp ((s - t) • carMatrix α) *ᵥ
          matrixC1StieltjesIntegral
            (fun u ↦ NormedSpace.exp ((t - u) • carMatrix α)) Z t s) := by
  rw [linearLevyOUSol_const, dotProduct_add]

/-- CARMA(`p, q`) output formula for `C¹` volatility and scalar Lévy driver along `carUnitLast`. -/
theorem carmaProcess_sol_const_of_itoLevyC1Integral {p : ℕ} [NeZero p] (α b : Fin p → ℝ)
    {σ : ℝ → ℝ} {t s : ℝ} (hσ : ContDiffOn ℝ 1 σ (Set.uIcc t s))
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume t s) (x : Fin p → ℝ) :
    dotProduct b (linearLevyOUSol (fun _ ↦ carMatrix α)
        (fun r ↦ itoLevyC1Integral (fun u ↦ σ u • carUnitLast p) L t r) x t s) =
      dotProduct b (NormedSpace.exp ((s - t) • carMatrix α) *ᵥ x) +
        dotProduct b (itoLevyC1Integral
          (fun u ↦ NormedSpace.exp ((s - u) • carMatrix α) *ᵥ (σ u • carUnitLast p)) L t s) := by
  rw [carState_sol_const_of_itoLevyC1Integral α hσ hL x, dotProduct_add]

/-- Setting `b = carUnitFirst p` in the CARMA(`p, q`) output recovers the CAR(`p`) output `X_0`. -/
theorem carmaProcess_sol_const_carUnitFirst {p : ℕ} [NeZero p] {Ω : Type*}
    (α : Fin p → ℝ) (Z : Ω → ℝ → Fin p → ℝ) (x : Ω → Fin p → ℝ) (t₀ : ℝ) :
    carmaProcess (carUnitFirst p)
        (fun s ω ↦ linearLevyOUSol (fun _ ↦ carMatrix α) (Z ω) (x ω) t₀ s) =
      carProcess (fun s ω ↦ linearLevyOUSol (fun _ ↦ carMatrix α) (Z ω) (x ω) t₀ s) :=
  carmaProcess_carUnitFirst _

end CarCompanionDynamics

/-! ### 3. Discrete AR(`p`) and Polynomial Lag Filter Connection -/

section DiscreteARLagFilter

private lemma polyLagFilter_finset_sum {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial ℝ) (X : ℤ → ℝ) (t : ℤ) :
    polyLagFilter (∑ i ∈ s, P i) X t = ∑ i ∈ s, polyLagFilter (P i) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyLagFilter_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, polyLagFilter_add, ih, Finset.sum_insert ha]

/-- Applying the AR(`p`) lag polynomial `arLagPoly β` reproduces the exact AR(`p`) residual. -/
theorem polyLagFilter_arLagPoly_eq_arResidual {p : ℕ} (β : Fin p → ℝ) (X : ℤ → ℝ) (t : ℤ) :
    polyLagFilter (arLagPoly β) X t = arResidual β X t := by
  rw [arLagPoly_def, polyLagFilter_sub, polyLagFilter_one, polyLagFilter_finset_sum,
    arResidual_apply, arPredictor_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, polyLagFilter_monomial, smul_eq_mul]
  norm_cast

/-- Equivalence between `IsARProcess β X e` and the lag-polynomial equation
`polyLagFilter (arLagPoly β) X t = e t`. -/
theorem isARProcess_iff_polyLagFilter {p : ℕ} (β : Fin p → ℝ) (X e : ℤ → ℝ) :
    IsARProcess β X e ↔ ∀ t : ℤ, polyLagFilter (arLagPoly β) X t = e t := by
  rw [isARProcess_iff_arResidual]
  simp only [polyLagFilter_arLagPoly_eq_arResidual, eq_comm]

/-- Pointwise stochastic version of `isARProcess_iff_polyLagFilter`. -/
theorem isStochasticARProcess_iff_polyLagFilter {p : ℕ} {Ω : Type*} (β : Fin p → ℝ)
    (X e : ℤ → Ω → ℝ) :
    IsStochasticARProcess β X e ↔
      ∀ ω t, polyLagFilter (arLagPoly β) X t ω = e t ω := by
  rw [isStochasticARProcess_def]
  simp only [isARProcess_iff_polyLagFilter, polyLagFilter_fun_apply]

end DiscreteARLagFilter

/-! ### 4. AR(4)–CAR(4) Forward-Euler State-Space Correspondence and Spectral Identities -/

section Ar4Car4EulerConnection

/-- Forward-difference state vector `[X(t), ΔX(t), Δ²X(t), Δ³X(t)]` for the unit-step Euler
discretization of a CAR(4) companion system. -/
def eulerState4 (X : ℤ → ℝ) (t : ℤ) : Fin 4 → ℝ :=
  ![X t,
    X (t + 1) - X t,
    X (t + 2) - 2 * X (t + 1) + X t,
    X (t + 3) - 3 * X (t + 2) + 3 * X (t + 1) - X t]

theorem eulerState4_def (X : ℤ → ℝ) :
    eulerState4 X = fun t ↦
      ![X t,
        X (t + 1) - X t,
        X (t + 2) - 2 * X (t + 1) + X t,
        X (t + 3) - 3 * X (t + 2) + 3 * X (t + 1) - X t] := by rfl

@[simp, grind =]
theorem eulerState4_zero (X : ℤ → ℝ) (t : ℤ) : eulerState4 X t 0 = X t := by rfl

@[simp, grind =]
theorem eulerState4_one (X : ℤ → ℝ) (t : ℤ) : eulerState4 X t 1 = X (t + 1) - X t := by rfl

@[simp, grind =]
theorem eulerState4_two (X : ℤ → ℝ) (t : ℤ) :
    eulerState4 X t 2 = X (t + 2) - 2 * X (t + 1) + X t := by rfl

@[simp, grind =]
theorem eulerState4_three (X : ℤ → ℝ) (t : ℤ) :
    eulerState4 X t 3 = X (t + 3) - 3 * X (t + 2) + 3 * X (t + 1) - X t := by rfl

private lemma arPredictor_fin_four (β : Fin 4 → ℝ) (X : ℤ → ℝ) (t : ℤ) :
    arPredictor β X t =
      β 0 * X (t - 1) + β 1 * X (t - 2) + β 2 * X (t - 3) + β 3 * X (t - 4) := by
  rw [arPredictor_apply, Fin.sum_univ_four]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_one, Nat.cast_one, Fin.val_two,
    Nat.cast_ofNat]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hv3]
  norm_num

private lemma eulerState4_step_at_iff (α : Fin 4 → ℝ) (X e : ℤ → ℝ) (t : ℤ) :
    eulerState4 X (t + 1) = (1 + carMatrix α) *ᵥ eulerState4 X t + e (t + 4) • carUnitFour ↔
      X (t + 4) = arPredictor (car4ToAr4 α) X (t + 4) + e (t + 4) := by
  have hmv :
      (1 + carMatrix α) *ᵥ eulerState4 X t =
        eulerState4 X t + carMatrix α *ᵥ eulerState4 X t := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hmv, carMatrix_fin_four_mulVec, arPredictor_fin_four]
  have h1 : t + 4 - 1 = t + 3 := by ring
  have h2 : t + 4 - 2 = t + 2 := by ring
  have h3 : t + 4 - 3 = t + 1 := by ring
  have h4 : t + 4 - 4 = t := by ring
  have h11 : t + 1 + 1 = t + 2 := by ring
  have h12 : t + 1 + 2 = t + 3 := by ring
  have h13 : t + 1 + 3 = t + 4 := by ring
  rw [h1, h2, h3, h4]
  constructor
  · intro h
    have h3eq : eulerState4 X (t + 1) 3 =
        eulerState4 X t 3 +
          (-α 3 * eulerState4 X t 0 - α 2 * eulerState4 X t 1 -
            α 1 * eulerState4 X t 2 - α 0 * eulerState4 X t 3) +
          e (t + 4) * carUnitFour 3 := congrFun h 3
    simp only [eulerState4_zero, eulerState4_one, eulerState4_two, eulerState4_three,
      carUnitFour_apply, ↓reduceIte, mul_one, h11, h12, h13] at h3eq
    simp only [car4ToAr4_zero, car4ToAr4_one, car4ToAr4_two, car4ToAr4_three]
    linarith
  · intro h
    ext i
    fin_cases i
    · change eulerState4 X (t + 1) 0 =
        eulerState4 X t 0 + eulerState4 X t 1 + e (t + 4) * carUnitFour 0
      simp only [eulerState4_zero, eulerState4_one, carUnitFour_apply]
      norm_num
    · change eulerState4 X (t + 1) 1 =
        eulerState4 X t 1 + eulerState4 X t 2 + e (t + 4) * carUnitFour 1
      simp only [eulerState4_one, eulerState4_two, carUnitFour_apply, h11]
      norm_num
      ring
    · change eulerState4 X (t + 1) 2 =
        eulerState4 X t 2 + eulerState4 X t 3 + e (t + 4) * carUnitFour 2
      simp only [eulerState4_two, eulerState4_three, carUnitFour_apply, h11, h12]
      norm_num
      ring
    · change eulerState4 X (t + 1) 3 =
        eulerState4 X t 3 +
          (-α 3 * eulerState4 X t 0 - α 2 * eulerState4 X t 1 -
            α 1 * eulerState4 X t 2 - α 0 * eulerState4 X t 3) +
          e (t + 4) * carUnitFour 3
      simp only [eulerState4_zero, eulerState4_one, eulerState4_two, eulerState4_three,
        carUnitFour_apply, ↓reduceIte, mul_one, h11, h12, h13]
      simp only [car4ToAr4_zero, car4ToAr4_one, car4ToAr4_two, car4ToAr4_three] at h
      linarith

/-- Forward-Euler state-space step equivalence with `IsARProcess (car4ToAr4 α)`. -/
theorem eulerState4_step_iff_isARProcess_car4ToAr4 (α : Fin 4 → ℝ) (X e : ℤ → ℝ) :
    (∀ t : ℤ,
      eulerState4 X (t + 1) = (1 + carMatrix α) *ᵥ eulerState4 X t + e (t + 4) • carUnitFour) ↔
      IsARProcess (car4ToAr4 α) X e := by
  simp_rw [eulerState4_step_at_iff, isARProcess_def]
  constructor
  · intro h s
    have hs := h (s - 4)
    rwa [sub_add_cancel] at hs
  · intro h t
    exact h (t + 4)

/-- Equivalent AR(4)-to-CAR(4) form of the unit-step Euler discretization correspondence. -/
theorem isARProcess_iff_eulerState4_step (β : Fin 4 → ℝ) (X e : ℤ → ℝ) :
    IsARProcess β X e ↔
      ∀ t : ℤ,
        eulerState4 X (t + 1) =
          (1 + carMatrix (ar4ToCar4 β)) *ᵥ eulerState4 X t + e (t + 4) • carUnitFour := by
  have h := eulerState4_step_iff_isARProcess_car4ToAr4 (ar4ToCar4 β) X e
  rw [car4ToAr4_ar4ToCar4] at h
  exact h.symm

/-- Polynomial shift identity linking the CAR(4) characteristic polynomial to the AR(4)
characteristic polynomial under `λ = z - 1`. -/
theorem charpoly_carMatrix_ar4ToCar4_comp_sub_one (β : Fin 4 → ℝ) :
    (carMatrix (ar4ToCar4 β)).charpoly.comp (Polynomial.X - 1) =
      Polynomial.X ^ 4 - Polynomial.C (β 0) * Polynomial.X ^ 3 -
        Polynomial.C (β 1) * Polynomial.X ^ 2 - Polynomial.C (β 2) * Polynomial.X -
        Polynomial.C (β 3) := by
  rw [charpoly_carMatrix_fin_four]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
    Polynomial.X_comp, ar4ToCar4_zero, ar4ToCar4_one, ar4ToCar4_two, ar4ToCar4_three]
  simp only [map_sub, map_add, map_neg, map_mul, map_ofNat, map_one]
  ring

/-- Pointwise evaluation form of the AR(4)–CAR(4) characteristic polynomial shift identity. -/
theorem eval_charpoly_carMatrix_ar4ToCar4_sub_one (β : Fin 4 → ℝ) (z : ℝ) :
    (carMatrix (ar4ToCar4 β)).charpoly.eval (z - 1) =
      z ^ 4 - β 0 * z ^ 3 - β 1 * z ^ 2 - β 2 * z - β 3 := by
  have h := congrArg (Polynomial.eval z) (charpoly_carMatrix_ar4ToCar4_comp_sub_one β)
  simpa [Polynomial.eval_comp] using h

/-- The trace of the four-dimensional CAR(4) companion matrix is `-α 0`. -/
theorem trace_carMatrix_fin_four (α : Fin 4 → ℝ) : (carMatrix α).trace = -α 0 := by
  rw [Matrix.trace_fin_four]
  have h0 : carMatrix α 0 0 = 0 := carMatrix_apply_of_val_succ_lt α (by decide) (by decide)
  have h1 : carMatrix α 1 1 = 0 := carMatrix_apply_of_val_succ_lt α (by decide) (by decide)
  have h2 : carMatrix α 2 2 = 0 := carMatrix_apply_of_val_succ_lt α (by decide) (by decide)
  have h3 : carMatrix α 3 3 = -α 0 := by
    simp [carMatrix_apply]
  rw [h0, h1, h2, h3]
  ring

/-- The determinant of the four-dimensional CAR(4) companion matrix is `α 3`. -/
theorem det_carMatrix_fin_four (α : Fin 4 → ℝ) : (carMatrix α).det = α 3 := by
  rw [Matrix.det_fin_four_quartic_routh_hurwitz]
  simp [carMatrix_apply]

end Ar4Car4EulerConnection

/-! ### 5. Mean-Reversion Half-Life Formulas and Concrete Table 3 Witness -/

section HalfLifeTheory

/-- For positive mean-reversion rate `α > 0`, the 1D OU half-life `ln(2) / α` is positive. -/
theorem ouHalfLife_pos {α : ℝ} (hα : 0 < α) : 0 < ouHalfLife α := by
  rw [ouHalfLife_apply]
  exact div_pos (Real.log_pos one_lt_two) hα

/-- Exact half-decay identity `exp(-α * ouHalfLife α) = 1 / 2` for `α ≠ 0`. -/
theorem exp_neg_mul_ouHalfLife {α : ℝ} (hα : α ≠ 0) :
    Real.exp (-α * ouHalfLife α) = 1 / 2 := by
  rw [ouHalfLife_apply]
  have harg : -α * (Real.log 2 / α) = -Real.log 2 := by field_simp [hα]
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

/-- Uniqueness of the 1D OU half-life: `exp(-α * u) = 1 / 2 ↔ u = ouHalfLife α`. -/
theorem exp_neg_mul_eq_half_iff {α u : ℝ} (hα : α ≠ 0) :
    Real.exp (-α * u) = 1 / 2 ↔ u = ouHalfLife α := by
  constructor
  · intro h
    rw [← exp_neg_mul_ouHalfLife hα] at h
    have hinj : -α * u = -α * ouHalfLife α := Real.exp_injective h
    exact mul_left_cancel₀ (neg_ne_zero.mpr hα) hinj
  · intro h
    rw [h, exp_neg_mul_ouHalfLife hα]

/-- Higher mean-reversion rate strictly shortens the 1D OU half-life on `(0, ∞)`. -/
theorem ouHalfLife_strictAntiOn : StrictAntiOn ouHalfLife (Set.Ioi (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [ouHalfLife_apply, ouHalfLife_apply]
  exact div_lt_div_of_pos_left (Real.log_pos one_lt_two) hα₁ hlt

/-- Direct monotonicity form: `0 < α₁ < α₂ → ouHalfLife α₂ < ouHalfLife α₁`. -/
theorem ouHalfLife_lt_ouHalfLife {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hlt : α₁ < α₂) :
    ouHalfLife α₂ < ouHalfLife α₁ :=
  ouHalfLife_strictAntiOn hα₁ (lt_trans hα₁ hlt) hlt

/-- In dimension one, `carMatrix ![α]` equals `(-α) • 1`. -/
theorem carMatrix_fin_one (α : ℝ) :
    carMatrix ![α] = (-α) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [carMatrix_apply]

/-- Explicit closed form of `carHalfLifeFunctional` for a one-dimensional CAR(1) matrix. -/
theorem carHalfLifeFunctional_carMatrix_fin_one (α : ℝ) (x : Fin 1 → ℝ) (u : ℝ) :
    carHalfLifeFunctional (carMatrix ![α]) x u = (Real.exp (-α * u) - 1 / 2) * x 0 := by
  rw [carHalfLifeFunctional_apply, carMatrix_fin_one, smul_smul,
    show u * -α = -α * u by ring, Matrix.exp_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- In dimension one (`α ≠ 0`, `x 0 ≠ 0`), the CAR half-life equation reduces exactly to the
classical OU half-life `u = ln(2) / α`. -/
theorem carHalfLifeFunctional_carMatrix_fin_one_eq_zero_iff {α : ℝ} (hα : α ≠ 0)
    {x : Fin 1 → ℝ} (hx : x 0 ≠ 0) (u : ℝ) :
    carHalfLifeFunctional (carMatrix ![α]) x u = 0 ↔ u = ouHalfLife α := by
  rw [carHalfLifeFunctional_carMatrix_fin_one, mul_eq_zero]
  simp only [hx, or_false, sub_eq_zero, exp_neg_mul_eq_half_iff hα]

/-- At `u = 0`, the CAR(`p`) half-life functional evaluates to `(1 / 2) * x 0`. -/
theorem carHalfLifeFunctional_zero {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) :
    carHalfLifeFunctional A x 0 = (1 / 2 : ℝ) * x 0 := by
  rw [carHalfLifeFunctional_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  ring

/-- Continuity of the CAR(`p`) half-life functional in the elapsed time `u`. -/
theorem continuous_carHalfLifeFunctional {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) :
    Continuous (carHalfLifeFunctional A x) := by
  have he : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ x) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (Matrix.hasDerivAt_exp_smul_mulVec A x u).continuousAt
  have h0 : Continuous (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ x) 0) :=
    (continuous_apply 0).comp he
  have hfn : carHalfLifeFunctional A x =
      fun u ↦ (NormedSpace.exp (u • A) *ᵥ x) 0 - (1 / 2 : ℝ) * x 0 := by
    ext u
    exact carHalfLifeFunctional_apply A x u
  rw [hfn]
  exact h0.sub continuous_const

/-- For any Hurwitz-stable matrix `A`, the CAR(`p`) half-life functional converges to
`-(1 / 2) * x 0` as `u → +∞`. -/
theorem tendsto_carHalfLifeFunctional_atTop_of_isHurwitzStable {p : ℕ} [NeZero p]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHurwitzStable) (x : Fin p → ℝ) :
    Tendsto (carHalfLifeFunctional A x) atTop (𝓝 (-(1 / 2 : ℝ) * x 0)) := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ x)
        (A *ᵥ (NormedSpace.exp (s • A) *ᵥ x)) s := by
    intro s
    simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A x s
  have hvec : Tendsto (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ x) atTop (𝓝 0) :=
    hA.tendsto_atTop_zero hderiv
  have h0 : Tendsto (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ x) 0) atTop (𝓝 0) :=
    (continuous_apply (0 : Fin p)).continuousAt.tendsto.comp hvec
  have hsub :
      Tendsto (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ x) 0 - (1 / 2 : ℝ) * x 0)
        atTop (𝓝 (0 - (1 / 2 : ℝ) * x 0)) :=
    h0.sub tendsto_const_nhds
  have hfn : carHalfLifeFunctional A x =
      fun u ↦ (NormedSpace.exp (u • A) *ᵥ x) 0 - (1 / 2 : ℝ) * x 0 := by
    ext u
    exact carHalfLifeFunctional_apply A x u
  rw [hfn]
  simpa only [zero_sub, neg_mul] using hsub

/-- By the intermediate value theorem, every Hurwitz-stable CAR(`p`) drift matrix admits a
strictly positive state-dependent half-life `u > 0` whenever `x 0 ≠ 0`. -/
theorem exists_pos_carHalfLifeFunctional_eq_zero_of_isHurwitzStable {p : ℕ} [NeZero p]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHurwitzStable) {x : Fin p → ℝ} (hx : x 0 ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ carHalfLifeFunctional A x u = 0 := by
  have hcont := continuous_carHalfLifeFunctional A x
  have hlim := tendsto_carHalfLifeFunctional_atTop_of_isHurwitzStable hA x
  have hzero := carHalfLifeFunctional_zero A x
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hlim_pos : 0 < -(1 / 2 : ℝ) * x 0 := by linarith
    have hev : ∀ᶠ u in atTop, (0 : ℝ) < carHalfLifeFunctional A x u :=
      hlim.eventually (Ioi_mem_nhds hlim_pos)
    obtain ⟨T, hT0, hTpos⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
    have h0_mem : (0 : ℝ) ∈ Set.Icc (carHalfLifeFunctional A x 0) (carHalfLifeFunctional A x T) :=
      ⟨by linarith, le_of_lt hT0⟩
    obtain ⟨u, huIcc, hu⟩ :=
      intermediate_value_Icc (le_of_lt hTpos) hcont.continuousOn h0_mem
    refine ⟨u, lt_of_le_of_ne huIcc.1 fun h0u ↦ ?_, hu⟩
    rw [← h0u, hzero] at hu
    linarith
  · have hlim_neg : -(1 / 2 : ℝ) * x 0 < 0 := by linarith
    have hev : ∀ᶠ u in atTop, carHalfLifeFunctional A x u < 0 :=
      hlim.eventually (Iio_mem_nhds hlim_neg)
    obtain ⟨T, hTneg, hTpos⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
    have h0_mem : (0 : ℝ) ∈ Set.Icc (carHalfLifeFunctional A x T) (carHalfLifeFunctional A x 0) :=
      ⟨le_of_lt hTneg, by linarith⟩
    obtain ⟨u, huIcc, hu⟩ :=
      intermediate_value_Icc' (le_of_lt hTpos) hcont.continuousOn h0_mem
    refine ⟨u, lt_of_le_of_ne huIcc.1 fun h0u ↦ ?_, hu⟩
    rw [← h0u, hzero] at hu
    linarith

/-- Concrete non-vacuity witness on `table3Ar4`: the forward-Euler CAR(4) recurrence holds on a
non-constant trajectory with its AR(4) residual, and the associated Hurwitz-stable CAR(4) matrix
admits a strictly positive half-life from the unit shock `carUnitFirst 4`. -/
theorem table3Ar4_car4_euler_and_halfLife_witness :
    let X : ℤ → ℝ := fun t ↦ (t : ℝ)
    let e : ℤ → ℝ := arResidual table3Ar4 X
    (∀ t : ℤ,
      eulerState4 X (t + 1) =
        (1 + carMatrix (ar4ToCar4 table3Ar4)) *ᵥ eulerState4 X t + e (t + 4) • carUnitFour) ∧
      (∃ u : ℝ, 0 < u ∧
        carHalfLifeFunctional (carMatrix (ar4ToCar4 table3Ar4)) (carUnitFirst 4) u = 0) := by
  have hHurwitz : (carMatrix (ar4ToCar4 table3Ar4)).IsHurwitzStable := by
    refine Matrix.isHurwitzStable_fin_four_of_routhHurwitz
      (charpoly_carMatrix_fin_four (ar4ToCar4 table3Ar4)) ?_ ?_ ?_ ?_ <;>
      simp only [ar4ToCar4_zero, ar4ToCar4_one, ar4ToCar4_two, ar4ToCar4_three,
        table3Ar4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] <;>
      norm_num
  refine ⟨?_, ?_⟩
  · rw [← isARProcess_iff_eulerState4_step, isARProcess_iff_arResidual]
    intro t
    rfl
  · exact exists_pos_carHalfLifeFunctional_eq_zero_of_isHurwitzStable hHurwitz (by simp)

end HalfLifeTheory

end Papers.arxiv_2107_00825
