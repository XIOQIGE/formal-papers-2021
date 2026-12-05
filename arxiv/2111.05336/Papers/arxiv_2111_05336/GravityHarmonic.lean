module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2111_05336.ThetaKernel
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Moments.Variance

/-!
# Harmonic Interference Grid and Uniform–Gamma Gravity Product Law

This module develops the finite-grid interference analysis and bilateral trade-flow product-law
foundations in Lean with standard axioms, following Sections 5.2 and 5.3 of Caleb Deen Bastian,
Grzegorz A. Rempala, and Herschel Rabitz, *"The Jacobi theta distribution"*, `arXiv:2111.05336`.

## Main declarations

* `Real.harmonicSq`, `Real.harmonicSq_def`, `Real.harmonicSq_zero`, `Real.harmonicSq_succ`,
  `Real.harmonicSq_one`, `Real.harmonicSq_nonneg`, `Real.harmonicSq_pos`,
  `Real.harmonicSq_strictMono`, `Real.harmonicSq_mono`, `Real.tendsto_harmonicSq`,
  `Real.harmonicSq_lt_zeta_two`: second-order harmonic numbers
  `H_t^{(2)} = ∑_{i < t} 1 / (i + 1)^2`, monotonicity, convergence to `π^2 / 6`, and strict upper
  bound `H_t^{(2)} < π^2 / 6`.
* `Real.harmonic_div_le_one`, `Real.harmonic_div_lt_zeta_two`,
  `Real.harmonicSq_div_sq_le_one`, `Real.harmonicSq_div_sq_lt_zeta_four`: harmonic-ratio upper
  bounds `H_t / t ≤ 1 < π^2 / 6` and `H_t^{(2)} / t^2 ≤ 1 < π^4 / 90` for `1 ≤ t`.
* `ProbabilityTheory.alteredGridInterference`,
  `ProbabilityTheory.alteredGridInterference_def`,
  `ProbabilityTheory.alteredGridInterference_apply`,
  `ProbabilityTheory.integrable_alteredGridInterference`,
  `ProbabilityTheory.memLp_two_alteredGridInterference`,
  `ProbabilityTheory.integral_alteredGridInterference`,
  `ProbabilityTheory.variance_alteredGridInterference`,
  `ProbabilityTheory.integral_alteredGridInterference_lt`,
  `ProbabilityTheory.variance_alteredGridInterference_lt`,
  `ProbabilityTheory.alteredGridInterference_moments_and_bounds`,
  `ProbabilityTheory.exists_alteredGridInterference_model`: received radio-frequency power on the
  linear-radial-spacing grid `D_t = {√(t x) : x = 1, ..., t}`, closed-form harmonic mean and
  variance, strict interference reduction relative to the infinite equispaced Jacobi theta field,
  and concrete finite-product realization.
* `ProbabilityTheory.map_mul_prod_uniformMeasure_gammaMeasure_two`,
  `ProbabilityTheory.mconv_uniformMeasure_gammaMeasure_two`,
  `ProbabilityTheory.hasLaw_mul_uniform_gamma_two_expMeasure`,
  `ProbabilityTheory.hasLaw_mul_uniform_gamma_two_div_sq_expMeasure`: exact distributional identity
  `Uniform(0, 1) × Gamma(2, λ) = Exponential(λ)` at the product-measure pushforward,
  multiplicative-convolution, and random-variable `HasLaw` levels, together with inverse-square
  distance scaling.
* `ProbabilityTheory.iIndepFun_and_hasLaw_mul_uniform_gamma_two_div_sq`,
  `ProbabilityTheory.iIndepFun_and_hasLaw_gravityTradeFlow`,
  `ProbabilityTheory.gravityModelSpace`, `ProbabilityTheory.gravityModelMeasure`,
  `ProbabilityTheory.gravityUnifCoord`, `ProbabilityTheory.gravityGammaCoord`,
  `ProbabilityTheory.isProbabilityMeasure_gravityModelMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gravityModelMeasure_of_pos`,
  `ProbabilityTheory.iIndepFun_gravityModelPair`, `ProbabilityTheory.hasLaw_gravityModelPair`,
  `ProbabilityTheory.hasLaw_gravityUnifCoord`, `ProbabilityTheory.hasLaw_gravityGammaCoord`,
  `ProbabilityTheory.indepFun_gravityUnifCoord_gravityGammaCoord`,
  `ProbabilityTheory.hasLaw_mul_gravityCoord_expMeasure`,
  `ProbabilityTheory.iIndepFun_and_hasLaw_gravityModelBaseFlow`: independent sequences of
  economic-gravity bilateral trade-flow pairs `(U_k, G_k)` and their canonical infinite-product
  probability space.

## Source correspondence

Anchored to `csch.tex`, Section 5 (``):

* Section 5.2 (radio-frequency interference field on the altered grid
  `D_t = {√(t x) : x = 1, ..., t}`, line 343): `Real.harmonicSq`,
  `Real.harmonic_div_lt_zeta_two`, `Real.harmonicSq_div_sq_lt_zeta_four`,
  `ProbabilityTheory.alteredGridInterference`,
  `ProbabilityTheory.integral_alteredGridInterference`,
  `ProbabilityTheory.variance_alteredGridInterference`,
  `ProbabilityTheory.integral_alteredGridInterference_lt`,
  `ProbabilityTheory.variance_alteredGridInterference_lt`, and
  `ProbabilityTheory.alteredGridInterference_moments_and_bounds`.
* Section 5.3 (economic gravity model `T_x = U_x G_x / d_x^2` with `U_x ~ Uniform(0, 1)` and
  `G_x ~ Gamma(2, λ)` independent, line 361):
  `ProbabilityTheory.map_mul_prod_uniformMeasure_gammaMeasure_two`,
  `ProbabilityTheory.hasLaw_mul_uniform_gamma_two_expMeasure`,
  `ProbabilityTheory.hasLaw_mul_uniform_gamma_two_div_sq_expMeasure`,
  `ProbabilityTheory.iIndepFun_and_hasLaw_mul_uniform_gamma_two_div_sq`,
  `ProbabilityTheory.iIndepFun_and_hasLaw_gravityTradeFlow`,
  `ProbabilityTheory.gravityModelSpace`, `ProbabilityTheory.gravityModelMeasure`,
  `ProbabilityTheory.gravityUnifCoord`, and `ProbabilityTheory.gravityGammaCoord`.

## Source discrepancies

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2111_05336

open _root_.Real _root_.ProbabilityTheory

/-! ### 1. Second-order harmonic numbers and harmonic zeta-ratio bounds -/

namespace Real

/-- The `t`-th second-order harmonic number `H_t^{(2)} = ∑_{i = 0}^{t - 1} 1 / (i + 1)^2`. -/
def harmonicSq (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) ^ 2

/-- Explicit finset-sum formula for `Real.harmonicSq`. -/
theorem harmonicSq_def (t : ℕ) :
    harmonicSq t = ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) ^ 2 := rfl

@[simp, grind =]
theorem harmonicSq_zero : harmonicSq 0 = 0 := by
  simp [harmonicSq_def]

@[simp, grind =]
theorem harmonicSq_succ (t : ℕ) :
    harmonicSq (t + 1) = harmonicSq t + 1 / ((t : ℝ) + 1) ^ 2 :=
  Finset.sum_range_succ _ t

/-- Base evaluation `H_1^{(2)} = 1`. -/
theorem harmonicSq_one : harmonicSq 1 = 1 := by
  rw [harmonicSq_def, Finset.sum_range_one]
  norm_num

/-- Every second-order harmonic number `H_t^{(2)}` is nonnegative. -/
theorem harmonicSq_nonneg (t : ℕ) : 0 ≤ harmonicSq t :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For `1 ≤ t`, the second-order harmonic number `H_t^{(2)}` is strictly positive. -/
theorem harmonicSq_pos {t : ℕ} (ht : 1 ≤ t) : 0 < harmonicSq t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [harmonicSq_succ]
  exact add_pos_of_nonneg_of_pos (harmonicSq_nonneg k) (by positivity)

/-- The sequence `Real.harmonicSq` is strictly increasing on `ℕ`. -/
theorem harmonicSq_strictMono : StrictMono harmonicSq :=
  strictMono_nat_of_lt_succ fun t ↦ by
    rw [harmonicSq_succ]
    linarith [show (0 : ℝ) < 1 / ((t : ℝ) + 1) ^ 2 by positivity]

/-- The sequence `Real.harmonicSq` is monotone on `ℕ`. -/
theorem harmonicSq_mono : Monotone harmonicSq :=
  harmonicSq_strictMono.monotone

/-- The second-order harmonic numbers `H_t^{(2)}` converge to `ζ(2) = π^2 / 6` as `t → ∞`. -/
theorem tendsto_harmonicSq : Tendsto harmonicSq atTop (𝓝 (π ^ 2 / 6)) :=
  hasSum_one_div_nat_add_one_sq.tendsto_sum_nat

/-- Every partial sum `H_t^{(2)}` is strictly bounded above by the infinite sum `π^2 / 6`. -/
theorem harmonicSq_lt_zeta_two (t : ℕ) : harmonicSq t < π ^ 2 / 6 := by
  have hle : ∑ i ∈ Finset.range (t + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤
      ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2 :=
    hasSum_one_div_nat_add_one_sq.summable.sum_le_tsum (Finset.range (t + 1))
      fun _ _ ↦ by positivity
  rw [Finset.sum_range_succ, ← harmonicSq_def, hasSum_one_div_nat_add_one_sq.tsum_eq] at hle
  have hpos : (0 : ℝ) < 1 / ((t : ℝ) + 1) ^ 2 := by positivity
  linarith

private lemma cast_harmonic_eq_sum (t : ℕ) :
    (harmonic t : ℝ) = ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) := by
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  rw [one_div]

private lemma cast_harmonic_le_natCast (t : ℕ) : (harmonic t : ℝ) ≤ (t : ℝ) := by
  rw [cast_harmonic_eq_sum]
  calc
    ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1)
        ≤ ∑ _i ∈ Finset.range t, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
    _ = (t : ℝ) := by simp

/-- For `1 ≤ t`, the normalized harmonic number satisfies `(harmonic t : ℝ) / t ≤ 1`. -/
theorem harmonic_div_le_one {t : ℕ} (ht : 1 ≤ t) : (harmonic t : ℝ) / (t : ℝ) ≤ 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact (div_le_one ht_pos).mpr (cast_harmonic_le_natCast t)

/-- For `1 ≤ t`, the normalized harmonic number satisfies the strict zeta-two bound
`(harmonic t : ℝ) / t < π^2 / 6`. -/
theorem harmonic_div_lt_zeta_two {t : ℕ} (ht : 1 ≤ t) :
    (harmonic t : ℝ) / (t : ℝ) < π ^ 2 / 6 := by
  calc
    (harmonic t : ℝ) / (t : ℝ) ≤ 1 := harmonic_div_le_one ht
    _ = harmonicSq 1 := harmonicSq_one.symm
    _ < π ^ 2 / 6 := harmonicSq_lt_zeta_two 1

private lemma harmonicSq_le_natCast (t : ℕ) : harmonicSq t ≤ (t : ℝ) := by
  rw [harmonicSq_def]
  calc
    ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) ^ 2
        ≤ ∑ _i ∈ Finset.range t, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
          exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    _ = (t : ℝ) := by simp

/-- For `1 ≤ t`, the normalized second-order harmonic number satisfies
`harmonicSq t / t^2 ≤ 1`. -/
theorem harmonicSq_div_sq_le_one {t : ℕ} (ht : 1 ≤ t) :
    harmonicSq t / (t : ℝ) ^ 2 ≤ 1 := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_sq_pos : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  refine (div_le_one ht_sq_pos).mpr ?_
  calc
    harmonicSq t ≤ (t : ℝ) := harmonicSq_le_natCast t
    _ ≤ (t : ℝ) ^ 2 := by nlinarith

/-- For `1 ≤ t`, the normalized second-order harmonic number satisfies the strict zeta-four bound
`harmonicSq t / t^2 < π^4 / 90`. -/
theorem harmonicSq_div_sq_lt_zeta_four {t : ℕ} (ht : 1 ≤ t) :
    harmonicSq t / (t : ℝ) ^ 2 < π ^ 4 / 90 := by
  have hle : ∑ k ∈ Finset.range 2, 1 / ((k : ℝ) + 1) ^ 4 ≤
      ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 4 :=
    hasSum_one_div_nat_add_one_pow_four.summable.sum_le_tsum (Finset.range 2)
      fun _ _ ↦ by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one,
    hasSum_one_div_nat_add_one_pow_four.tsum_eq] at hle
  have hone_lt : (1 : ℝ) < π ^ 4 / 90 := by norm_num at hle; linarith
  exact (harmonicSq_div_sq_le_one ht).trans_lt hone_lt

end Real

/-! ### 2. Altered harmonic interference grid -/

namespace ProbabilityTheory

section AlteredGridDefs

variable {Ω : Type*}

/-- Total radio-frequency interference power at the origin received from `t` transmitters placed at
the altered linear-radial-spacing grid `D_t = {√(t (i + 1)) : i ∈ Fin t}`:
`∑ i : Fin t, P_grid i ω / (√(t * (i + 1)))^2`. -/
def alteredGridInterference {t : ℕ} (P_grid : Fin t → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin t, P_grid i ω / (√((t : ℝ) * ((i : ℝ) + 1))) ^ 2

/-- Defining formula for `ProbabilityTheory.alteredGridInterference`. -/
theorem alteredGridInterference_def {t : ℕ} (P_grid : Fin t → Ω → ℝ) (ω : Ω) :
    alteredGridInterference P_grid ω =
      ∑ i : Fin t, P_grid i ω / (√((t : ℝ) * ((i : ℝ) + 1))) ^ 2 := rfl

@[simp, grind =]
theorem alteredGridInterference_apply {t : ℕ} (P_grid : Fin t → Ω → ℝ) (ω : Ω) :
    alteredGridInterference P_grid ω =
      ∑ i : Fin t, P_grid i ω / ((t : ℝ) * ((i : ℝ) + 1)) := by
  rw [alteredGridInterference_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.sq_sqrt (by positivity)]

/-- Measurability of `alteredGridInterference P_grid` when each transmitter power `P_grid i` is
measurable. -/
@[fun_prop]
theorem measurable_alteredGridInterference [MeasurableSpace Ω] {t : ℕ}
    {P_grid : Fin t → Ω → ℝ} (hP : ∀ i : Fin t, Measurable (P_grid i)) :
    Measurable (alteredGridInterference P_grid) := by
  have heq : alteredGridInterference P_grid =
      fun ω ↦ ∑ i : Fin t, P_grid i ω / ((t : ℝ) * ((i : ℝ) + 1)) :=
    funext (alteredGridInterference_apply P_grid)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hP i).div_const _

/-- Almost-everywhere measurability of `alteredGridInterference P_grid` when each `P_grid i` is
almost-everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_alteredGridInterference [MeasurableSpace Ω] {P : Measure Ω} {t : ℕ}
    {P_grid : Fin t → Ω → ℝ} (hP : ∀ i : Fin t, AEMeasurable (P_grid i) P) :
    AEMeasurable (alteredGridInterference P_grid) P := by
  have heq : alteredGridInterference P_grid =
      fun ω ↦ ∑ i : Fin t, P_grid i ω / ((t : ℝ) * ((i : ℝ) + 1)) :=
    funext (alteredGridInterference_apply P_grid)
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hP i).div_const _

end AlteredGridDefs

section AlteredGridMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma sum_fin_inv_nat_add_one (t : ℕ) :
    (∑ i : Fin t, (((i : ℝ) + 1))⁻¹) = (harmonic t : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (((j : ℝ) + 1))⁻¹) t, harmonic, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  rfl

private lemma sum_fin_inv_nat_add_one_sq (t : ℕ) :
    (∑ i : Fin t, ((((i : ℝ) + 1)) ^ 2)⁻¹) = Real.harmonicSq t := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((((j : ℝ) + 1)) ^ 2)⁻¹) t, Real.harmonicSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_div]

/-- Integrability of `alteredGridInterference P_grid` when each transmitter power `P_grid i` has
law `expMeasure (4 * π * lam * d ^ 2)` with `0 < d` and `0 < lam`. -/
theorem integrable_alteredGridInterference {t : ℕ} {d lam : ℝ} {P_grid : Fin t → Ω → ℝ}
    (hd : 0 < d) (hlam : 0 < lam)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) :
    Integrable (alteredGridInterference P_grid) P := by
  have hr : 0 < 4 * π * lam * d ^ 2 := by positivity
  have hid : Integrable id (expMeasure (4 * π * lam * d ^ 2)) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ pow_one)
  have heq : alteredGridInterference P_grid =
      fun ω ↦ ∑ i : Fin t, P_grid i ω / ((t : ℝ) * ((i : ℝ) + 1)) :=
    funext (alteredGridInterference_apply P_grid)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ ((hP_grid i).integrable hid).div_const _

/-- Square-integrability (`MemLp _ 2`) of `alteredGridInterference P_grid` when each transmitter
power `P_grid i` has law `expMeasure (4 * π * lam * d ^ 2)` with `0 < d` and `0 < lam`. -/
theorem memLp_two_alteredGridInterference {t : ℕ} {d lam : ℝ} {P_grid : Fin t → Ω → ℝ}
    (hd : 0 < d) (hlam : 0 < lam)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) :
    MemLp (alteredGridInterference P_grid) 2 P := by
  have hr : 0 < 4 * π * lam * d ^ 2 := by positivity
  have hid : MemLp id 2 (expMeasure (4 * π * lam * d ^ 2)) :=
    TauCeti.Probability.memLp_id_expMeasure hr
  have heq : alteredGridInterference P_grid =
      fun ω ↦ ∑ i : Fin t, P_grid i ω * ((t : ℝ) * ((i : ℝ) + 1))⁻¹ := by
    funext ω
    rw [alteredGridInterference_apply]
    refine Finset.sum_congr rfl fun i _ ↦ div_eq_mul_inv _ _
  rw [heq]
  exact memLp_finsetSum Finset.univ fun i _ ↦ ((hP_grid i).memLp hid).mul_const _

/-- Mean of `alteredGridInterference P_grid` when each transmitter power `P_grid i` has law
`expMeasure (4 * π * lam * d ^ 2)` (`0 < d`, `0 < lam`):
`∫ ω, alteredGridInterference P_grid ω ∂P = ((harmonic t : ℝ) / t) / (4 * π * lam * d ^ 2)`. -/
theorem integral_alteredGridInterference {t : ℕ} {d lam : ℝ}
    {P_grid : Fin t → Ω → ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) :
    ∫ ω, alteredGridInterference P_grid ω ∂P =
      ((harmonic t : ℝ) / (t : ℝ)) / (4 * π * lam * d ^ 2) := by
  set r : ℝ := 4 * π * lam * d ^ 2
  have hr : 0 < r := by positivity
  have hid : Integrable id (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ pow_one)
  simp_rw [alteredGridInterference_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ ((hP_grid i).integrable hid).div_const _]
  calc
    ∑ i : Fin t, ∫ ω, P_grid i ω / ((t : ℝ) * ((i : ℝ) + 1)) ∂P
        = ∑ i : Fin t, (r⁻¹ / (t : ℝ)) * (((i : ℝ) + 1))⁻¹ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_div, (hP_grid i).integral_eq, TauCeti.Probability.integral_id_expMeasure hr,
            div_eq_mul_inv, mul_inv (t : ℝ) ((i : ℝ) + 1)]
          ring
    _ = (r⁻¹ / (t : ℝ)) * ∑ i : Fin t, (((i : ℝ) + 1))⁻¹ :=
          (Finset.mul_sum Finset.univ _ _).symm
    _ = ((harmonic t : ℝ) / (t : ℝ)) / r := by
          rw [sum_fin_inv_nat_add_one]
          ring

/-- Variance of `alteredGridInterference P_grid` for mutually independent transmitter powers
`P_grid i ~ expMeasure (4 * π * lam * d ^ 2)` (`0 < d`, `0 < lam`):
`Var[alteredGridInterference P_grid; P] = (Real.harmonicSq t / t^2) / (4 * π * lam * d ^ 2)^2`. -/
theorem variance_alteredGridInterference {t : ℕ} {d lam : ℝ}
    {P_grid : Fin t → Ω → ℝ} (hd : 0 < d) (hlam : 0 < lam) (hindep : iIndepFun P_grid P)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) :
    Var[alteredGridInterference P_grid; P] =
      (Real.harmonicSq t / (t : ℝ) ^ 2) / (4 * π * lam * d ^ 2) ^ 2 := by
  set r : ℝ := 4 * π * lam * d ^ 2
  have hr : 0 < r := by positivity
  have hmem (i : Fin t) : MemLp (P_grid i) 2 P :=
    (hP_grid i).memLp (TauCeti.Probability.memLp_id_expMeasure hr)
  have heq : alteredGridInterference P_grid =
      fun ω ↦ ∑ i : Fin t, ((t : ℝ) * ((i : ℝ) + 1))⁻¹ * P_grid i ω := by
    funext ω
    rw [alteredGridInterference_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, TauCeti.Probability.variance_weighted_coordinate_sum _ hmem
    (fun _ _ hij ↦ hindep.indepFun hij)]
  calc
    ∑ i : Fin t, (((t : ℝ) * ((i : ℝ) + 1))⁻¹) ^ 2 * Var[P_grid i; P]
        = ∑ i : Fin t, ((r ^ 2)⁻¹ / (t : ℝ) ^ 2) * ((((i : ℝ) + 1)) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(hP_grid i).variance_eq, TauCeti.Probability.variance_id_expMeasure hr,
            mul_inv, mul_pow, inv_pow, inv_pow]
          ring
    _ = ((r ^ 2)⁻¹ / (t : ℝ) ^ 2) * ∑ i : Fin t, ((((i : ℝ) + 1)) ^ 2)⁻¹ :=
          (Finset.mul_sum Finset.univ _ _).symm
    _ = (Real.harmonicSq t / (t : ℝ) ^ 2) / r ^ 2 := by
          rw [sum_fin_inv_nat_add_one_sq]
          ring

/-- Strict mean interference reduction on the altered grid: for `1 ≤ t`, `0 < d`, and `0 < lam`,
the mean interference `∫ ω, alteredGridInterference P_grid ω ∂P` is strictly smaller than the
infinite equispaced Jacobi theta field mean `π / (24 * lam * d ^ 2)`. -/
theorem integral_alteredGridInterference_lt {t : ℕ} {d lam : ℝ}
    {P_grid : Fin t → Ω → ℝ} (ht : 1 ≤ t) (hd : 0 < d) (hlam : 0 < lam)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) :
    ∫ ω, alteredGridInterference P_grid ω ∂P < π / (24 * lam * d ^ 2) := by
  have hr : 0 < 4 * π * lam * d ^ 2 := by positivity
  rw [integral_alteredGridInterference hd hlam hP_grid]
  calc
    ((harmonic t : ℝ) / (t : ℝ)) / (4 * π * lam * d ^ 2)
        < (π ^ 2 / 6) / (4 * π * lam * d ^ 2) :=
          div_lt_div_of_pos_right (Real.harmonic_div_lt_zeta_two ht) hr
    _ = π / (24 * lam * d ^ 2) := by
          have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp
          ring

/-- Strict variance reduction on the altered grid: for `1 ≤ t`, `0 < d`, `0 < lam`, and mutually
independent transmitter powers, `Var[alteredGridInterference P_grid; P]` is strictly smaller than
the infinite equispaced Jacobi theta field variance `π ^ 2 / (1440 * lam ^ 2 * d ^ 4)`. -/
theorem variance_alteredGridInterference_lt {t : ℕ} {d lam : ℝ}
    {P_grid : Fin t → Ω → ℝ} (ht : 1 ≤ t) (hd : 0 < d) (hlam : 0 < lam)
    (hindep : iIndepFun P_grid P)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) :
    Var[alteredGridInterference P_grid; P] < π ^ 2 / (1440 * lam ^ 2 * d ^ 4) := by
  have hr2 : 0 < (4 * π * lam * d ^ 2) ^ 2 := by positivity
  rw [variance_alteredGridInterference hd hlam hindep hP_grid]
  calc
    (Real.harmonicSq t / (t : ℝ) ^ 2) / (4 * π * lam * d ^ 2) ^ 2
        < (π ^ 4 / 90) / (4 * π * lam * d ^ 2) ^ 2 :=
          div_lt_div_of_pos_right (Real.harmonicSq_div_sq_lt_zeta_four ht) hr2
    _ = π ^ 2 / (1440 * lam ^ 2 * d ^ 4) := by
          have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp
          ring

/-- Combined harmonic mean, second-order harmonic variance, and strict interference-reduction
bounds for `alteredGridInterference` under `1 ≤ t`, `0 < d`, `0 < lam`, and independent
`expMeasure (4 * π * lam * d ^ 2)` transmitter powers. -/
theorem alteredGridInterference_moments_and_bounds {t : ℕ} {d lam : ℝ}
    {P_grid : Fin t → Ω → ℝ} (ht : 1 ≤ t) (hd : 0 < d) (hlam : 0 < lam)
    (hindep : iIndepFun P_grid P)
    (hP_grid : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) :
    ∫ ω, alteredGridInterference P_grid ω ∂P =
        ((harmonic t : ℝ) / (t : ℝ)) / (4 * π * lam * d ^ 2) ∧
      Var[alteredGridInterference P_grid; P] =
        (Real.harmonicSq t / (t : ℝ) ^ 2) / (4 * π * lam * d ^ 2) ^ 2 ∧
      ∫ ω, alteredGridInterference P_grid ω ∂P < π / (24 * lam * d ^ 2) ∧
      Var[alteredGridInterference P_grid; P] < π ^ 2 / (1440 * lam ^ 2 * d ^ 4) :=
  ⟨integral_alteredGridInterference hd hlam hP_grid,
    variance_alteredGridInterference hd hlam hindep hP_grid,
    integral_alteredGridInterference_lt ht hd hlam hP_grid,
    variance_alteredGridInterference_lt ht hd hlam hindep hP_grid⟩

/-- Concrete finite-product probability space realizing all hypotheses of
`alteredGridInterference_moments_and_bounds` for every `1 ≤ t`, `0 < d`, and `0 < lam`. -/
theorem exists_alteredGridInterference_model {t : ℕ} {d lam : ℝ}
    (ht : 1 ≤ t) (hd : 0 < d) (hlam : 0 < lam) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (P_grid : Fin t → Ω → ℝ),
      iIndepFun P_grid P ∧
      (∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P) ∧
      ∫ ω, alteredGridInterference P_grid ω ∂P =
        ((harmonic t : ℝ) / (t : ℝ)) / (4 * π * lam * d ^ 2) ∧
      Var[alteredGridInterference P_grid; P] =
        (Real.harmonicSq t / (t : ℝ) ^ 2) / (4 * π * lam * d ^ 2) ^ 2 ∧
      ∫ ω, alteredGridInterference P_grid ω ∂P < π / (24 * lam * d ^ 2) ∧
      Var[alteredGridInterference P_grid; P] < π ^ 2 / (1440 * lam ^ 2 * d ^ 4) := by
  have hr : 0 < 4 * π * lam * d ^ 2 := by positivity
  have hprob : IsProbabilityMeasure (expMeasure (4 * π * lam * d ^ 2)) :=
    isProbabilityMeasure_expMeasure hr
  let P' : Measure (Fin t → ℝ) := Measure.pi fun _ : Fin t ↦ expMeasure (4 * π * lam * d ^ 2)
  have hP_prob : IsProbabilityMeasure P' := inferInstance
  let P_grid : Fin t → (Fin t → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun P_grid P' := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin t, HasLaw (P_grid i) (expMeasure (4 * π * lam * d ^ 2)) P' :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin t ↦ expMeasure (4 * π * lam * d ^ 2)) i).hasLaw
  exact ⟨Fin t → ℝ, inferInstance, P', hP_prob, P_grid, hindep, hlaw,
    alteredGridInterference_moments_and_bounds ht hd hlam hindep hlaw⟩

end AlteredGridMoments

/-! ### 3. Uniform(0, 1) × Gamma(2, λ) = Exponential(λ) product law -/

section UniformGammaProductLaw

/-- Pushforward product-law identity: multiplying independent `Uniform(0, 1)` and `Gamma(2, lam)`
coordinates (`0 < lam`) yields `expMeasure lam`. -/
theorem map_mul_prod_uniformMeasure_gammaMeasure_two {lam : ℝ} (hlam : 0 < lam) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod (gammaMeasure 2 lam)).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2) = expMeasure lam := by
  have _ : IsProbabilityMeasure (gammaMeasure 1 lam) :=
    isProbabilityMeasure_gammaMeasure one_pos hlam
  have hprod := TauCeti.Probability.map_div_add_prod_gammaMeasure one_pos one_pos hlam
  rw [TauCeti.Probability.betaMeasure_one_one, show (1 + 1 : ℝ) = 2 by norm_num] at hprod
  rw [← hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  calc
    ((gammaMeasure 1 lam).prod (gammaMeasure 1 lam)).map
        (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2) * (z.1 + z.2))
        = ((gammaMeasure 1 lam).prod (gammaMeasure 1 lam)).map Prod.fst := by
          refine Measure.map_congr ?_
          filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with z hz
          exact div_mul_cancel₀ z.1 (add_pos hz.1 hz.2).ne'
    _ = gammaMeasure 1 lam := by simp [Measure.map_fst_prod]
    _ = expMeasure lam := rfl

/-- Multiplicative convolution form of `Uniform(0, 1) ∗ₘ Gamma(2, lam) = Exponential(lam)` for
`0 < lam`. -/
theorem mconv_uniformMeasure_gammaMeasure_two {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.Probability.uniformMeasure 0 1 ∗ₘ gammaMeasure 2 lam = expMeasure lam :=
  map_mul_prod_uniformMeasure_gammaMeasure_two hlam

/-- If `U ~ Uniform(0, 1)` and `G ~ Gamma(2, lam)` (`0 < lam`) are independent on a probability
space `(Ω, P)`, then their product `U * G` has law `expMeasure lam`. -/
theorem hasLaw_mul_uniform_gamma_two_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {U G : Ω → ℝ} (hlam : 0 < lam) (hUG : IndepFun U G P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hG : HasLaw G (gammaMeasure 2 lam) P) :
    HasLaw (fun ω ↦ U ω * G ω) (expMeasure lam) P :=
  (HasLaw.mk (by fun_prop) (map_mul_prod_uniformMeasure_gammaMeasure_two hlam)).fun_comp
    (hUG.hasLaw_prod hU hG)

/-- Distance-rescaled product law: if `U ~ Uniform(0, 1)` and `G ~ Gamma(2, lam)` (`0 < lam`) are
independent on `(Ω, P)` and `0 < d`, then `U * G / d ^ 2` has law `expMeasure (lam * d ^ 2)`. -/
theorem hasLaw_mul_uniform_gamma_two_div_sq_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam d : ℝ} {U G : Ω → ℝ} (hlam : 0 < lam) (hd : 0 < d) (hUG : IndepFun U G P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hG : HasLaw G (gammaMeasure 2 lam) P) :
    HasLaw (fun ω ↦ U ω * G ω / d ^ 2) (expMeasure (lam * d ^ 2)) P := by
  have hd_inv : 0 < (d ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hd)
  have hscale : (expMeasure lam).map ((d ^ 2)⁻¹ * ·) = expMeasure (lam * d ^ 2) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hd_inv, div_inv_eq_mul]
  have hcomp := (HasLaw.mk (by fun_prop) hscale).fun_comp
    (hasLaw_mul_uniform_gamma_two_expMeasure hlam hUG hU hG)
  exact hcomp.congr (ae_of_all _ fun ω ↦ by dsimp only; ring)

end UniformGammaProductLaw

/-! ### 4. Independent sequences of gravity-model pairs and canonical sample space -/

section GravitySequenceAndCanonicalSpace

/-- For mutually independent pairs `(U k, G k)` (`k : ℕ`) where `U k` and `G k` are independent
with `U k ~ Uniform(0, 1)` and `G k ~ Gamma(2, lam)` (`0 < lam`, `0 < d`), the rescaled sequence
`W k ω = U k ω * G k ω / d ^ 2` consists of mutually independent `expMeasure (lam * d ^ 2)` random
variables. -/
theorem iIndepFun_and_hasLaw_mul_uniform_gamma_two_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam d : ℝ} {U G : ℕ → Ω → ℝ} (hlam : 0 < lam) (hd : 0 < d)
    (hpairs : iIndepFun (fun k ω ↦ (U k ω, G k ω)) P)
    (hUG : ∀ k : ℕ, IndepFun (U k) (G k) P ∧
      HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P ∧
      HasLaw (G k) (gammaMeasure 2 lam) P) :
    iIndepFun (fun k ω ↦ U k ω * G k ω / d ^ 2) P ∧
      ∀ k : ℕ, HasLaw (fun ω ↦ U k ω * G k ω / d ^ 2) (expMeasure (lam * d ^ 2)) P :=
  ⟨hpairs.comp (fun _ p ↦ p.1 * p.2 / d ^ 2) (fun _ ↦ by fun_prop),
    fun k ↦ hasLaw_mul_uniform_gamma_two_div_sq_expMeasure hlam hd
      (hUG k).1 (hUG k).2.1 (hUG k).2.2⟩

/-- Grid-indexed bilateral trade flows: under the hypotheses of
`iIndepFun_and_hasLaw_mul_uniform_gamma_two_div_sq`, the sequence
`T_k(ω) = U_k(ω) * G_k(ω) / (d * (k + 1))^2` at equispaced distances `d_k = d * (k + 1)` consists
of mutually independent `expMeasure (lam * (d * (k + 1))^2)` random variables. -/
theorem iIndepFun_and_hasLaw_gravityTradeFlow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam d : ℝ} {U G : ℕ → Ω → ℝ} (hlam : 0 < lam) (hd : 0 < d)
    (hpairs : iIndepFun (fun k ω ↦ (U k ω, G k ω)) P)
    (hUG : ∀ k : ℕ, IndepFun (U k) (G k) P ∧
      HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P ∧
      HasLaw (G k) (gammaMeasure 2 lam) P) :
    iIndepFun (fun k ω ↦ U k ω * G k ω / (d * ((k : ℝ) + 1)) ^ 2) P ∧
      ∀ k : ℕ, HasLaw (fun ω ↦ U k ω * G k ω / (d * ((k : ℝ) + 1)) ^ 2)
        (expMeasure (lam * (d * ((k : ℝ) + 1)) ^ 2)) P :=
  ⟨hpairs.comp (fun k p ↦ p.1 * p.2 / (d * ((k : ℝ) + 1)) ^ 2) (fun _ ↦ by fun_prop),
    fun k ↦ hasLaw_mul_uniform_gamma_two_div_sq_expMeasure hlam (by positivity)
      (hUG k).1 (hUG k).2.1 (hUG k).2.2⟩

/-- Canonical sample space `ℕ → ℝ × ℝ` for an i.i.d. sequence of independent
`Uniform(0, 1) × Gamma(2, lam)` bilateral trade-flow pairs. -/
abbrev gravityModelSpace : Type := ℕ → ℝ × ℝ

/-- Canonical infinite-product probability measure on `gravityModelSpace` with factor law
`(TauCeti.Probability.uniformMeasure 0 1).prod (gammaMeasure 2 lam)`. -/
def gravityModelMeasure (lam : ℝ) : Measure gravityModelSpace :=
  Measure.infinitePi fun _ : ℕ ↦
    (TauCeti.Probability.uniformMeasure 0 1).prod (gammaMeasure 2 lam)

/-- Defining identity for `ProbabilityTheory.gravityModelMeasure`. -/
theorem gravityModelMeasure_def (lam : ℝ) :
    gravityModelMeasure lam =
      Measure.infinitePi fun _ : ℕ ↦
        (TauCeti.Probability.uniformMeasure 0 1).prod (gammaMeasure 2 lam) := rfl

/-- First-coordinate projection `ω ↦ (ω k).1` extracting the `k`-th `Uniform(0, 1)` fraction
coefficient on `gravityModelSpace`. -/
def gravityUnifCoord (k : ℕ) (ω : gravityModelSpace) : ℝ := (ω k).1

/-- Defining identity for `ProbabilityTheory.gravityUnifCoord`. -/
theorem gravityUnifCoord_def (k : ℕ) (ω : gravityModelSpace) :
    gravityUnifCoord k ω = (ω k).1 := rfl

@[simp, grind =]
theorem gravityUnifCoord_apply (k : ℕ) (ω : gravityModelSpace) :
    gravityUnifCoord k ω = (ω k).1 := rfl

/-- Measurability of `ProbabilityTheory.gravityUnifCoord k`. -/
@[fun_prop]
theorem measurable_gravityUnifCoord (k : ℕ) : Measurable (gravityUnifCoord k) :=
  measurable_fst.comp (measurable_pi_apply k)

/-- Second-coordinate projection `ω ↦ (ω k).2` extracting the `k`-th `Gamma(2, lam)` gross
domestic product variable on `gravityModelSpace`. -/
def gravityGammaCoord (k : ℕ) (ω : gravityModelSpace) : ℝ := (ω k).2

/-- Defining identity for `ProbabilityTheory.gravityGammaCoord`. -/
theorem gravityGammaCoord_def (k : ℕ) (ω : gravityModelSpace) :
    gravityGammaCoord k ω = (ω k).2 := rfl

@[simp, grind =]
theorem gravityGammaCoord_apply (k : ℕ) (ω : gravityModelSpace) :
    gravityGammaCoord k ω = (ω k).2 := rfl

/-- Measurability of `ProbabilityTheory.gravityGammaCoord k`. -/
@[fun_prop]
theorem measurable_gravityGammaCoord (k : ℕ) : Measurable (gravityGammaCoord k) :=
  measurable_snd.comp (measurable_pi_apply k)

/-- For `0 < lam` (`[Fact (0 < lam)]`), `gravityModelMeasure lam` is a probability measure. -/
instance isProbabilityMeasure_gravityModelMeasure (lam : ℝ) [Fact (0 < lam)] :
    IsProbabilityMeasure (gravityModelMeasure lam) := by
  have _ : IsProbabilityMeasure (gammaMeasure 2 lam) :=
    isProbabilityMeasure_gammaMeasure two_pos Fact.out
  rw [gravityModelMeasure_def]
  infer_instance

/-- Explicit-positivity version of `isProbabilityMeasure_gravityModelMeasure`: for `0 < lam`,
`gravityModelMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_gravityModelMeasure_of_pos {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (gravityModelMeasure lam) := by
  have _ : Fact (0 < lam) := ⟨hlam⟩
  infer_instance

/-- Under `gravityModelMeasure lam` (`0 < lam`), the coordinate pairs
`ω ↦ (gravityUnifCoord k ω, gravityGammaCoord k ω)` are mutually independent across `k : ℕ`. -/
theorem iIndepFun_gravityModelPair {lam : ℝ} (hlam : 0 < lam) :
    iIndepFun (fun k ω ↦ (gravityUnifCoord k ω, gravityGammaCoord k ω))
      (gravityModelMeasure lam) := by
  have _ : IsProbabilityMeasure (gammaMeasure 2 lam) :=
    isProbabilityMeasure_gammaMeasure two_pos hlam
  rw [gravityModelMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (p : ℝ × ℝ) ↦ p) fun _ ↦ measurable_id

/-- Under `gravityModelMeasure lam` (`0 < lam`), the `k`-th pair
`(gravityUnifCoord k, gravityGammaCoord k)` has law
`(TauCeti.Probability.uniformMeasure 0 1).prod (gammaMeasure 2 lam)`. -/
theorem hasLaw_gravityModelPair {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    HasLaw (fun ω ↦ (gravityUnifCoord k ω, gravityGammaCoord k ω))
      ((TauCeti.Probability.uniformMeasure 0 1).prod (gammaMeasure 2 lam))
      (gravityModelMeasure lam) := by
  have _ : IsProbabilityMeasure (gammaMeasure 2 lam) :=
    isProbabilityMeasure_gammaMeasure two_pos hlam
  rw [gravityModelMeasure_def]
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ (TauCeti.Probability.uniformMeasure 0 1).prod (gammaMeasure 2 lam)) k).hasLaw

/-- Under `gravityModelMeasure lam` (`0 < lam`), each `gravityUnifCoord k` has law
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasLaw_gravityUnifCoord {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    HasLaw (gravityUnifCoord k) (TauCeti.Probability.uniformMeasure 0 1)
      (gravityModelMeasure lam) := by
  have _ : IsProbabilityMeasure (gammaMeasure 2 lam) :=
    isProbabilityMeasure_gammaMeasure two_pos hlam
  exact MeasureTheory.measurePreserving_fst.fun_comp_hasLaw (hasLaw_gravityModelPair hlam k)

/-- Under `gravityModelMeasure lam` (`0 < lam`), each `gravityGammaCoord k` has law
`gammaMeasure 2 lam`. -/
theorem hasLaw_gravityGammaCoord {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    HasLaw (gravityGammaCoord k) (gammaMeasure 2 lam) (gravityModelMeasure lam) :=
  MeasureTheory.measurePreserving_snd.fun_comp_hasLaw (hasLaw_gravityModelPair hlam k)

/-- Under `gravityModelMeasure lam` (`0 < lam`), `gravityUnifCoord k` and `gravityGammaCoord k`
are independent for every `k : ℕ`. -/
theorem indepFun_gravityUnifCoord_gravityGammaCoord {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    IndepFun (gravityUnifCoord k) (gravityGammaCoord k) (gravityModelMeasure lam) := by
  have _ : IsProbabilityMeasure (gravityModelMeasure lam) :=
    isProbabilityMeasure_gravityModelMeasure_of_pos hlam
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_gravityUnifCoord hlam k) (hasLaw_gravityGammaCoord hlam k)).2
    (hasLaw_gravityModelPair hlam k)

/-- Under `gravityModelMeasure lam` (`0 < lam`), each product
`gravityUnifCoord k * gravityGammaCoord k` has law `expMeasure lam`. -/
theorem hasLaw_mul_gravityCoord_expMeasure {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    HasLaw (fun ω ↦ gravityUnifCoord k ω * gravityGammaCoord k ω)
      (expMeasure lam) (gravityModelMeasure lam) := by
  have _ : IsProbabilityMeasure (gravityModelMeasure lam) :=
    isProbabilityMeasure_gravityModelMeasure_of_pos hlam
  exact hasLaw_mul_uniform_gamma_two_expMeasure hlam
    (indepFun_gravityUnifCoord_gravityGammaCoord hlam k)
    (hasLaw_gravityUnifCoord hlam k) (hasLaw_gravityGammaCoord hlam k)

/-- On the canonical space `(gravityModelSpace, gravityModelMeasure lam)` (`0 < lam`, `0 < d`),
the rescaled sequence `W k ω = gravityUnifCoord k ω * gravityGammaCoord k ω / d ^ 2` is mutually
independent with common marginal law `expMeasure (lam * d ^ 2)`. -/
theorem iIndepFun_and_hasLaw_gravityModelBaseFlow {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d) :
    iIndepFun (fun k ω ↦ gravityUnifCoord k ω * gravityGammaCoord k ω / d ^ 2)
        (gravityModelMeasure lam) ∧
      ∀ k : ℕ, HasLaw (fun ω ↦ gravityUnifCoord k ω * gravityGammaCoord k ω / d ^ 2)
        (expMeasure (lam * d ^ 2)) (gravityModelMeasure lam) := by
  have _ : IsProbabilityMeasure (gravityModelMeasure lam) :=
    isProbabilityMeasure_gravityModelMeasure_of_pos hlam
  exact iIndepFun_and_hasLaw_mul_uniform_gamma_two_div_sq hlam hd
    (iIndepFun_gravityModelPair hlam) fun k ↦
      ⟨indepFun_gravityUnifCoord_gravityGammaCoord hlam k,
        hasLaw_gravityUnifCoord hlam k, hasLaw_gravityGammaCoord hlam k⟩

end GravitySequenceAndCanonicalSpace

end ProbabilityTheory

end Papers.arxiv_2111_05336
