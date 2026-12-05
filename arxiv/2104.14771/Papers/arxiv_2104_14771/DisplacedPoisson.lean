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

public import TauCeti.Probability.Distributions.Poisson.Support

/-!
# Displaced Poisson Distributions

This module develops the displaced Poisson probability distribution $\mathcal{P}(r, \xi)$ on `ℕ`
with rate `r : NNReal` and integer shift `ξ : ℕ`, defined as the pushforward of
`ProbabilityTheory.poissonMeasure r` under `(· + ξ)`.

## Main declarations

- `Papers.arxiv_2104_14771.displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_def`,
  `Papers.arxiv_2104_14771.instIsProbabilityMeasureDisplacedPoissonMeasure`:
  definition of $\mathcal{P}(r, \xi)$ as `(poissonMeasure r).map (· + ξ)` and its probability
  measure instance.
- `Papers.arxiv_2104_14771.displacedPoissonMeasure_shift_zero`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_rate_zero`:
  degenerate specializations $\mathcal{P}(r, 0) = \mathrm{Po}(r)$ and
  $\mathcal{P}(0, \xi) = \delta_\xi$.
- `Papers.arxiv_2104_14771.displacedPoissonMeasure_singleton_of_lt`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton_of_lt`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_singleton_of_le`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton_of_le`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_singleton`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_singleton_self`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton_self`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton_self_pos`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton_pos_of_le`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_singleton_ne_zero_iff`,
  `Papers.arxiv_2104_14771.support_displacedPoissonMeasure`:
  exact singleton probability mass formulas, positivity at and above the shift threshold, and
  topological support on `ℕ`.
- `Papers.arxiv_2104_14771.lintegral_id_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.integrable_natCast_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.integral_natCast_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.lintegral_displacedPoissonMeasure_of_hasLaw`,
  `Papers.arxiv_2104_14771.integrable_natCast_displacedPoissonMeasure_of_hasLaw`,
  `Papers.arxiv_2104_14771.integral_natCast_displacedPoissonMeasure_of_hasLaw`:
  exact expectation $\mathbb{E}[X] = r + \xi$ in `ENNReal` and `ℝ`, together with `HasLaw`
  transfer lemmas.
- `Papers.arxiv_2104_14771.integrable_pow_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.pgf_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.pgf_displacedPoissonMeasure_of_hasLaw`,
  `Papers.arxiv_2104_14771.hasLaw_add_const_poissonMeasure`:
  probability-generating function $t^\xi \exp(r(t - 1))$ on all of `ℝ` and shift construction.
- `Papers.arxiv_2104_14771.displacedPoissonMeasure_conv_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.hasLaw_add_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.hasLaw_fun_add_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.hasLaw_sum_displacedPoissonMeasure`:
  additive convolution closure
  $\mathcal{P}(r_1, \xi_1) * \mathcal{P}(r_2, \xi_2) = \mathcal{P}(r_1 + r_2, \xi_1 + \xi_2)$
  and closure of sums of independent displaced Poisson random variables.

## Source correspondence

Anchored to
`Bi-seasonal_discrete_time_risk_model_with_income_rate_two.tex`
(`arXiv:2104.14771v1`, Section 4, lines 829–836):
- Displaced Poisson distribution $\mathcal{P}(\lambda, \xi)$ and singleton PMF
  $\mathbb{P}(X = m) = e^{-\lambda} \lambda^{m - \xi} / (m - \xi)!$ for $m \ge \xi$:
  `Papers.arxiv_2104_14771.displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton_of_lt`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton_of_le`,
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_real_singleton`.
- Mean $\mathbb{E} X = \lambda + \xi$:
  `Papers.arxiv_2104_14771.integral_natCast_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.integral_natCast_displacedPoissonMeasure_of_hasLaw`.
- Independent sum closure $X + Y \sim \mathcal{P}(\lambda_1 + \lambda_2, \xi_1 + \xi_2)$:
  `Papers.arxiv_2104_14771.displacedPoissonMeasure_conv_displacedPoissonMeasure`,
  `Papers.arxiv_2104_14771.hasLaw_add_displacedPoissonMeasure`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_14771

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal Nat

/-! ### Definition and basic instances -/

/-- The displaced Poisson distribution $\mathcal{P}(r, \xi)$ on `ℕ` with rate `r : NNReal` and
integer shift `ξ : ℕ`, defined as the pushforward of `poissonMeasure r` along `(· + ξ)`. -/
noncomputable def displacedPoissonMeasure (r : NNReal) (ξ : ℕ) : Measure ℕ :=
  (poissonMeasure r).map (· + ξ)

/-- Defining pushforward formula for `displacedPoissonMeasure`. -/
theorem displacedPoissonMeasure_def (r : NNReal) (ξ : ℕ) :
    displacedPoissonMeasure r ξ = (poissonMeasure r).map (· + ξ) := (rfl)

/-- Shifting a Poisson distribution by `0` recovers the standard `poissonMeasure`. -/
@[simp, grind =]
theorem displacedPoissonMeasure_shift_zero (r : NNReal) :
    displacedPoissonMeasure r 0 = poissonMeasure r := by
  simp [displacedPoissonMeasure_def]

/-- A displaced Poisson distribution of rate `0` is the Dirac point mass at `ξ`. -/
@[simp, grind =]
theorem displacedPoissonMeasure_rate_zero (ξ : ℕ) :
    displacedPoissonMeasure 0 ξ = Measure.dirac ξ := by
  simp [displacedPoissonMeasure_def]

/-- Every displaced Poisson distribution is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureDisplacedPoissonMeasure (r : NNReal) (ξ : ℕ) :
    IsProbabilityMeasure (displacedPoissonMeasure r ξ) := by
  rw [displacedPoissonMeasure_def]
  infer_instance

/-! ### Singleton probability mass function and support -/

/-- A displaced Poisson distribution with shift `ξ` assigns zero measure to every singleton below
`ξ`. -/
@[simp, grind =]
theorem displacedPoissonMeasure_singleton_of_lt (r : NNReal) {m ξ : ℕ} (hm : m < ξ) :
    displacedPoissonMeasure r ξ {m} = 0 := by
  rw [displacedPoissonMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton m)]
  have hpre : (· + ξ) ⁻¹' ({m} : Set ℕ) = ∅ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hpre, measure_empty]

/-- A displaced Poisson distribution with shift `ξ` assigns zero real probability mass to every
singleton below `ξ`. -/
@[simp, grind =]
theorem displacedPoissonMeasure_real_singleton_of_lt (r : NNReal) {m ξ : ℕ} (hm : m < ξ) :
    (displacedPoissonMeasure r ξ).real {m} = 0 := by
  simp [measureReal_def, hm]

/-- For `ξ ≤ m`, the `ENNReal`-valued singleton mass of `displacedPoissonMeasure r ξ` at `m` is
`ENNReal.ofReal (exp (-r) * r ^ (m - ξ) / (m - ξ)!)`. -/
theorem displacedPoissonMeasure_singleton_of_le (r : NNReal) {m ξ : ℕ} (hm : ξ ≤ m) :
    displacedPoissonMeasure r ξ {m} =
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m - ξ) / ((m - ξ)! : ℝ)) := by
  rw [displacedPoissonMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton m)]
  have hpre : (· + ξ) ⁻¹' ({m} : Set ℕ) = {m - ξ} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hpre, poissonMeasure_singleton]

/-- For `ξ ≤ m`, the real-valued singleton mass of `displacedPoissonMeasure r ξ` at `m` is
`exp (-r) * r ^ (m - ξ) / (m - ξ)!`. -/
theorem displacedPoissonMeasure_real_singleton_of_le (r : NNReal) {m ξ : ℕ} (hm : ξ ≤ m) :
    (displacedPoissonMeasure r ξ).real {m} =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m - ξ) / ((m - ξ)! : ℝ) := by
  rw [measureReal_def, displacedPoissonMeasure_singleton_of_le r hm,
    ENNReal.toReal_ofReal (by positivity)]

/-- Combined `ENNReal`-valued singleton mass formula for `displacedPoissonMeasure r ξ`. -/
theorem displacedPoissonMeasure_singleton (r : NNReal) (ξ m : ℕ) :
    displacedPoissonMeasure r ξ {m} =
      if ξ ≤ m then ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m - ξ) / ((m - ξ)! : ℝ))
      else 0 := by
  split_ifs with hm
  · exact displacedPoissonMeasure_singleton_of_le r hm
  · exact displacedPoissonMeasure_singleton_of_lt r (Nat.lt_of_not_ge hm)

/-- Combined real-valued probability mass function of `displacedPoissonMeasure r ξ`:
`exp (-r) * r ^ (m - ξ) / (m - ξ)!` for `ξ ≤ m`, and `0` for `m < ξ`. -/
theorem displacedPoissonMeasure_real_singleton (r : NNReal) (ξ m : ℕ) :
    (displacedPoissonMeasure r ξ).real {m} =
      if ξ ≤ m then Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m - ξ) / ((m - ξ)! : ℝ) else 0 := by
  split_ifs with hm
  · exact displacedPoissonMeasure_real_singleton_of_le r hm
  · exact displacedPoissonMeasure_real_singleton_of_lt r (Nat.lt_of_not_ge hm)

/-- At the shift threshold `m = ξ`, the `ENNReal` mass of `displacedPoissonMeasure r ξ` is
`ENNReal.ofReal (exp (-r))`. -/
@[simp, grind =]
theorem displacedPoissonMeasure_singleton_self (r : NNReal) (ξ : ℕ) :
    displacedPoissonMeasure r ξ {ξ} = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  rw [displacedPoissonMeasure_singleton_of_le r le_rfl]
  simp

/-- At the shift threshold `m = ξ`, the real probability mass of `displacedPoissonMeasure r ξ` is
`exp (-r)`. -/
@[simp, grind =]
theorem displacedPoissonMeasure_real_singleton_self (r : NNReal) (ξ : ℕ) :
    (displacedPoissonMeasure r ξ).real {ξ} = Real.exp (-(r : ℝ)) := by
  rw [displacedPoissonMeasure_real_singleton_of_le r le_rfl]
  simp

/-- At the shift threshold `m = ξ`, the probability mass `(displacedPoissonMeasure r ξ).real {ξ}`
is strictly positive for every `r : NNReal` (including `r = 0`). -/
theorem displacedPoissonMeasure_real_singleton_self_pos (r : NNReal) (ξ : ℕ) :
    0 < (displacedPoissonMeasure r ξ).real {ξ} := by
  rw [displacedPoissonMeasure_real_singleton_self]
  exact Real.exp_pos _

/-- For positive rate `0 < r` and `ξ ≤ m`, the singleton probability mass
`(displacedPoissonMeasure r ξ).real {m}` is strictly positive. -/
theorem displacedPoissonMeasure_real_singleton_pos_of_le {r : NNReal} {m ξ : ℕ}
    (hr : 0 < r) (hm : ξ ≤ m) :
    0 < (displacedPoissonMeasure r ξ).real {m} := by
  rw [displacedPoissonMeasure_real_singleton_of_le r hm]
  positivity

/-- Characterization of the singletons carrying nonzero mass under `displacedPoissonMeasure r ξ`. -/
theorem displacedPoissonMeasure_singleton_ne_zero_iff (r : NNReal) (ξ m : ℕ) :
    displacedPoissonMeasure r ξ {m} ≠ 0 ↔ ξ ≤ m ∧ (r ≠ 0 ∨ m = ξ) := by
  rcases lt_or_ge m ξ with hm | hm
  · simp [hm, Nat.not_le_of_gt hm]
  · rw [displacedPoissonMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton m)]
    have hpre : (· + ξ) ⁻¹' ({m} : Set ℕ) = {m - ξ} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [hpre, TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
    have hsub : m - ξ = 0 ↔ m = ξ := by omega
    rw [hsub]
    exact (and_iff_right hm).symm

/-- The topological support of `displacedPoissonMeasure r ξ` on `ℕ` is `{ξ}` when `r = 0` and the
ray `Set.Ici ξ` when `r ≠ 0`. -/
@[simp, grind =]
theorem support_displacedPoissonMeasure (r : NNReal) (ξ : ℕ) :
    (displacedPoissonMeasure r ξ).support = if r = 0 then {ξ} else Set.Ici ξ := by
  by_cases hr : r = 0
  · subst r
    simp
  · simp only [hr, ↓reduceIte]
    ext m
    rw [Set.mem_Ici, Measure.mem_support_iff_forall]
    constructor
    · intro h
      by_contra hlt
      have hm : m < ξ := Nat.lt_of_not_ge hlt
      exact absurd (displacedPoissonMeasure_singleton_of_lt r hm)
        (h {m} (IsOpen.mem_nhds (isOpen_discrete {m}) rfl)).ne'
    · intro hm U hU
      have hne : displacedPoissonMeasure r ξ {m} ≠ 0 :=
        (displacedPoissonMeasure_singleton_ne_zero_iff r ξ m).mpr ⟨hm, Or.inl hr⟩
      exact (pos_iff_ne_zero.mpr hne).trans_le
        (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-! ### Expectation and integrability -/

private lemma integrable_natCast_poissonMeasure (r : NNReal) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one

private lemma lintegral_id_poissonMeasure (r : NNReal) :
    ∫⁻ n : ℕ, (n : ENNReal) ∂poissonMeasure r = (r : ENNReal) := by
  have hsum := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  simp only [Nat.descFactorial_one, pow_one] at hsum
  have hlint := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (f := fun k : ℕ ↦ (k : ℝ)) (fun k ↦ Nat.cast_nonneg k) r hsum
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] using hlint

/-- The lower Lebesgue integral of `(m : ENNReal)` against `displacedPoissonMeasure r ξ` is
`(r : ENNReal) + (ξ : ENNReal)`. -/
@[simp, grind =]
theorem lintegral_id_displacedPoissonMeasure (r : NNReal) (ξ : ℕ) :
    ∫⁻ m : ℕ, (m : ENNReal) ∂displacedPoissonMeasure r ξ = (r : ENNReal) + (ξ : ENNReal) := by
  rw [displacedPoissonMeasure_def, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [Nat.cast_add]
  rw [lintegral_add_right _ measurable_const, lintegral_id_poissonMeasure, lintegral_const,
    measure_univ, mul_one]

/-- The real cast `m ↦ (m : ℝ)` is integrable against `displacedPoissonMeasure r ξ`. -/
theorem integrable_natCast_displacedPoissonMeasure (r : NNReal) (ξ : ℕ) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (displacedPoissonMeasure r ξ) := by
  rw [displacedPoissonMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun k : ℕ ↦ ((k + ξ : ℕ) : ℝ)) (poissonMeasure r)
  simp_rw [Nat.cast_add]
  exact (integrable_natCast_poissonMeasure r).add (integrable_const (ξ : ℝ))

/-- The Bochner expectation of `displacedPoissonMeasure r ξ` is `(r : ℝ) + (ξ : ℝ)`. -/
@[simp, grind =]
theorem integral_natCast_displacedPoissonMeasure (r : NNReal) (ξ : ℕ) :
    ∫ m : ℕ, (m : ℝ) ∂displacedPoissonMeasure r ξ = (r : ℝ) + (ξ : ℝ) := by
  rw [displacedPoissonMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Nat.cast_add]
  rw [integral_add (integrable_natCast_poissonMeasure r) (integrable_const (ξ : ℝ)),
    TauCeti.Probability.integral_natCast_poissonMeasure, integral_const, probReal_univ, one_smul]

/-- If `X : Ω → ℕ` has law `displacedPoissonMeasure r ξ` under `P`, then its `ENNReal` expectation
is `(r : ENNReal) + (ξ : ENNReal)`. -/
theorem lintegral_displacedPoissonMeasure_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {r : NNReal} {ξ : ℕ}
    (hX : HasLaw X (displacedPoissonMeasure r ξ) P) :
    ∫⁻ ω, (X ω : ENNReal) ∂P = (r : ENNReal) + (ξ : ENNReal) := by
  simpa using (hX.lintegral_comp (f := fun m : ℕ ↦ (m : ENNReal)) (by fun_prop)).trans
    (lintegral_id_displacedPoissonMeasure r ξ)

/-- If `X : Ω → ℕ` has law `displacedPoissonMeasure r ξ` under `P`, then `ω ↦ (X ω : ℝ)` is
integrable under `P`. -/
theorem integrable_natCast_displacedPoissonMeasure_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {r : NNReal} {ξ : ℕ}
    (hX : HasLaw X (displacedPoissonMeasure r ξ) P) :
    Integrable (fun ω ↦ (X ω : ℝ)) P :=
  hX.integrable_comp (integrable_natCast_displacedPoissonMeasure r ξ)

/-- If `X : Ω → ℕ` has law `displacedPoissonMeasure r ξ` under `P`, then its real expectation is
`(r : ℝ) + (ξ : ℝ)`. -/
theorem integral_natCast_displacedPoissonMeasure_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {r : NNReal} {ξ : ℕ}
    (hX : HasLaw X (displacedPoissonMeasure r ξ) P) :
    ∫ ω, (X ω : ℝ) ∂P = (r : ℝ) + (ξ : ℝ) := by
  simpa using (hX.integral_comp (f := fun m : ℕ ↦ (m : ℝ)) (by fun_prop)).trans
    (integral_natCast_displacedPoissonMeasure r ξ)

/-! ### Probability-generating function and convolution closure -/

/-- Every geometric power `m ↦ t ^ m` is integrable against `displacedPoissonMeasure r ξ` for any
real argument `t : ℝ`. -/
theorem integrable_pow_displacedPoissonMeasure (r : NNReal) (ξ : ℕ) (t : ℝ) :
    Integrable (fun m : ℕ ↦ t ^ m) (displacedPoissonMeasure r ξ) := by
  rw [displacedPoissonMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun k : ℕ ↦ t ^ (k + ξ)) (poissonMeasure r)
  rw [integrable_poissonMeasure_iff]
  have hsum := (TauCeti.Probability.hasSum_pow_poissonMeasure r |t|).summable.mul_right (|t| ^ ξ)
  refine hsum.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_pow, pow_add, mul_assoc]

/-- The probability-generating function of `displacedPoissonMeasure r ξ` at `t : ℝ` is
`t ^ ξ * exp (r * (t - 1))`. -/
@[simp, grind =]
theorem pgf_displacedPoissonMeasure (r : NNReal) (ξ : ℕ) (t : ℝ) :
    pgf id (displacedPoissonMeasure r ξ) t = t ^ ξ * Real.exp ((r : ℝ) * (t - 1)) := by
  rw [pgf_def, displacedPoissonMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq, pow_add]
  simp_rw [mul_comm (t ^ _) (t ^ ξ)]
  rw [integral_const_mul, ← TauCeti.Probability.pgf_poissonMeasure r t, pgf_def]
  simp only [id_eq]

/-- If `X : Ω → ℕ` has law `displacedPoissonMeasure r ξ` under `P`, then its probability-generating
function at `t : ℝ` is `t ^ ξ * exp (r * (t - 1))`. -/
theorem pgf_displacedPoissonMeasure_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {r : NNReal} {ξ : ℕ}
    (hX : HasLaw X (displacedPoissonMeasure r ξ) P) (t : ℝ) :
    pgf X P t = t ^ ξ * Real.exp ((r : ℝ) * (t - 1)) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq hX, pgf_displacedPoissonMeasure]

/-- Shifting a Poisson random variable of rate `r` by a constant `ξ : ℕ` yields a random variable
with law `displacedPoissonMeasure r ξ`. -/
theorem hasLaw_add_const_poissonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {r : NNReal}
    (hX : HasLaw X (poissonMeasure r) P) (ξ : ℕ) :
    HasLaw (fun ω ↦ X ω + ξ) (displacedPoissonMeasure r ξ) P := by
  rw [displacedPoissonMeasure_def]
  exact (hasLaw_map (P := poissonMeasure r) (X := (· + ξ)) (by fun_prop)).fun_comp hX

/-- Additive convolution of two displaced Poisson distributions adds both their rates and their
shifts: $\mathcal{P}(r_1, \xi_1) * \mathcal{P}(r_2, \xi_2) = \mathcal{P}(r_1 + r_2, \xi_1 + \xi_2)$.
-/
@[simp, grind =]
theorem displacedPoissonMeasure_conv_displacedPoissonMeasure (r₁ r₂ : NNReal) (ξ₁ ξ₂ : ℕ) :
    displacedPoissonMeasure r₁ ξ₁ ∗ displacedPoissonMeasure r₂ ξ₂ =
      displacedPoissonMeasure (r₁ + r₂) (ξ₁ + ξ₂) := by
  refine measure_eq_of_pgf_eqOn fun t ht ↦ ?_
  have hle : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  rw [Measure.pgf_conv_of_abs_le_one _ _ hle, pgf_displacedPoissonMeasure,
    pgf_displacedPoissonMeasure, pgf_displacedPoissonMeasure, pow_add, NNReal.coe_add, add_mul,
    Real.exp_add]
  ring

/-- The sum `X + Y` of two independent displaced Poisson random variables with parameters
`(r₁, ξ₁)` and `(r₂, ξ₂)` has law `displacedPoissonMeasure (r₁ + r₂) (ξ₁ + ξ₂)`. -/
theorem hasLaw_add_displacedPoissonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {r₁ r₂ : NNReal} {ξ₁ ξ₂ : ℕ} {X Y : Ω → ℕ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (displacedPoissonMeasure r₁ ξ₁) P)
    (hY : HasLaw Y (displacedPoissonMeasure r₂ ξ₂) P) :
    HasLaw (X + Y) (displacedPoissonMeasure (r₁ + r₂) (ξ₁ + ξ₂)) P := by
  rw [← displacedPoissonMeasure_conv_displacedPoissonMeasure]
  exact hXY.hasLaw_add hX hY

/-- Pointwise form of `hasLaw_add_displacedPoissonMeasure` for `fun ω ↦ X ω + Y ω`. -/
theorem hasLaw_fun_add_displacedPoissonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {r₁ r₂ : NNReal} {ξ₁ ξ₂ : ℕ} {X Y : Ω → ℕ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (displacedPoissonMeasure r₁ ξ₁) P)
    (hY : HasLaw Y (displacedPoissonMeasure r₂ ξ₂) P) :
    HasLaw (fun ω ↦ X ω + Y ω) (displacedPoissonMeasure (r₁ + r₂) (ξ₁ + ξ₂)) P :=
  hasLaw_add_displacedPoissonMeasure hXY hX hY

/-- The sum of a finite independent family of displaced Poisson random variables is displaced
Poisson with rate equal to the sum of the rates and shift equal to the sum of the shifts. -/
theorem hasLaw_sum_displacedPoissonMeasure {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℕ} {r : ι → NNReal} {ξ : ι → ℕ} {s : Finset ι}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (displacedPoissonMeasure (r i) (ξ i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω)
      (displacedPoissonMeasure (∑ i ∈ s, r i) (∑ i ∈ s, ξ i)) P := by
  classical
  let _ := hindep.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i hi ↦ (hlaw i hi).aemeasurable
  refine ⟨hmeas, measure_eq_of_pgf_eqOn fun t ht ↦ ?_⟩
  rw [pgf_map hmeas]
  have hsum := iIndepFun.pgf_sum_of_abs_le_one hindep s
    (fun i hi ↦ (hlaw i hi).aemeasurable) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  have hfun : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by
    funext ω
    exact (Finset.sum_apply ω s X).symm
  rw [hfun, hsum, Finset.prod_congr rfl fun i hi ↦
    pgf_displacedPoissonMeasure_of_hasLaw (hlaw i hi) t]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, ← Finset.sum_mul,
    ← NNReal.coe_sum, pgf_displacedPoissonMeasure]

end Papers.arxiv_2104_14771
