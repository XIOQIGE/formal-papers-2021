module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Inés Samengo,
   "Inferring a property of a large system from a small number of samples", arXiv:2112.00671
   (v1), https://arxiv.org/abs/2112.00671, DOI: https://doi.org/10.3390/e24010125. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerIntegral
public import Papers.arxiv_2112_00671.FactorizedBivariate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Marginal Probability Estimation via Confluent Hypergeometric Functions

This module formalizes Section 3.1 (`sect:marginal`, Eqs. 18–21) of Damián G. Hernández and Inés
Samengo, *Inferring a property of a large system from a small number of samples*
(`arXiv:2112.00671v1`).

## Main declarations

- `marginalProb`: Marginal probability `q₁(q) = k⁻¹ ∑_x q_{1|x}` of `y = 1` in the equiprobable
  bivariate model (`template.tex:398`).
- `oneDimFactorPartition_id_eq_kummer` and `oneDimFactorMean_id_eq_kummer`: Closed-form confluent
  hypergeometric evaluations of the 1D partition function and posterior expectation via Kummer's
  integral representation.
- `priorPartition_marginalProb_eq`, `maxEntPrior_marginalProb_eq_withDensity`,
  `priorMean_marginalProb_eq`, and `strictMono_priorMean_marginalProb`: Prior partition function
  `₁F₁(1; 2; β / k)^k`, factorized maximum-entropy prior density (Eq. 18 / `eq12:priorq1`), and
  strict monotonicity of `β ↦ ⟨q₁ | β⟩`.
- `paperMarginalPosteriorDensity`, `integral_paperMarginalPosteriorDensity_ne_one`,
  `exists_not_normalized_paperMarginalPosteriorDensity`, `paperMarginalPartition`,
  `exists_paperMarginalPartition_ne_posteriorPartition`, `repairedMarginalPosteriorDensity`,
  `integral_repairedMarginalPosteriorDensity`, and `maxEntPosterior_marginalProb_eq_withDensity`:
  Formal counterexample and sharp Beta-prefactor repair for Eq. (19) (`eq13:posteriorq1x`) and the
  partition function formula (`template.tex:414,418`).
- `memberPosteriorMean_marginalProb_eq`: Exact confluent hypergeometric formula for the member
  posterior mean `⟨q₁ | n, β⟩` (Eq. 20 / `eq14:guessq1`).
- `memberPosteriorMean_eq_priorMean_marginalProb_iff`,
  `memberPosteriorMean_marginalProb_eq_empirical_of_eq_priorMean`, and
  `existsUnique_peak_marginalLikelihood_marginalProb_of_no_coincidences`: No-coincidence marginal
  likelihood equilibrium (Eq. 21 / `eq15:solq1peak`), unique global maximization, and exact
  recovery of the unbiased plug-in estimator `f₁ = n₁ / n`.

## Source correspondence

- Section 3.1 (`template.tex:398`, `eq12:priorq1`): `marginalProb`,
  `priorPartition_marginalProb_eq`, `maxEntPrior_marginalProb_eq_withDensity`,
  `priorMean_marginalProb_eq`.
- Section 3.1 (`eq13:posteriorq1x`, `template.tex:414,418`): `paperMarginalPosteriorDensity`,
  `integral_paperMarginalPosteriorDensity_ne_one`, `paperMarginalPartition`,
  `posteriorPartition_marginalProb_eq`, `repairedMarginalPosteriorDensity`,
  `integral_repairedMarginalPosteriorDensity`, `maxEntPosterior_marginalProb_eq_withDensity`.
- Section 3.1 (`eq14:guessq1`): `memberPosteriorMean_marginalProb_eq`.
- Section 3.1 (`eq15:solq1peak`): `memberPosteriorMean_eq_priorMean_marginalProb_iff`,
  `memberPosteriorMean_marginalProb_eq_empirical_of_eq_priorMean`,
  `existsUnique_peak_marginalLikelihood_marginalProb_of_no_coincidences`.

## Formalization Notes

- **Eq. (19) (`eq13:posteriorq1x`, `template.tex:414`) and partition function
  (`template.tex:418`)**:
  The paper omits the Beta normalizing factor
  `B(n_{1x} + 1, n_{0x} + 1) = n_{1x}! n_{0x}! / (n_x + 1)!` in the denominator of Eq. (19) and
  in each factor of `Z(n, β)`. Whenever `n_x ≥ 1` (e.g. `n_{1x} = 1, n_{0x} = 0`), the written
  density integrates to `n_{1x}! n_{0x}! / (n_x + 1)! < 1` rather than `1`. Because this Beta
  factor is independent of `β`, it cancels out in Eq. (20) and in
  `∂_β log(Z(n, β) / Z₀(β))` for Eq. (21).
-/

public section

namespace Papers.arxiv_2112_00671

open Filter MeasureTheory ProbabilityTheory SpecialFunctions
open scoped ENNReal NNReal Topology SpecialFunctions

section MarginalDefinitionsAndKummer

/-- Marginal probability `q₁(q) = k⁻¹ ∑_x q_{1|x}` of `y = 1` in the equiprobable bivariate
system (`template.tex:398`). -/
noncomputable def marginalProb (k : ℕ) (q : Fin k → ℝ) : ℝ :=
  additiveProperty (k := k) id q

/-- Definitional unfolding of `marginalProb`. -/
theorem marginalProb_def (k : ℕ) (q : Fin k → ℝ) :
    marginalProb k q = additiveProperty id q := by rfl

/-- Explicit average formula `q₁(q) = k⁻¹ ∑_x q_{1|x}` (`template.tex:398`). -/
theorem marginalProb_eq_avg (k : ℕ) (q : Fin k → ℝ) :
    marginalProb k q = (k : ℝ)⁻¹ * ∑ x : Fin k, q x := by
  rw [marginalProb_def, additiveProperty_def]
  rfl

/-- Kummer integral evaluation of the 1D marginal-probability partition function:
`Z_{id}(a, b, γ) = (a! b! / (a + b + 1)!) * ₁F₁(a + 1; a + b + 2; γ)`. -/
theorem oneDimFactorPartition_id_eq_kummer (a b : ℕ) (γ : ℝ) :
    oneDimFactorPartition id a b γ =
      (((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ)) *
        ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ := by
  rw [oneDimFactorPartition_def, unitIntervalMeasure_def]
  simpa only [id_eq] using integral_Icc_pow_mul_one_sub_pow_mul_exp a b γ

/-- For `(a, b) = (0, 0)`, `Z_{id}(0, 0, γ) = ₁F₁(1; 2; γ)`. -/
theorem oneDimFactorPartition_id_zero_zero (γ : ℝ) :
    oneDimFactorPartition id 0 0 γ = ₁F₁ (1 : ℝ) (2 : ℝ) γ := by
  have h := oneDimFactorPartition_id_eq_kummer 0 0 γ
  norm_num at h
  exact h

/-- Closed-form confluent hypergeometric ratio for the 1D marginal-probability expectation:
`oneDimFactorMean id a b γ =
  ((a + 1) / (a + b + 2)) * (₁F₁(a + 2; a + b + 3; γ) / ₁F₁(a + 1; a + b + 2; γ))`. -/
theorem oneDimFactorMean_id_eq_kummer (a b : ℕ) (γ : ℝ) :
    oneDimFactorMean id a b γ =
      (((a + 1 : ℕ) : ℝ) / ((a + b + 2 : ℕ) : ℝ)) *
        (₁F₁ ((a + 2 : ℕ) : ℝ) ((a + b + 3 : ℕ) : ℝ) γ /
          ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ) := by
  have hnum :
      (∫ t, id t * (t ^ a * (1 - t) ^ b * Real.exp (γ * id t)) ∂unitIntervalMeasure) =
        oneDimFactorPartition id (a + 1) b γ := by
    rw [oneDimFactorPartition_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [id_eq]
    ring
  rw [oneDimFactorMean_def, hnum,
    oneDimFactorPartition_id_eq_kummer (a + 1) b γ,
    oneDimFactorPartition_id_eq_kummer a b γ]
  have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb_ne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hab1_ne : (((a + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
  have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hab2_ne : ((a + b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hF_ne : ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ ≠ 0 :=
    (confluentHypergeometric_nat_succ_pos a b γ).ne'
  have hfa1 : (((a + 1).factorial : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfab2 : (((a + 1 + b + 1).factorial : ℕ) : ℝ) =
      ((a + b + 2 : ℕ) : ℝ) * (((a + b + 1).factorial : ℕ) : ℝ) := by
    rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  push_cast
  rw [hfa1, hfab2,
    show (a : ℝ) + 1 + 1 = (a : ℝ) + 2 by ring,
    show (a : ℝ) + 1 + (b : ℝ) + 2 = (a : ℝ) + (b : ℝ) + 3 by ring]
  field_simp [ha_ne, hb_ne, hab1_ne, ha1_ne, hab2_ne, hF_ne]
  push_cast
  ring

/-- For `(a, b) = (0, 0)`, `oneDimFactorMean id 0 0 γ = ₁F₁(2; 3; γ) / (2 * ₁F₁(1; 2; γ))`. -/
theorem oneDimFactorMean_id_zero_zero (γ : ℝ) :
    oneDimFactorMean id 0 0 γ =
      ₁F₁ (2 : ℝ) (3 : ℝ) γ / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) γ) := by
  have h := oneDimFactorMean_id_eq_kummer 0 0 γ
  norm_num at h
  rw [h]
  ring

/-- Prior partition function for marginal probability: `Z₀(β) = ₁F₁(1; 2; β / k)^k`. -/
theorem priorPartition_marginalProb_eq (k : ℕ) (β : ℝ) :
    priorPartition (unitCubeMeasure k) (marginalProb k) β =
      (₁F₁ (1 : ℝ) (2 : ℝ) (β / k)) ^ k := by
  change priorPartition (unitCubeMeasure k) (additiveProperty id) β = _
  rw [priorPartition_additiveProperty_eq_prod, oneDimFactorPartition_id_zero_zero]

/-- Factorized density representation of the maximum-entropy prior for marginal probability
(Eq. 18 / `eq12:priorq1`):
`p(q | β) = ∏_x exp((β / k) q_x) / ₁F₁(1; 2; β / k)`. -/
theorem maxEntPrior_marginalProb_eq_withDensity (k : ℕ) (β : ℝ) :
    maxEntPrior (unitCubeMeasure k) (marginalProb k) β =
      (unitCubeMeasure k).withDensity fun q ↦ ENNReal.ofReal
        (∏ x : Fin k, Real.exp ((β / k) * q x) / ₁F₁ (1 : ℝ) (2 : ℝ) (β / k)) := by
  ext s hs
  rw [maxEntPrior_def, tilted_apply' _ _ hs, withDensity_apply _ hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards with q
  congr 1
  have hZ0 : ∫ y, Real.exp (β * marginalProb k y) ∂(unitCubeMeasure k) =
      (₁F₁ (1 : ℝ) (2 : ℝ) (β / k)) ^ k := by
    rw [← priorPartition_eq_integral, priorPartition_marginalProb_eq]
  have hexp : Real.exp (β * marginalProb k q) =
      ∏ x : Fin k, Real.exp ((β / k) * q x) := by
    rw [marginalProb_eq_avg, ← mul_assoc, ← div_eq_mul_inv, Finset.mul_sum, Real.exp_sum]
  rw [hZ0, hexp, Finset.prod_div_distrib]
  simp

/-- Prior mean of the marginal probability (for `k > 0`):
`⟨q₁ | β⟩ = ₁F₁(2; 3; β / k) / (2 * ₁F₁(1; 2; β / k))`. -/
theorem priorMean_marginalProb_eq {k : ℕ} (hk : 0 < k) (β : ℝ) :
    priorMean (unitCubeMeasure k) (marginalProb k) β =
      ₁F₁ (2 : ℝ) (3 : ℝ) (β / k) / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) (β / k)) := by
  change priorMean (unitCubeMeasure k) (additiveProperty id) β = _
  rw [priorMean_additiveProperty_eq_oneDim hk continuousOn_id β,
    oneDimFactorMean_id_zero_zero]

/-- Strict monotonicity of `β ↦ ⟨q₁ | β⟩` on `ℝ` (for `k > 0`). -/
theorem strictMono_priorMean_marginalProb {k : ℕ} (hk : 0 < k) :
    StrictMono (priorMean (unitCubeMeasure k) (marginalProb k)) := by
  intro β₁ β₂ hβ
  rw [priorMean_marginalProb_eq hk β₁, priorMean_marginalProb_eq hk β₂]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact strictMono_confluentHypergeometric_one_two_ratio (div_lt_div_of_pos_right hβ hk_pos)

end MarginalDefinitionsAndKummer

section Eq19NormalizationAndRepair

/-- The literal unnormalized 1D posterior density written in Eq. (19) (`eq13:posteriorq1x`,
`template.tex:414`), which omits the Beta factor `a! b! / (a + b + 1)!`. -/
noncomputable def paperMarginalPosteriorDensity (a b : ℕ) (γ t : ℝ) : ℝ :=
  t ^ a * (1 - t) ^ b * Real.exp (γ * t) /
    ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ

/-- Definitional unfolding of `paperMarginalPosteriorDensity`. -/
theorem paperMarginalPosteriorDensity_def (a b : ℕ) (γ t : ℝ) :
    paperMarginalPosteriorDensity a b γ t =
      t ^ a * (1 - t) ^ b * Real.exp (γ * t) /
        ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ := by rfl

/-- The literal partition function formula written at `template.tex:418`:
`Z_paper(n, β) = ∏_x ₁F₁(n_{1x} + 1; n_x + 2; β / k)`. -/
noncomputable def paperMarginalPartition {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) : ℝ :=
  ∏ x : Fin k, ₁F₁ ((n₁ x + 1 : ℕ) : ℝ) ((n₁ x + n₀ x + 2 : ℕ) : ℝ) (β / k)

/-- Definitional unfolding of `paperMarginalPartition`. -/
theorem paperMarginalPartition_def {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    paperMarginalPartition n₁ n₀ β =
      ∏ x : Fin k, ₁F₁ ((n₁ x + 1 : ℕ) : ℝ) ((n₁ x + n₀ x + 2 : ℕ) : ℝ) (β / k) := by rfl

/-- Exact integral of the written Eq. (19) density over `[0, 1]`:
`∫ t, paperMarginalPosteriorDensity a b γ t ∂unitIntervalMeasure = a! b! / (a + b + 1)!`. -/
theorem integral_paperMarginalPosteriorDensity (a b : ℕ) (γ : ℝ) :
    ∫ t, paperMarginalPosteriorDensity a b γ t ∂unitIntervalMeasure =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  have heq : (fun t ↦ paperMarginalPosteriorDensity a b γ t) =
      fun t ↦ (t ^ a * (1 - t) ^ b * Real.exp (γ * t)) /
        ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ :=
    funext (paperMarginalPosteriorDensity_def a b γ)
  have hpart : (∫ t, t ^ a * (1 - t) ^ b * Real.exp (γ * t) ∂unitIntervalMeasure) =
      oneDimFactorPartition id a b γ := by
    rw [oneDimFactorPartition_def]
    rfl
  rw [heq, integral_div, hpart, oneDimFactorPartition_id_eq_kummer a b γ]
  have hF_ne : ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ ≠ 0 :=
    (confluentHypergeometric_nat_succ_pos a b γ).ne'
  rw [mul_div_cancel_right₀ _ hF_ne]

/-- Refutation of Eq. (19) (`eq13:posteriorq1x`) normalization: whenever `a + b ≥ 1`, the written
density fails to integrate to `1` on `[0, 1]`. -/
theorem integral_paperMarginalPosteriorDensity_ne_one {a b : ℕ} (hab : 1 ≤ a + b) (γ : ℝ) :
    ∫ t, paperMarginalPosteriorDensity a b γ t ∂unitIntervalMeasure ≠ 1 := by
  rw [integral_paperMarginalPosteriorDensity]
  have hchoose : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
    rw [← mul_assoc]
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ a + b)
  have hchoose_pos : 1 ≤ (a + b).choose a := Nat.choose_pos (by omega)
  have hle : a.factorial * b.factorial ≤ (a + b).factorial := by nlinarith
  have hlt : a.factorial * b.factorial < (a + b + 1).factorial := by
    rw [Nat.factorial_succ]
    have hpos : 0 < (a + b).factorial := Nat.factorial_pos _
    nlinarith
  have hlt_real : ((a.factorial * b.factorial : ℕ) : ℝ) <
      (((a + b + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hden_pos : (0 : ℝ) < (((a + b + 1).factorial : ℕ) : ℝ) := by positivity
  exact ((div_lt_one hden_pos).mpr hlt_real).ne

/-- Concrete single-sample counterexample to Eq. (19) (`a = 1, b = 0, γ = 0`): the integral
equals `1 / 2 ≠ 1`. -/
theorem exists_not_normalized_paperMarginalPosteriorDensity :
    ∃ (a b : ℕ) (γ : ℝ),
      ∫ t, paperMarginalPosteriorDensity a b γ t ∂unitIntervalMeasure ≠ 1 :=
  ⟨1, 0, 0, integral_paperMarginalPosteriorDensity_ne_one (by omega) 0⟩

/-- Exact posterior partition function for marginal probability, including the Beta prefactors:
`Z(n, β) = ∏_x (n_{1x}! n_{0x}! / (n_x + 1)!) * ₁F₁(n_{1x} + 1; n_x + 2; β / k)`. -/
theorem posteriorPartition_marginalProb_eq {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (marginalProb k) β =
      ∏ x : Fin k,
        (((n₁ x).factorial * (n₀ x).factorial : ℕ) : ℝ) /
          (((n₁ x + n₀ x + 1).factorial : ℕ) : ℝ) *
        ₁F₁ ((n₁ x + 1 : ℕ) : ℝ) ((n₁ x + n₀ x + 2 : ℕ) : ℝ) (β / k) := by
  change posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
    (additiveProperty id) β = _
  rw [posteriorPartition_additiveProperty_eq_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  exact oneDimFactorPartition_id_eq_kummer (n₁ x) (n₀ x) (β / k)

/-- Concrete counterexample showing the partition function formula `paperMarginalPartition` at
`template.tex:418` differs from the true posterior partition function `posteriorPartition`. -/
theorem exists_paperMarginalPartition_ne_posteriorPartition :
    ∃ (k : ℕ) (n₁ n₀ : Fin k → ℕ) (β : ℝ),
      paperMarginalPartition n₁ n₀ β ≠
        posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (marginalProb k) β := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 0, 0, ?_⟩
  rw [paperMarginalPartition_def, posteriorPartition_marginalProb_eq]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    zero_div, confluentHypergeometric_zero]
  norm_num

/-- Sharp repair of the 1D posterior density in Eq. (19) (`eq13:posteriorq1x`), restoring the
missing Beta normalizing factor `(a + b + 1)! / (a! b!)`. -/
noncomputable def repairedMarginalPosteriorDensity (a b : ℕ) (γ t : ℝ) : ℝ :=
  ((((a + b + 1).factorial : ℕ) : ℝ) / ((a.factorial * b.factorial : ℕ) : ℝ)) *
    (t ^ a * (1 - t) ^ b * Real.exp (γ * t) /
      ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ)

/-- Definitional unfolding of `repairedMarginalPosteriorDensity`. -/
theorem repairedMarginalPosteriorDensity_def (a b : ℕ) (γ t : ℝ) :
    repairedMarginalPosteriorDensity a b γ t =
      ((((a + b + 1).factorial : ℕ) : ℝ) / ((a.factorial * b.factorial : ℕ) : ℝ)) *
        (t ^ a * (1 - t) ^ b * Real.exp (γ * t) /
          ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ) := by rfl

/-- Nonnegativity of `repairedMarginalPosteriorDensity` on `[0, 1]`. -/
theorem repairedMarginalPosteriorDensity_nonneg {a b : ℕ} (γ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ repairedMarginalPosteriorDensity a b γ t := by
  rw [repairedMarginalPosteriorDensity_def]
  have h1 : (0 : ℝ) ≤ (((a + b + 1).factorial : ℕ) : ℝ) /
      ((a.factorial * b.factorial : ℕ) : ℝ) := by positivity
  have h2 : 0 ≤ t ^ a * (1 - t) ^ b * Real.exp (γ * t) :=
    mul_nonneg (mul_nonneg (pow_nonneg ht.1 a) (pow_nonneg (sub_nonneg.mpr ht.2) b))
      (Real.exp_pos _).le
  have h3 : 0 < ₁F₁ ((a + 1 : ℕ) : ℝ) ((a + b + 2 : ℕ) : ℝ) γ :=
    confluentHypergeometric_nat_succ_pos a b γ
  exact mul_nonneg h1 (div_nonneg h2 h3.le)

/-- Normalization of `repairedMarginalPosteriorDensity`: its integral over `[0, 1]` equals `1`
for all `a, b : ℕ` and `γ : ℝ`. -/
theorem integral_repairedMarginalPosteriorDensity (a b : ℕ) (γ : ℝ) :
    ∫ t, repairedMarginalPosteriorDensity a b γ t ∂unitIntervalMeasure = 1 := by
  have heq : (fun t ↦ repairedMarginalPosteriorDensity a b γ t) =
      fun t ↦ ((((a + b + 1).factorial : ℕ) : ℝ) / ((a.factorial * b.factorial : ℕ) : ℝ)) *
        paperMarginalPosteriorDensity a b γ t := by
    ext t
    rw [repairedMarginalPosteriorDensity_def, paperMarginalPosteriorDensity_def]
  rw [heq, integral_const_mul, integral_paperMarginalPosteriorDensity]
  have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb_ne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hab1_ne : (((a + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
  push_cast
  field_simp [ha_ne, hb_ne, hab1_ne]

/-- Exact product density representation of the posterior measure for marginal probability using the
repaired 1D posterior densities. -/
theorem maxEntPosterior_marginalProb_eq_withDensity {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    maxEntPosterior (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (marginalProb k) β =
      (unitCubeMeasure k).withDensity fun q ↦ ENNReal.ofReal
        (∏ x : Fin k, repairedMarginalPosteriorDensity (n₁ x) (n₀ x) (β / k) (q x)) := by
  ext s hs
  have hF_meas : Measurable (marginalProb k) := by
    have h : marginalProb k = fun q : Fin k → ℝ ↦ (k : ℝ)⁻¹ * ∑ x : Fin k, q x :=
      funext (marginalProb_eq_avg k)
    rw [h]
    exact measurable_const.mul (Finset.measurable_sum _ fun x _ ↦ measurable_pi_apply x)
  rw [maxEntPosterior_def, tilted_apply' _ _ hs, weightedBaseMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul (unitCubeMeasure k)
      (measurable_bivariateLikelihood n₁ n₀).ennreal_ofReal
      ((hF_meas.const_mul β).exp.div_const _).ennreal_ofReal hs,
    withDensity_apply _ hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_mem_Icc_unitCubeMeasure k] with q hq
  simp only [Pi.mul_apply]
  have hZ_eq : ∫ y, Real.exp (β * marginalProb k y)
      ∂((unitCubeMeasure k).withDensity fun z ↦ ENNReal.ofReal (bivariateLikelihood n₁ n₀ z)) =
      posteriorPartition (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (marginalProb k) β := by
    rw [posteriorPartition_def, mgf, weightedBaseMeasure_def]
  rw [hZ_eq, ← ENNReal.ofReal_mul (bivariateLikelihood_nonneg n₁ n₀ hq)]
  congr 1
  rw [mul_div_assoc', mul_comm (bivariateLikelihood n₁ n₀ q),
    posteriorPartition_marginalProb_eq]
  have hexp : Real.exp (β * marginalProb k q) =
      ∏ x : Fin k, Real.exp ((β / k) * q x) := by
    rw [marginalProb_eq_avg, ← mul_assoc, ← div_eq_mul_inv, Finset.mul_sum, Real.exp_sum]
  rw [hexp, bivariateLikelihood_def, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [repairedMarginalPosteriorDensity_def]
  have ha_ne : ((n₁ x).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb_ne : ((n₀ x).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hab1_ne : (((n₁ x + n₀ x + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hF_ne : ₁F₁ ((n₁ x + 1 : ℕ) : ℝ) ((n₁ x + n₀ x + 2 : ℕ) : ℝ) (β / k) ≠ 0 :=
    (confluentHypergeometric_nat_succ_pos (n₁ x) (n₀ x) (β / k)).ne'
  push_cast
  field_simp [ha_ne, hb_ne, hab1_ne, hF_ne]

end Eq19NormalizationAndRepair

section PosteriorMeanAndPeakRecovery

/-- Exact member posterior mean formula for marginal probability (Eq. 20 / `eq14:guessq1`):
`⟨q₁ | n, β⟩ =
  k⁻¹ ∑_x ((n_{1x} + 1) / (n_x + 2)) * (₁F₁(n_{1x} + 2; n_x + 3; β / k) / ₁F₁(n_{1x} + 1; n_x +
    2; β / k))`. -/
theorem memberPosteriorMean_marginalProb_eq {k : ℕ} (n₁ n₀ : Fin k → ℕ) (β : ℝ) :
    memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (marginalProb k) β =
      (k : ℝ)⁻¹ * ∑ x : Fin k,
        (((n₁ x + 1 : ℕ) : ℝ) / ((n₁ x + n₀ x + 2 : ℕ) : ℝ)) *
          (₁F₁ ((n₁ x + 2 : ℕ) : ℝ) ((n₁ x + n₀ x + 3 : ℕ) : ℝ) (β / k) /
            ₁F₁ ((n₁ x + 1 : ℕ) : ℝ) ((n₁ x + n₀ x + 2 : ℕ) : ℝ) (β / k)) := by
  change memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
    (additiveProperty id) β = _
  rw [memberPosteriorMean_additiveProperty_eq_avg n₁ n₀ continuousOn_id β]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact oneDimFactorMean_id_eq_kummer (n₁ x) (n₀ x) (β / k)

/-- Exact difference between posterior and prior member estimates in the no-coincidence regime
(`∀ x, n_{1x} + n_{0x} ≤ 1`). -/
theorem memberPosteriorMean_sub_priorMean_marginalProb_of_no_coincidences
    {k : ℕ} (hk : 0 < k) {n₁ n₀ : Fin k → ℕ}
    (hno : ∀ x : Fin k, n₁ x + n₀ x ≤ 1)
    (hN : 0 < ∑ x : Fin k, (n₁ x + n₀ x)) (γ : ℝ) :
    memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (marginalProb k) (k * γ) -
      priorMean (unitCubeMeasure k) (marginalProb k) (k * γ) =
      (((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ) / (k : ℝ)) *
        ((1 - ((∑ x : Fin k, n₁ x : ℕ) : ℝ) / ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ)) *
            (₁F₁ (2 : ℝ) (4 : ℝ) γ / (3 * ₁F₁ (1 : ℝ) (3 : ℝ) γ)) +
          (((∑ x : Fin k, n₁ x : ℕ) : ℝ) / ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ)) *
            (2 * ₁F₁ (3 : ℝ) (4 : ℝ) γ / (3 * ₁F₁ (2 : ℝ) (3 : ℝ) γ)) -
          ₁F₁ (2 : ℝ) (3 : ℝ) γ / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) γ)) := by
  set N : ℕ := ∑ x : Fin k, (n₁ x + n₀ x)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiv : ((k : ℝ) * γ) / (k : ℝ) = γ := mul_div_cancel_left₀ γ hk_ne
  have hpost :
      memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
          (marginalProb k) (k * γ) =
        (k : ℝ)⁻¹ * ∑ x : Fin k, oneDimFactorMean id (n₁ x) (n₀ x) γ := by
    change memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
      (additiveProperty id) (k * γ) = _
    rw [memberPosteriorMean_additiveProperty_eq_avg n₁ n₀ continuousOn_id _, hdiv]
  have hprior :
      priorMean (unitCubeMeasure k) (marginalProb k) (k * γ) =
        (k : ℝ)⁻¹ * ∑ _x : Fin k, oneDimFactorMean id 0 0 γ := by
    change priorMean (unitCubeMeasure k) (additiveProperty id) (k * γ) = _
    rw [priorMean_additiveProperty_eq_oneDim hk continuousOn_id _, hdiv,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]
  rw [hpost, hprior, ← mul_sub, ← Finset.sum_sub_distrib]
  set A : ℝ := oneDimFactorMean id 0 0 γ
  set B : ℝ := oneDimFactorMean id 0 1 γ
  set C : ℝ := oneDimFactorMean id 1 0 γ
  have hA : A = ₁F₁ (2 : ℝ) (3 : ℝ) γ / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) γ) :=
    oneDimFactorMean_id_zero_zero γ
  have hB : B = ₁F₁ (2 : ℝ) (4 : ℝ) γ / (3 * ₁F₁ (1 : ℝ) (3 : ℝ) γ) := by
    dsimp only [B]
    have h := oneDimFactorMean_id_eq_kummer 0 1 γ
    norm_num at h
    rw [h]
    ring
  have hC : C = 2 * ₁F₁ (3 : ℝ) (4 : ℝ) γ / (3 * ₁F₁ (2 : ℝ) (3 : ℝ) γ) := by
    dsimp only [C]
    have h := oneDimFactorMean_id_eq_kummer 1 0 γ
    norm_num at h
    rw [h]
    ring
  have hpoint : ∀ x : Fin k,
      oneDimFactorMean id (n₁ x) (n₀ x) γ - A =
        (n₀ x : ℝ) * (B - A) + (n₁ x : ℝ) * (C - A) := fun x ↦ by
    have hx := hno x
    rcases (by omega : (n₁ x = 0 ∧ n₀ x = 0) ∨ (n₁ x = 0 ∧ n₀ x = 1) ∨
        (n₁ x = 1 ∧ n₀ x = 0)) with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
    · simp [h1, h0, A]
    · simp [h1, h0, B]
    · simp [h1, h0, C]
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_n0 : (∑ x : Fin k, (n₀ x : ℝ)) = (N : ℝ) - ∑ x : Fin k, (n₁ x : ℝ) := by
    have hnat : (∑ x : Fin k, n₁ x) + (∑ x : Fin k, n₀ x) = N := by
      rw [← Finset.sum_add_distrib]
    have hreal : (∑ x : Fin k, (n₁ x : ℝ)) + (∑ x : Fin k, (n₀ x : ℝ)) = (N : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsum_n0, ← hA, ← hB, ← hC]
  push_cast
  field_simp [hk_ne, hN_ne]
  ring

/-- Translation of the marginal-likelihood equilibrium condition `⟨q₁ | n, kγ⟩ = ⟨q₁ | kγ⟩`
in the no-coincidence regime (`n_{1x} + n_{0x} ≤ 1`) into Eq. (21) (`eq15:solq1peak`). -/
theorem memberPosteriorMean_eq_priorMean_marginalProb_iff
    {k : ℕ} (hk : 0 < k) {n₁ n₀ : Fin k → ℕ}
    (hno : ∀ x : Fin k, n₁ x + n₀ x ≤ 1)
    (hN : 0 < ∑ x : Fin k, (n₁ x + n₀ x)) (γ : ℝ) :
    memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (marginalProb k) (k * γ) =
      priorMean (unitCubeMeasure k) (marginalProb k) (k * γ) ↔
      (1 - ((∑ x : Fin k, n₁ x : ℕ) : ℝ) / ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ)) *
          (₁F₁ (2 : ℝ) (4 : ℝ) γ / (3 * ₁F₁ (1 : ℝ) (3 : ℝ) γ)) +
        (((∑ x : Fin k, n₁ x : ℕ) : ℝ) / ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ)) *
          (2 * ₁F₁ (3 : ℝ) (4 : ℝ) γ / (3 * ₁F₁ (2 : ℝ) (3 : ℝ) γ)) =
        ₁F₁ (2 : ℝ) (3 : ℝ) γ / (2 * ₁F₁ (1 : ℝ) (2 : ℝ) γ) := by
  rw [← sub_eq_zero,
    memberPosteriorMean_sub_priorMean_marginalProb_of_no_coincidences hk hno hN γ,
    mul_eq_zero]
  have hNk_pos : (0 : ℝ) < ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ) / (k : ℝ) :=
    div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hk)
  simp only [hNk_pos.ne', false_or, sub_eq_zero]

/-- General marginal-likelihood peak equilibrium for marginal probability (`template.tex:430`):
at any local maximizer `β₀` of `p(n | β)`, posterior and prior mean marginal probabilities
coincide (`⟨q₁ | n, β₀⟩ = ⟨q₁ | β₀⟩`). -/
theorem memberPosteriorMean_eq_priorMean_of_isLocalMax_marginalProb
    {k : ℕ} (n₁ n₀ : Fin k → ℕ) {β₀ : ℝ}
    (hmax : IsLocalMax (marginalLikelihood (unitCubeMeasure k)
      (bivariateLikelihood n₁ n₀) (marginalProb k)) β₀) :
    memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (marginalProb k) β₀ =
      priorMean (unitCubeMeasure k) (marginalProb k) β₀ := by
  refine memberPosteriorMean_eq_priorMean_of_isLocalMax
    (measurable_bivariateLikelihood n₁ n₀).aemeasurable
    (bivariateLikelihood_ae_nonneg n₁ n₀) ?_ ?_ (weightedBaseMeasure_bivariate_ne_zero n₁ n₀) hmax
  · change β₀ ∈ interior (integrableExpSet (additiveProperty id) (unitCubeMeasure k))
    rw [integrableExpSet_additiveProperty_eq_univ measurable_id continuousOn_id, interior_univ]
    trivial
  · change β₀ ∈ interior (integrableExpSet (additiveProperty id)
      (weightedBaseMeasure (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)))
    rw [integrableExpSet_additiveProperty_weighted_eq_univ n₁ n₀ measurable_id continuousOn_id,
      interior_univ]
    trivial

/-- Exact recovery of the unbiased plug-in estimator at the marginal-likelihood stationary point
(Eq. 21 / `eq15:solq1peak`, `template.tex:437`): if `⟨q₁ | n, β₀⟩ = ⟨q₁ | β₀⟩` with no
coincidences, then `⟨q₁ | n, β₀⟩ = f₁ = n₁ / n`. -/
theorem memberPosteriorMean_marginalProb_eq_empirical_of_eq_priorMean
    {k : ℕ} (hk : 0 < k) {n₁ n₀ : Fin k → ℕ}
    (hno : ∀ x : Fin k, n₁ x + n₀ x ≤ 1)
    (hN : 0 < ∑ x : Fin k, (n₁ x + n₀ x))
    {β₀ : ℝ}
    (heq : memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (marginalProb k) β₀ =
      priorMean (unitCubeMeasure k) (marginalProb k) β₀) :
    memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (marginalProb k) β₀ =
      ((∑ x : Fin k, n₁ x : ℕ) : ℝ) / ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  set γ₀ : ℝ := β₀ / (k : ℝ)
  have hβ₀ : β₀ = (k : ℝ) * γ₀ := by dsimp only [γ₀]; field_simp [hk_ne]
  rw [hβ₀] at heq ⊢
  have heq1 := (memberPosteriorMean_eq_priorMean_marginalProb_iff hk hno hN γ₀).mp heq
  have heq2 := (confluentHypergeometric_moment_ratio_iff
    (((∑ x : Fin k, n₁ x : ℕ) : ℝ) / ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ)) γ₀).mp heq1
  rw [heq, priorMean_marginalProb_eq hk, mul_div_cancel_left₀ γ₀ hk_ne, heq2]

/-- Existence, uniqueness, global optimality, and exact plug-in recovery for the marginal
likelihood peak `β₀` in the no-coincidence regime (`0 < n₁ < n`, `n_x ≤ 1`). -/
theorem existsUnique_peak_marginalLikelihood_marginalProb_of_no_coincidences
    {k : ℕ} (hk : 0 < k) {n₁ n₀ : Fin k → ℕ}
    (hno : ∀ x : Fin k, n₁ x + n₀ x ≤ 1)
    (hn1_pos : 0 < ∑ x : Fin k, n₁ x)
    (hn1_lt : ∑ x : Fin k, n₁ x < ∑ x : Fin k, (n₁ x + n₀ x)) :
    ∃! β₀ : ℝ,
      memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
          (marginalProb k) β₀ =
        priorMean (unitCubeMeasure k) (marginalProb k) β₀ ∧
      memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
          (marginalProb k) β₀ =
        ((∑ x : Fin k, n₁ x : ℕ) : ℝ) / ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ) ∧
      (∀ β : ℝ,
        marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
            (marginalProb k) β ≤
          marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
            (marginalProb k) β₀) ∧
      (∀ β : ℝ,
        marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
            (marginalProb k) β =
          marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
            (marginalProb k) β₀ ↔ β = β₀) := by
  have hN : 0 < ∑ x : Fin k, (n₁ x + n₀ x) := hn1_pos.trans hn1_lt
  set N : ℕ := ∑ x : Fin k, (n₁ x + n₀ x)
  set f₁ : ℝ := ((∑ x : Fin k, n₁ x : ℕ) : ℝ) / (N : ℝ)
  have hf1_def : f₁ = ((∑ x : Fin k, n₁ x : ℕ) : ℝ) /
      ((∑ x : Fin k, (n₁ x + n₀ x) : ℕ) : ℝ) := rfl
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf1_pos : 0 < f₁ := div_pos (Nat.cast_pos.mpr hn1_pos) hN_pos
  have hf1_lt : f₁ < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hn1_lt)
  obtain ⟨γ₀, hγ₀_eq, hγ₀_uniq⟩ := existsUnique_confluentHypergeometric_one_two_ratio hf1_pos hf1_lt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set β₀ : ℝ := (k : ℝ) * γ₀
  have hM_pos : ∀ β : ℝ,
      0 < marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (marginalProb k) β := by
    intro β
    change 0 < marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
      (additiveProperty id) β
    rw [marginalLikelihood_additiveProperty_eq_prod]
    exact Finset.prod_pos fun x _ ↦
      div_pos (oneDimFactorPartition_pos continuousOn_id _ _ _)
        (oneDimFactorPartition_pos continuousOn_id 0 0 _)
  have hM_deriv : ∀ β : ℝ,
      HasDerivAt (fun b ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
          (bivariateLikelihood n₁ n₀) (marginalProb k) b))
        (memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
            (marginalProb k) β -
          priorMean (unitCubeMeasure k) (marginalProb k) β) β := by
    intro β
    refine hasDerivAt_log_marginalLikelihood (measurable_bivariateLikelihood n₁ n₀).aemeasurable
      (bivariateLikelihood_ae_nonneg n₁ n₀) ?_ ?_ (weightedBaseMeasure_bivariate_ne_zero n₁ n₀)
    · change β ∈ interior (integrableExpSet (additiveProperty id) (unitCubeMeasure k))
      rw [integrableExpSet_additiveProperty_eq_univ measurable_id continuousOn_id, interior_univ]
      trivial
    · change β ∈ interior (integrableExpSet (additiveProperty id)
        (weightedBaseMeasure (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)))
      rw [integrableExpSet_additiveProperty_weighted_eq_univ n₁ n₀ measurable_id continuousOn_id,
        interior_univ]
      trivial
  have hM_cont : Continuous (fun b ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
      (bivariateLikelihood n₁ n₀) (marginalProb k) b)) :=
    continuous_iff_continuousAt.mpr fun b ↦ (hM_deriv b).continuousAt
  have hderiv_pos : ∀ b < β₀,
      0 < deriv (fun x ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
        (bivariateLikelihood n₁ n₀) (marginalProb k) x)) b := by
    intro b hb
    rw [(hM_deriv b).deriv]
    have hb_eq : b = (k : ℝ) * (b / (k : ℝ)) := by field_simp [hk_ne]
    rw [hb_eq, memberPosteriorMean_sub_priorMean_marginalProb_of_no_coincidences hk hno hN]
    refine mul_pos (div_pos hN_pos hk_pos) ?_
    rw [← hf1_def, sub_pos, confluentHypergeometric_moment_ratio_lt_iff, ← hγ₀_eq]
    have hb' : b < γ₀ * (k : ℝ) := by simpa [β₀, mul_comm] using hb
    exact strictMono_confluentHypergeometric_one_two_ratio ((div_lt_iff₀ hk_pos).mpr hb')
  have hderiv_neg : ∀ b > β₀,
      deriv (fun x ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
        (bivariateLikelihood n₁ n₀) (marginalProb k) x)) b < 0 := by
    intro b hb
    rw [(hM_deriv b).deriv]
    have hb_eq : b = (k : ℝ) * (b / (k : ℝ)) := by field_simp [hk_ne]
    rw [hb_eq, memberPosteriorMean_sub_priorMean_marginalProb_of_no_coincidences hk hno hN]
    refine mul_neg_of_pos_of_neg (div_pos hN_pos hk_pos) ?_
    rw [← hf1_def, sub_neg, confluentHypergeometric_moment_ratio_gt_iff, ← hγ₀_eq]
    have hb' : γ₀ * (k : ℝ) < b := by simpa [β₀, mul_comm] using hb
    exact strictMono_confluentHypergeometric_one_two_ratio ((lt_div_iff₀ hk_pos).mpr hb')
  have hmono_left : StrictMonoOn (fun b ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
      (bivariateLikelihood n₁ n₀) (marginalProb k) b)) (Set.Iic β₀) :=
    strictMonoOn_of_deriv_pos (convex_Iic β₀) hM_cont.continuousOn
      fun b hb ↦ hderiv_pos b (by simpa [interior_Iic] using hb)
  have hanti_right : StrictAntiOn (fun b ↦ Real.log (marginalLikelihood (unitCubeMeasure k)
      (bivariateLikelihood n₁ n₀) (marginalProb k) b)) (Set.Ici β₀) :=
    strictAntiOn_of_deriv_neg (convex_Ici β₀) hM_cont.continuousOn
      fun b hb ↦ hderiv_neg b (by simpa [interior_Ici] using hb)
  have hlt_of_ne : ∀ β : ℝ, β ≠ β₀ →
      marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (marginalProb k) β <
        marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
          (marginalProb k) β₀ := by
    intro β hne
    have hlog_lt : Real.log (marginalLikelihood (unitCubeMeasure k)
        (bivariateLikelihood n₁ n₀) (marginalProb k) β) <
        Real.log (marginalLikelihood (unitCubeMeasure k)
          (bivariateLikelihood n₁ n₀) (marginalProb k) β₀) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmono_left hlt.le le_rfl hlt
      · exact hanti_right le_rfl hgt.le hgt
    exact (Real.log_lt_log_iff (hM_pos β) (hM_pos β₀)).mp hlog_lt
  have heq_β₀ : memberPosteriorMean (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
      (marginalProb k) β₀ =
      priorMean (unitCubeMeasure k) (marginalProb k) β₀ := by
    dsimp only [β₀]
    rw [memberPosteriorMean_eq_priorMean_marginalProb_iff hk hno hN γ₀, ← hf1_def,
      confluentHypergeometric_moment_ratio_iff]
    exact hγ₀_eq
  refine ⟨β₀, ⟨heq_β₀,
    memberPosteriorMean_marginalProb_eq_empirical_of_eq_priorMean hk hno hN heq_β₀,
    fun β ↦ ?_, fun β ↦ ?_⟩, fun β' ⟨heq', _, _, _⟩ ↦ ?_⟩
  · by_cases h : β = β₀
    · rw [h]
    · exact (hlt_of_ne β h).le
  · constructor
    · intro h
      by_contra hne
      exact (hlt_of_ne β hne).ne h
    · intro h
      rw [h]
  · have hβ'_eq : β' = (k : ℝ) * (β' / (k : ℝ)) := by field_simp [hk_ne]
    rw [hβ'_eq, memberPosteriorMean_eq_priorMean_marginalProb_iff hk hno hN, ← hf1_def,
      confluentHypergeometric_moment_ratio_iff] at heq'
    have hdiv_eq : β' / (k : ℝ) = γ₀ := hγ₀_uniq (β' / (k : ℝ)) heq'
    dsimp only [β₀]
    rw [← hdiv_eq]
    field_simp [hk_ne]

end PosteriorMeanAndPeakRecovery

end Papers.arxiv_2112_00671
