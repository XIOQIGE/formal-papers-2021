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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Bayesian Inference of a System Property: General Framework

This module formalizes Sections 2.1–2.3 of Damián G. Hernández and Inés Samengo,
*Inferring a property of a large system from a small number of samples* (`arXiv:2112.00671v1`).

## Main declarations

- `evidence`: Marginal likelihood `∫ q, L q ∂π` of a likelihood function `L` under prior `π`.
- `posteriorMeasure`: Posterior probability measure `(L q / evidence π L) dπ(q)` via Bayes' rule.
- `posteriorMean`: Posterior mean estimator `∫ q, F q ∂(posteriorMeasure π L)`.
- `posteriorMean_minimizes_mse`: Posterior mean uniquely minimizes posterior mean squared error.
- `posteriorMean_eq_integral_map_prod`, `posteriorMean_eq_of_map_prod_eq`, and
  `exists_fiberConstant_prior_eq_posteriorMean`: Level-surface / fiber sufficiency — the
  posterior mean depends on the prior only through the joint pushforward distribution of `(F, L)`,
  and every regular prior admits a fiber-constant equivalent prior.
- `multinomialLikelihood_eq_exp_neg_klDiv`, `multinomialLikelihood_le_empirical`,
  `multinomialLikelihood_eq_empirical_iff`, and `posteriorMean_of_comp_prior_multinomial`: Exact
  Kullback–Leibler representation of the multinomial likelihood, unique maximization at the
  empirical frequency distribution, and KL pushforward formula for level-surface priors.
- `evidencePosteriorMeasure` and `posteriorMean_comp_eq_integral`: Hierarchical prior
  decomposition of the posterior mean over a family of base priors.

## Source correspondence

- Section 2.1 (`eq01:meanFpqn`, `eq02:meanFpqn`): `posteriorMeasure`, `posteriorMean`,
  `posteriorMean_eq_div_integral`, `posteriorMean_minimizes_mse`.
- Section 2.2 (`sec:dospuntodos`, `eq03:primedvariables`): `posteriorMean_eq_integral_map_prod`,
  `posteriorMean_eq_of_map_prod_eq`, `exists_fiberConstant_prior_eq_posteriorMean`.
- Section 2.3 (`eq:desc1`, `eq:dkl`): `multinomialLikelihood_eq_exp_neg_klDiv`,
  `multinomialLikelihood_le_empirical`, `multinomialLikelihood_eq_empirical_iff`,
  `posteriorMean_of_comp_prior_multinomial`.
- Section 2.3 (`eq03:familyPrior`, `eq:pedeenedadoefe`, `eq:integroenefe`, `eq04:GuessEvidence`,
  `eq03:Flambda`): `evidence_comp_eq_integral`, `evidencePosteriorMeasure`,
  `posteriorMean_comp_eq_integral`.

## Formalization Notes

None for Sections 2.1–2.3.
-/

public section

namespace Papers.arxiv_2112_00671

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

section BayesianCore

variable {Q : Type*} [MeasurableSpace Q]

/-- Marginal likelihood (Bayesian evidence) `p(n) = ∫ L(q) dπ(q)` of a likelihood function `L`
under a prior measure `π`. -/
noncomputable def evidence (π : Measure Q) (L : Q → ℝ) : ℝ :=
  ∫ q, L q ∂π

/-- Definitional unfolding of `evidence`. -/
theorem evidence_def (π : Measure Q) (L : Q → ℝ) :
    evidence π L = ∫ q, L q ∂π := by rfl

/-- Posterior measure `p(q | n) dq = (L(q) / p(n)) dπ(q)` obtained by updating a prior `π` with
a likelihood function `L` via Bayes' rule. -/
noncomputable def posteriorMeasure (π : Measure Q) (L : Q → ℝ) : Measure Q :=
  π.withDensity fun q ↦ ENNReal.ofReal (L q / evidence π L)

/-- Definitional unfolding of `posteriorMeasure`. -/
theorem posteriorMeasure_def (π : Measure Q) (L : Q → ℝ) :
    posteriorMeasure π L = π.withDensity fun q ↦ ENNReal.ofReal (L q / evidence π L) := by rfl

/-- Posterior mean estimator `⟨F | n⟩ = ∫ F(q) dp(q | n)`. -/
noncomputable def posteriorMean (π : Measure Q) (L F : Q → ℝ) : ℝ :=
  ∫ q, F q ∂(posteriorMeasure π L)

/-- Definitional unfolding of `posteriorMean`. -/
theorem posteriorMean_def (π : Measure Q) (L F : Q → ℝ) :
    posteriorMean π L F = ∫ q, F q ∂(posteriorMeasure π L) := by rfl

/-- Scaling the likelihood by a positive constant multiplies the evidence by that constant. -/
theorem evidence_const_mul (π : Measure Q) (L : Q → ℝ) (c : ℝ) :
    evidence π (fun q ↦ c * L q) = c * evidence π L := by
  simp only [evidence_def, integral_const_mul]

/-- Scaling the likelihood by a positive constant leaves the posterior measure invariant (so
data-dependent proportionality factors such as the multinomial coefficient cancel out). -/
theorem posteriorMeasure_const_mul (π : Measure Q) (L : Q → ℝ) {c : ℝ} (hc : 0 < c) :
    posteriorMeasure π (fun q ↦ c * L q) = posteriorMeasure π L := by
  rw [posteriorMeasure_def, posteriorMeasure_def, evidence_const_mul]
  congr 1
  ext q
  rw [mul_div_mul_left _ _ hc.ne']

/-- Scaling the likelihood by a positive constant leaves the posterior mean invariant. -/
theorem posteriorMean_const_mul (π : Measure Q) (L F : Q → ℝ) {c : ℝ} (hc : 0 < c) :
    posteriorMean π (fun q ↦ c * L q) F = posteriorMean π L F := by
  rw [posteriorMean_def, posteriorMean_def, posteriorMeasure_const_mul π L hc]

/-- For a nonnegative integrable likelihood with positive evidence, `posteriorMeasure π L` is a
probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure {π : Measure Q} {L : Q → ℝ}
    (hL_nn : 0 ≤ᵐ[π] L) (hL_int : Integrable L π) (hev : 0 < evidence π L) :
    IsProbabilityMeasure (posteriorMeasure π L) := by
  constructor
  rw [posteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_nn : 0 ≤ᵐ[π] fun q ↦ L q / evidence π L :=
    hL_nn.mono fun q hq ↦ div_nonneg hq hev.le
  have h_int : Integrable (fun q ↦ L q / evidence π L) π := hL_int.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  rw [integral_div, ← evidence_def, div_self hev.ne', ENNReal.ofReal_one]

/-- Integral of any function `g` with respect to `posteriorMeasure π L` equals the normalized
likelihood-weighted integral under the prior `π` (Bayes' rule). -/
theorem integral_posteriorMeasure {π : Measure Q} {L g : Q → ℝ}
    (hL_meas : AEMeasurable L π) (hL_nn : 0 ≤ᵐ[π] L) (hev : 0 < evidence π L) :
    ∫ q, g q ∂(posteriorMeasure π L) = (evidence π L)⁻¹ * ∫ q, L q * g q ∂π := by
  rw [posteriorMeasure_def]
  have h_meas : AEMeasurable (fun q ↦ ENNReal.ofReal (L q / evidence π L)) π :=
    (hL_meas.div_const _).ennreal_ofReal
  have h_lt_top : ∀ᵐ q ∂π, ENNReal.ofReal (L q / evidence π L) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ h_meas h_lt_top]
  have h_ae : (fun q ↦ (ENNReal.ofReal (L q / evidence π L)).toReal • g q) =ᵐ[π]
      fun q ↦ (evidence π L)⁻¹ * (L q * g q) := by
    filter_upwards [hL_nn] with q hq
    rw [ENNReal.toReal_ofReal (div_nonneg hq hev.le), smul_eq_mul]
    ring
  rw [integral_congr_ae h_ae, integral_const_mul]

/-- Bayes' rule formula for the posterior mean estimator:
`⟨F | n⟩ = (1 / p(n)) ∫ F(q) L(q) dπ(q)`. -/
theorem posteriorMean_eq_div_integral {π : Measure Q} {L F : Q → ℝ}
    (hL_meas : AEMeasurable L π) (hL_nn : 0 ≤ᵐ[π] L) (hev : 0 < evidence π L) :
    posteriorMean π L F = (∫ q, F q * L q ∂π) / evidence π L := by
  rw [posteriorMean_def, integral_posteriorMeasure hL_meas hL_nn hev, div_eq_inv_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ mul_comm _ _)

/-- Exact bias–variance decomposition of posterior mean squared error: for any estimate `c : ℝ`,
`∫ (F(q) - c)^2 dp(q | n) = Var[F; p(· | n)] + (⟨F | n⟩ - c)^2`. -/
theorem posterior_mse_eq_variance_add_sq {π : Measure Q} {L F : Q → ℝ}
    (hL_nn : 0 ≤ᵐ[π] L) (hL_int : Integrable L π) (hev : 0 < evidence π L)
    (hF : MemLp F 2 (posteriorMeasure π L)) (c : ℝ) :
    ∫ q, (F q - c) ^ 2 ∂(posteriorMeasure π L) =
      Var[F; posteriorMeasure π L] + (posteriorMean π L F - c) ^ 2 := by
  have : IsProbabilityMeasure (posteriorMeasure π L) :=
    isProbabilityMeasure_posteriorMeasure hL_nn hL_int hev
  set μ := posteriorMeasure π L
  set m := posteriorMean π L F
  have hm : m = ∫ q, F q ∂μ := rfl
  have hF1 : Integrable F μ := hF.integrable one_le_two
  have hF2 : Integrable (fun q ↦ (F q - m) ^ 2) μ := by
    have hsub : MemLp (fun q ↦ F q - m) 2 μ := hF.sub (memLp_const m)
    simpa [Real.norm_eq_abs, sq_abs] using hsub.integrable_sq
  have hcross : Integrable (fun q ↦ 2 * (m - c) * (F q - m)) μ :=
    (hF1.sub (integrable_const m)).const_mul (2 * (m - c))
  have hexpand : ∀ q, (F q - c) ^ 2 =
      ((F q - m) ^ 2 + 2 * (m - c) * (F q - m)) + (m - c) ^ 2 := fun q ↦ by ring
  simp_rw [hexpand]
  have h1 : ∫ q, ((F q - m) ^ 2 + 2 * (m - c) * (F q - m)) + (m - c) ^ 2 ∂μ =
      (∫ q, ((F q - m) ^ 2 + 2 * (m - c) * (F q - m)) ∂μ) +
        ∫ _q, (m - c) ^ 2 ∂μ :=
    integral_add (hF2.add hcross) (integrable_const _)
  have h2 : ∫ q, ((F q - m) ^ 2 + 2 * (m - c) * (F q - m)) ∂μ =
      (∫ q, (F q - m) ^ 2 ∂μ) + ∫ q, 2 * (m - c) * (F q - m) ∂μ :=
    integral_add hF2 hcross
  rw [h1, h2, integral_const_mul, integral_sub hF1 (integrable_const m),
    integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
    ← hm, sub_self, mul_zero, add_zero, variance_eq_integral hF.aemeasurable, hm]

/-- The posterior mean estimator minimizes posterior mean squared error, with equality if and only
if the estimate equals the posterior mean. -/
theorem posteriorMean_minimizes_mse {π : Measure Q} {L F : Q → ℝ}
    (hL_nn : 0 ≤ᵐ[π] L) (hL_int : Integrable L π) (hev : 0 < evidence π L)
    (hF : MemLp F 2 (posteriorMeasure π L)) (c : ℝ) :
    Var[F; posteriorMeasure π L] ≤ ∫ q, (F q - c) ^ 2 ∂(posteriorMeasure π L) ∧
      (∫ q, (F q - c) ^ 2 ∂(posteriorMeasure π L) = Var[F; posteriorMeasure π L] ↔
        c = posteriorMean π L F) := by
  rw [posterior_mse_eq_variance_add_sq hL_nn hL_int hev hF c]
  constructor
  · linarith [sq_nonneg (posteriorMean π L F - c)]
  · constructor
    · intro h
      have h0 : (posteriorMean π L F - c) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp h0]
    · intro h
      rw [h, sub_self, zero_pow two_ne_zero, add_zero]

end BayesianCore

section LevelSurfaceSufficiency

variable {Q : Type*} [MeasurableSpace Q]

/-- Pushforward representation of the Bayesian evidence in `(f, ℓ) = (F(q), L(q))` coordinates:
`p(n) = ∫ ℓ d((F, L)_* π)(f, ℓ)`. -/
theorem evidence_eq_integral_map_prod {π : Measure Q} {F L : Q → ℝ}
    (hF : AEMeasurable F π) (hL : AEMeasurable L π) :
    evidence π L = ∫ p : ℝ × ℝ, p.2 ∂(π.map fun q ↦ (F q, L q)) := by
  rw [evidence_def, integral_map (hF.prodMk hL) measurable_snd.aestronglyMeasurable]

/-- Pushforward representation of the posterior mean in `(f, ℓ) = (F(q), L(q))` coordinates:
`⟨F | n⟩ = (∫ f * ℓ d((F, L)_* π)) / (∫ ℓ d((F, L)_* π))`. -/
theorem posteriorMean_eq_integral_map_prod {π : Measure Q} {F L : Q → ℝ}
    (hF : AEMeasurable F π) (hL : AEMeasurable L π) (hL_nn : 0 ≤ᵐ[π] L)
    (hev : 0 < evidence π L) :
    posteriorMean π L F =
      (∫ p : ℝ × ℝ, p.1 * p.2 ∂(π.map fun q ↦ (F q, L q))) /
        (∫ p : ℝ × ℝ, p.2 ∂(π.map fun q ↦ (F q, L q))) := by
  rw [posteriorMean_eq_div_integral hL hL_nn hev, evidence_eq_integral_map_prod hF hL]
  congr 1
  have hmul : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
      (π.map fun q ↦ (F q, L q)) :=
    (measurable_fst.mul measurable_snd).aestronglyMeasurable
  rw [integral_map (hF.prodMk hL) hmul]

/-- Level-surface / fiber sufficiency of the prior: any two priors having the same joint
pushforward distribution of `(F(q), L(q))` yield identical evidence and identical posterior mean
estimates `⟨F | n⟩`. In particular, modulations of a prior density inside the intersection
`M_{f,ℓ} = F⁻¹(f) ∩ L⁻¹(ℓ)` of a property level surface and a likelihood level surface that
preserve the fiber integral have no effect on the estimator. -/
theorem posteriorMean_eq_of_map_prod_eq {π₁ π₂ : Measure Q} {F L : Q → ℝ}
    (hF₁ : AEMeasurable F π₁) (hL₁ : AEMeasurable L π₁) (hL₁_nn : 0 ≤ᵐ[π₁] L)
    (hF₂ : AEMeasurable F π₂) (hL₂ : AEMeasurable L π₂) (hL₂_nn : 0 ≤ᵐ[π₂] L)
    (hev₁ : 0 < evidence π₁ L)
    (hmap : π₁.map (fun q ↦ (F q, L q)) = π₂.map (fun q ↦ (F q, L q))) :
    evidence π₁ L = evidence π₂ L ∧ posteriorMean π₁ L F = posteriorMean π₂ L F := by
  have hev_eq : evidence π₁ L = evidence π₂ L := by
    rw [evidence_eq_integral_map_prod hF₁ hL₁, hmap, ← evidence_eq_integral_map_prod hF₂ hL₂]
  have hev₂ : 0 < evidence π₂ L := hev_eq ▸ hev₁
  refine ⟨hev_eq, ?_⟩
  rw [posteriorMean_eq_integral_map_prod hF₁ hL₁ hL₁_nn hev₁,
    posteriorMean_eq_integral_map_prod hF₂ hL₂ hL₂_nn hev₂, hmap]

/-- Pushforward of a density pulled back along a measurable map equals the density pushed
forward along the map. -/
private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (fun x ↦ g (f x))).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    withDensity_apply _ hs, setLIntegral_map hs hg hf]

/-- Existence of a fiber-constant prior yielding the same posterior mean: for any prior `π`
whose joint pushforward `(F, L)_* π` is absolutely continuous with respect to `(F, L)_* ν`, the
prior `π'` with `ν`-density `(F(q), L(q)) ↦ d((F, L)_* π) / d((F, L)_* ν)` is constant on every
joint level surface `M_{f,ℓ} = F⁻¹(f) ∩ L⁻¹(ℓ)`, preserves the joint pushforward `(F, L)_* π`,
and produces the exact same Bayesian evidence and posterior mean `⟨F | n⟩`. -/
theorem exists_fiberConstant_prior_eq_posteriorMean {ν π : Measure Q} {F L : Q → ℝ}
    (hF : Measurable F) (hL : Measurable L)
    [SigmaFinite (π.map fun q ↦ (F q, L q))]
    [SigmaFinite (ν.map fun q ↦ (F q, L q))]
    (hac : π.map (fun q ↦ (F q, L q)) ≪ ν.map (fun q ↦ (F q, L q))) :
    ∃ (π' : Measure Q) (ρ : ℝ × ℝ → ℝ≥0∞),
      Measurable ρ ∧
      π' = ν.withDensity (fun q ↦ ρ (F q, L q)) ∧
      π'.map (fun q ↦ (F q, L q)) = π.map (fun q ↦ (F q, L q)) ∧
      (0 ≤ᵐ[ν] L → 0 < evidence π L →
        evidence π' L = evidence π L ∧ posteriorMean π' L F = posteriorMean π L F) := by
  let Φ : Q → ℝ × ℝ := fun q ↦ (F q, L q)
  have hΦ : Measurable Φ := hF.prodMk hL
  let ρ : ℝ × ℝ → ℝ≥0∞ := (π.map Φ).rnDeriv (ν.map Φ)
  have hρ : Measurable ρ := Measure.measurable_rnDeriv (π.map Φ) (ν.map Φ)
  let π' : Measure Q := ν.withDensity (fun q ↦ ρ (Φ q))
  have hmap : π'.map Φ = π.map Φ := by
    rw [map_withDensity_comp hΦ hρ, Measure.withDensity_rnDeriv_eq (π.map Φ) (ν.map Φ) hac]
  refine ⟨π', ρ, hρ, rfl, hmap, fun hL_nn hev ↦ ?_⟩
  have hL_nn_π' : 0 ≤ᵐ[π'] L := withDensity_absolutelyContinuous ν _ hL_nn
  have hL_nn_π : 0 ≤ᵐ[π] L := by
    change ∀ᵐ q ∂π, 0 ≤ L q
    change ∀ᵐ q ∂ν, 0 ≤ L q at hL_nn
    rw [ae_iff] at hL_nn ⊢
    let s : Set (ℝ × ℝ) := {p | ¬ (0 ≤ p.2)}
    have hs : MeasurableSet s := (measurableSet_le measurable_const measurable_snd).compl
    have hpre : Φ ⁻¹' s = {q | ¬ (0 ≤ L q)} := rfl
    have hνs : (ν.map Φ) s = 0 := by
      rw [Measure.map_apply hΦ hs, hpre, hL_nn]
    have hπs : (π.map Φ) s = 0 := hac hνs
    rwa [Measure.map_apply hΦ hs, hpre] at hπs
  have hev' : 0 < evidence π' L := by
    have hev_eq : evidence π' L = evidence π L := by
      rw [evidence_eq_integral_map_prod hF.aemeasurable hL.aemeasurable, hmap,
        ← evidence_eq_integral_map_prod hF.aemeasurable hL.aemeasurable]
    exact hev_eq ▸ hev
  exact posteriorMean_eq_of_map_prod_eq hF.aemeasurable hL.aemeasurable hL_nn_π'
    hF.aemeasurable hL.aemeasurable hL_nn_π hev' hmap

end LevelSurfaceSufficiency

section MultinomialKL

variable {ι : Type*} [Fintype ι]

/-- Empirical frequency distribution `p̂_j = n_j / n` associated with a histogram of counts `n`. -/
noncomputable def empiricalFreq (n : ι → ℕ) (i : ι) : ℝ :=
  (n i : ℝ) / ((∑ j : ι, n j : ℕ) : ℝ)

/-- Definitional unfolding of `empiricalFreq`. -/
theorem empiricalFreq_def (n : ι → ℕ) (i : ι) :
    empiricalFreq n i = (n i : ℝ) / ((∑ j : ι, n j : ℕ) : ℝ) := by rfl

/-- Empirical frequencies are nonnegative. -/
theorem empiricalFreq_nonneg (n : ι → ℕ) (i : ι) : 0 ≤ empiricalFreq n i := by
  rw [empiricalFreq_def]
  positivity

/-- Empirical frequencies sum to `1` whenever the total sample count is positive. -/
theorem sum_empiricalFreq {n : ι → ℕ} (hN : 0 < ∑ j : ι, n j) :
    ∑ i : ι, empiricalFreq n i = 1 := by
  simp only [empiricalFreq_def, ← Finset.sum_div, ← Nat.cast_sum]
  have hN' : ((∑ j : ι, n j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  exact div_self hN'

/-- Exact Kullback–Leibler representation of the multinomial likelihood:
`∏_j q_j^{n_j} = (∏_j (n_j / n)^{n_j}) * exp(-n * D_KL(n / n ‖ q))`. -/
theorem multinomialLikelihood_eq_exp_neg_klDiv {n : ι → ℕ} (hN : 0 < ∑ j : ι, n j)
    {q : ι → ℝ} (hq_pos : ∀ i, n i ≠ 0 → 0 < q i) :
    ∏ i : ι, q i ^ n i =
      (∏ i : ι, empiricalFreq n i ^ n i) *
        Real.exp (-((∑ j : ι, n j : ℕ) : ℝ) * discreteKLDiv (empiricalFreq n) q) := by
  have hN_pos : (0 : ℝ) < ((∑ j : ι, n j : ℕ) : ℝ) := by exact_mod_cast hN
  rw [discreteKLDiv_def, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hni : n i = 0
  · simp [hni, empiricalFreq_def]
  · have hni_pos : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hni
    have hp_pos : 0 < empiricalFreq n i := by
      rw [empiricalFreq_def]
      exact div_pos hni_pos hN_pos
    have hq_i : 0 < q i := hq_pos i hni
    simp only [hp_pos.ne', ↓reduceIte]
    have hexp_arg : -((∑ j : ι, n j : ℕ) : ℝ) *
        (empiricalFreq n i * Real.log (empiricalFreq n i / q i)) =
        (n i : ℝ) * Real.log (q i / empiricalFreq n i) := by
      rw [empiricalFreq_def]
      have hinv : Real.log (q i / ((n i : ℝ) / ((∑ j : ι, n j : ℕ) : ℝ))) =
          -Real.log (((n i : ℝ) / ((∑ j : ι, n j : ℕ) : ℝ)) / q i) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      field_simp [hN_pos.ne']
    rw [hexp_arg, ← Real.log_rpow (div_pos hq_i hp_pos),
      Real.exp_log (Real.rpow_pos_of_pos (div_pos hq_i hp_pos) _),
      Real.rpow_natCast, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hp_pos.ne')]

/-- Bridge to canonical `TauCeti.Probability.multinomialWeightReal`: the full multinomial
probability equals `multinomial(n) * (∏ (n_j/n)^{n_j}) * exp(-n * D_KL(n/n ‖ q))`. -/
theorem multinomialWeightReal_eq_exp_neg_klDiv {n : ι → ℕ} (hN : 0 < ∑ j : ι, n j)
    {w : ι → ℝ≥0} (hw_pos : ∀ i, n i ≠ 0 → 0 < (w i : ℝ)) :
    TauCeti.Probability.multinomialWeightReal w n =
      (Nat.multinomial Finset.univ n : ℝ) * (∏ i : ι, empiricalFreq n i ^ n i) *
        Real.exp (-((∑ j : ι, n j : ℕ) : ℝ) *
          discreteKLDiv (empiricalFreq n) (fun i ↦ (w i : ℝ))) := by
  rw [TauCeti.Probability.multinomialWeightReal_def,
    multinomialLikelihood_eq_exp_neg_klDiv hN hw_pos, mul_assoc]

/-- The multinomial likelihood on the probability simplex is bounded above by its value at the
empirical frequency vector `n / n`. -/
theorem multinomialLikelihood_le_empirical {n : ι → ℕ} (hN : 0 < ∑ j : ι, n j)
    {q : ι → ℝ} (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : ι, q i = 1) :
    ∏ i : ι, q i ^ n i ≤ ∏ i : ι, empiricalFreq n i ^ n i := by
  by_cases hsupp : ∀ i, n i ≠ 0 → 0 < q i
  · rw [multinomialLikelihood_eq_exp_neg_klDiv hN hsupp]
    have hkl : 0 ≤ discreteKLDiv (empiricalFreq n) q := by
      refine discreteKLDiv_nonneg (empiricalFreq_nonneg n) hq_nn
        (sum_empiricalFreq hN) hq_sum fun i hqi ↦ ?_
      by_contra hp
      have hni : n i ≠ 0 := by
        intro h0
        apply hp
        simp [empiricalFreq_def, h0]
      exact (hsupp i hni).ne' hqi
    have hprod_nn : 0 ≤ ∏ i : ι, empiricalFreq n i ^ n i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (empiricalFreq_nonneg n i) _
    have hN_nn : (0 : ℝ) ≤ ((∑ j : ι, n j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hexp_le : Real.exp (-((∑ j : ι, n j : ℕ) : ℝ) *
        discreteKLDiv (empiricalFreq n) q) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    nlinarith
  · push Not at hsupp
    rcases hsupp with ⟨i, hni, hqi_le⟩
    have hqi : q i = 0 := le_antisymm hqi_le (hq_nn i)
    have hzero : ∏ j : ι, q j ^ n j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hqi, zero_pow hni])
    rw [hzero]
    exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (empiricalFreq_nonneg n j) _

/-- Strict positivity of `discreteKLDiv p q` when `p ≠ q` on the probability simplex. -/
private lemma discreteKLDiv_pos_of_ne {p q : ι → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ i, 0 ≤ q i)
    (hp_sum : ∑ i : ι, p i = 1) (hq_sum : ∑ i : ι, q i = 1)
    (hsupp : ∀ i, q i = 0 → p i = 0) (hne : p ≠ q) :
    0 < discreteKLDiv p q := by
  have hdiff : ∃ i, p i ≠ q i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hterm_ge : ∀ i, p i - q i ≤ if p i = 0 then 0 else p i * Real.log (p i / q i) := by
    intro i
    by_cases hpi : p i = 0
    · simp only [hpi, ↓reduceIte, zero_sub]
      linarith [hq_nn i]
    · simp only [hpi, ↓reduceIte]
      have hpi_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
      have hqi_pos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm fun h0 ↦ hpi (hsupp i h0))
      have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqi_pos hpi_pos)
      have hlog' : Real.log (p i / q i) = -Real.log (q i / p i) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog']
      have hmul : p i * (q i / p i - 1) = q i - p i := by field_simp [hpi_pos.ne']
      nlinarith
  have hterm_gt : ∃ i, p i - q i < if p i = 0 then 0 else p i * Real.log (p i / q i) := by
    rcases hdiff with ⟨i₀, hi₀⟩
    by_cases hpi₀ : p i₀ = 0
    · refine ⟨i₀, ?_⟩
      simp only [hpi₀, ↓reduceIte, zero_sub]
      have hqi₀_pos : 0 < q i₀ := lt_of_le_of_ne (hq_nn i₀) (by rw [hpi₀] at hi₀; exact hi₀)
      linarith
    · refine ⟨i₀, ?_⟩
      simp only [hpi₀, ↓reduceIte]
      have hpi_pos : 0 < p i₀ := lt_of_le_of_ne (hp_nn i₀) (Ne.symm hpi₀)
      have hqi_pos : 0 < q i₀ := lt_of_le_of_ne (hq_nn i₀) (Ne.symm fun h0 ↦ hpi₀ (hsupp i₀ h0))
      have hne_one : q i₀ / p i₀ ≠ 1 := by
        intro h1
        exact hi₀ ((div_eq_one_iff_eq hpi_pos.ne').mp h1).symm
      have hlog : Real.log (q i₀ / p i₀) < q i₀ / p i₀ - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hqi_pos hpi_pos) hne_one
      have hlog' : Real.log (p i₀ / q i₀) = -Real.log (q i₀ / p i₀) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog']
      have hmul : p i₀ * (q i₀ / p i₀ - 1) = q i₀ - p i₀ := by field_simp [hpi_pos.ne']
      nlinarith
  rw [discreteKLDiv_def]
  have hsum_lt : ∑ i : ι, (p i - q i) <
      ∑ i : ι, if p i = 0 then 0 else p i * Real.log (p i / q i) :=
    Finset.sum_lt_sum (fun i _ ↦ hterm_ge i)
      (by rcases hterm_gt with ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, hi⟩)
  rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self] at hsum_lt
  exact hsum_lt

/-- The multinomial likelihood on the probability simplex achieves its maximum if and only if
`q` coincides with the empirical frequency vector `n / n`. -/
theorem multinomialLikelihood_eq_empirical_iff {n : ι → ℕ} (hN : 0 < ∑ j : ι, n j)
    {q : ι → ℝ} (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : ι, q i = 1) :
    ∏ i : ι, q i ^ n i = ∏ i : ι, empiricalFreq n i ^ n i ↔ q = empiricalFreq n := by
  constructor
  · intro heq
    have hprod_pos : 0 < ∏ i : ι, empiricalFreq n i ^ n i := by
      refine Finset.prod_pos fun i _ ↦ ?_
      by_cases hni : n i = 0
      · simp [hni]
      · rw [empiricalFreq_def]
        exact pow_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hni)
          (by exact_mod_cast hN)) _
    have hsupp : ∀ i, n i ≠ 0 → 0 < q i := by
      intro i hni
      refine lt_of_le_of_ne (hq_nn i) (Ne.symm fun hqi ↦ ?_)
      have hzero : ∏ j : ι, q j ^ n j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hqi, zero_pow hni])
      linarith
    rw [multinomialLikelihood_eq_exp_neg_klDiv hN hsupp] at heq
    have hexp_eq : Real.exp (-((∑ j : ι, n j : ℕ) : ℝ) *
        discreteKLDiv (empiricalFreq n) q) = 1 := by
      nlinarith
    have hkl_zero : discreteKLDiv (empiricalFreq n) q = 0 := by
      have harg : -((∑ j : ι, n j : ℕ) : ℝ) * discreteKLDiv (empiricalFreq n) q = 0 :=
        Real.exp_injective (by simpa using hexp_eq)
      have hN_ne : -((∑ j : ι, n j : ℕ) : ℝ) ≠ 0 := by
        have hpos : (0 : ℝ) < ((∑ j : ι, n j : ℕ) : ℝ) := by exact_mod_cast hN
        linarith
      exact (mul_eq_zero.mp harg).resolve_left hN_ne
    by_contra hne
    have hkl_pos : 0 < discreteKLDiv (empiricalFreq n) q := by
      refine discreteKLDiv_pos_of_ne (empiricalFreq_nonneg n) hq_nn (sum_empiricalFreq hN) hq_sum
        (fun i hqi ↦ ?_) (Ne.symm hne)
      by_contra hp
      have hni : n i ≠ 0 := fun h0 ↦ hp (by simp [empiricalFreq_def, h0])
      exact (hsupp i hni).ne' hqi
    linarith
  · intro hq
    rw [hq]

/-- KL-divergence pushforward representation of the posterior mean estimator for a level-surface
prior `π(dq) = g(F(q)) dν(q)` and a multinomial likelihood `L(q) = c ∏_i q_i^{n_i}`:
`⟨F | n⟩ = (∫ f * g(f) d(F_* μ₀)) / (∫ g(f) d(F_* μ₀))` where
`μ₀(dq) = exp(-n D_KL(n/n ‖ q)) dν(q)`. -/
theorem posteriorMean_of_comp_prior_multinomial
    {ν : Measure (ι → ℝ)} {π : Measure (ι → ℝ)} {F : (ι → ℝ) → ℝ} {g : ℝ → ℝ}
    {L : (ι → ℝ) → ℝ} {c : ℝ} {n : ι → ℕ}
    (hπ : π = ν.withDensity (fun q ↦ ENNReal.ofReal (g (F q))))
    (hF : Measurable F) (hg : Measurable g) (hg_nn : ∀ q, 0 ≤ g (F q))
    (hc : 0 < c) (hN : 0 < ∑ j : ι, n j)
    (hq_pos : ∀ᵐ q ∂ν, ∀ i, n i ≠ 0 → 0 < q i)
    (hL : ∀ q, L q = c * ∏ i : ι, q i ^ n i)
    (hev : 0 < evidence π L) :
    posteriorMean π L F =
      (∫ f, f * g f ∂((ν.withDensity fun q ↦ ENNReal.ofReal
        (Real.exp (-((∑ j : ι, n j : ℕ) : ℝ) * discreteKLDiv (empiricalFreq n) q))).map F)) /
      (∫ f, g f ∂((ν.withDensity fun q ↦ ENNReal.ofReal
        (Real.exp (-((∑ j : ι, n j : ℕ) : ℝ) * discreteKLDiv (empiricalFreq n) q))).map F)) := by
  have hL_fun : L = fun q ↦ c * ∏ i : ι, q i ^ n i := funext hL
  have hL_meas : Measurable L := by
    rw [hL_fun]
    exact measurable_const.mul
      (Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const _)
  have hL_nn_ν : 0 ≤ᵐ[ν] L := by
    filter_upwards [hq_pos] with q hq
    rw [hL q]
    refine mul_nonneg hc.le (Finset.prod_nonneg fun i _ ↦ ?_)
    by_cases hni : n i = 0
    · simp [hni]
    · exact pow_nonneg (hq i hni).le _
  have hL_nn_π : 0 ≤ᵐ[π] L := by
    rw [hπ]
    exact withDensity_absolutelyContinuous ν _ hL_nn_ν
  rw [posteriorMean_eq_div_integral hL_meas.aemeasurable hL_nn_π hev]
  let φ : (ι → ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (g (F q))
  have hφ_meas : AEMeasurable φ ν := (hg.comp hF).ennreal_ofReal.aemeasurable
  have hφ_top : ∀ᵐ q ∂ν, φ q < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hnum_π : ∫ q, F q * L q ∂π = ∫ q, g (F q) * (F q * L q) ∂ν := by
    rw [hπ, integral_withDensity_eq_integral_toReal_smul₀ hφ_meas hφ_top]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [φ]
    rw [ENNReal.toReal_ofReal (hg_nn q), smul_eq_mul]
  have hden_π : evidence π L = ∫ q, g (F q) * L q ∂ν := by
    rw [evidence_def, hπ, integral_withDensity_eq_integral_toReal_smul₀ hφ_meas hφ_top]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [φ]
    rw [ENNReal.toReal_ofReal (hg_nn q), smul_eq_mul]
  let K : ℝ := c * ∏ i : ι, empiricalFreq n i ^ n i
  have hK_pos : 0 < K := by
    refine mul_pos hc (Finset.prod_pos fun i _ ↦ ?_)
    by_cases hni : n i = 0
    · simp [hni]
    · rw [empiricalFreq_def]
      exact pow_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hni)
        (by exact_mod_cast hN)) _
  let w : (ι → ℝ) → ℝ :=
    fun q ↦ Real.exp (-((∑ j : ι, n j : ℕ) : ℝ) * discreteKLDiv (empiricalFreq n) q)
  have hw_eq : ∀ᵐ q ∂ν, L q = K * w q := by
    filter_upwards [hq_pos] with q hq
    rw [hL q, multinomialLikelihood_eq_exp_neg_klDiv hN hq]
    dsimp only [K, w]
    ring
  have hnum_fac : ∫ q, F q * L q ∂π = K * ∫ q, w q * (F q * g (F q)) ∂ν := by
    rw [hnum_π, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hw_eq] with q hq
    rw [hq]
    ring
  have hden_fac : evidence π L = K * ∫ q, w q * g (F q) ∂ν := by
    rw [hden_π, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hw_eq] with q hq
    rw [hq]
    ring
  rw [hnum_fac, hden_fac, mul_div_mul_left _ _ hK_pos.ne']
  have hkl_meas : Measurable (fun q : ι → ℝ ↦ discreteKLDiv (empiricalFreq n) q) := by
    have hsum_eq : (fun q : ι → ℝ ↦ discreteKLDiv (empiricalFreq n) q) =
        fun q ↦ ∑ i : ι, empiricalFreq n i * Real.log (empiricalFreq n i / q i) := by
      ext q
      exact discreteKLDiv_eq_sum (empiricalFreq n) q
    rw [hsum_eq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_const.div (measurable_pi_apply i)).log)
  have hw_meas : Measurable w := (measurable_const.mul hkl_meas).exp
  let ψ : (ι → ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (w q)
  have hψ_meas : AEMeasurable ψ ν := hw_meas.ennreal_ofReal.aemeasurable
  have hψ_top : ∀ᵐ q ∂ν, ψ q < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let μ₀ : Measure (ι → ℝ) := ν.withDensity ψ
  have hrhs_num : ∫ f, f * g f ∂(μ₀.map F) = ∫ q, w q * (F q * g (F q)) ∂ν := by
    rw [integral_map (f := fun f : ℝ ↦ f * g f) hF.aemeasurable
        (measurable_id.mul hg).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hψ_meas hψ_top]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [ψ, w]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hrhs_den : ∫ f, g f ∂(μ₀.map F) = ∫ q, w q * g (F q) ∂ν := by
    rw [integral_map hF.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hψ_meas hψ_top]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [ψ, w]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  change (∫ q, w q * (F q * g (F q)) ∂ν) / (∫ q, w q * g (F q) ∂ν) =
    (∫ f, f * g f ∂(μ₀.map F)) / (∫ f, g f ∂(μ₀.map F))
  rw [hrhs_num, hrhs_den]

end MultinomialKL

section HierarchicalPrior

variable {Θ Q : Type*} [MeasurableSpace Θ] [MeasurableSpace Q]

/-- Posterior evidence measure `p(f | n) df = (p(n | f) / p(n)) dγ(f)` over the hyperparameter
space `Θ` for a hierarchical prior `κ ∘ₘ γ`. -/
noncomputable def evidencePosteriorMeasure (γ : Measure Θ) (κ : Kernel Θ Q) (L : Q → ℝ) :
    Measure Θ :=
  γ.withDensity fun θ ↦ ENNReal.ofReal (evidence (κ θ) L / evidence (κ ∘ₘ γ) L)

/-- Definitional unfolding of `evidencePosteriorMeasure`. -/
theorem evidencePosteriorMeasure_def (γ : Measure Θ) (κ : Kernel Θ Q) (L : Q → ℝ) :
    evidencePosteriorMeasure γ κ L =
      γ.withDensity fun θ ↦ ENNReal.ofReal (evidence (κ θ) L / evidence (κ ∘ₘ γ) L) := by rfl

/-- Integration against a kernel-measure composition `κ ∘ₘ γ`. -/
private lemma integral_comp_measure_eq (γ : Measure Θ) (κ : Kernel Θ Q)
    [SFinite γ] [IsSFiniteKernel κ] {f : Q → ℝ} (hf : Integrable f (κ ∘ₘ γ)) :
    ∫ q, f q ∂(κ ∘ₘ γ) = ∫ θ, ∫ q, f q ∂(κ θ) ∂γ := by
  have hprod : Integrable (fun p : Θ × Q ↦ f p.2) (γ ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hf.aestronglyMeasurable).mpr hf
  have hmeas : AEStronglyMeasurable f ((γ ⊗ₘ κ).map Prod.snd) := by
    have hsnd : (γ ⊗ₘ κ).map Prod.snd = κ ∘ₘ γ := Measure.snd_compProd γ κ
    rw [hsnd]
    exact hf.aestronglyMeasurable
  rw [← Measure.snd_compProd γ κ, Measure.snd,
    integral_map measurable_snd.aemeasurable hmeas, Measure.integral_compProd hprod]

/-- Total marginal likelihood equals the mixing-measure integral of the conditional marginal
likelihoods: `p(n) = ∫ p(n | f) dγ(f)`. -/
theorem evidence_comp_eq_integral (γ : Measure Θ) (κ : Kernel Θ Q) [SFinite γ] [IsSFiniteKernel κ]
    {L : Q → ℝ} (hL : Integrable L (κ ∘ₘ γ)) :
    evidence (κ ∘ₘ γ) L = ∫ θ, evidence (κ θ) L ∂γ := by
  simp only [evidence_def]
  exact integral_comp_measure_eq γ κ hL

/-- For a nonnegative integrable likelihood with positive total evidence, the hyperparameter
posterior `evidencePosteriorMeasure γ κ L` is a probability measure. -/
theorem isProbabilityMeasure_evidencePosteriorMeasure (γ : Measure Θ) (κ : Kernel Θ Q)
    [SFinite γ] [IsSFiniteKernel κ] {L : Q → ℝ}
    (hL_nn : ∀ θ, 0 ≤ᵐ[κ θ] L) (hL_int : Integrable L (κ ∘ₘ γ))
    (hev : 0 < evidence (κ ∘ₘ γ) L) :
    IsProbabilityMeasure (evidencePosteriorMeasure γ κ L) := by
  constructor
  rw [evidencePosteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hev_nn : 0 ≤ᵐ[γ] fun θ ↦ evidence (κ θ) L / evidence (κ ∘ₘ γ) L :=
    Filter.Eventually.of_forall fun θ ↦
      div_nonneg (integral_nonneg_of_ae (hL_nn θ)) hev.le
  have hnorm_int : Integrable (fun θ ↦ ∫ q, ‖L q‖ ∂(κ θ)) γ :=
    Measure.integrable_integral_norm_of_integrable_comp hL_int
  have h_eq : (fun θ ↦ ∫ q, ‖L q‖ ∂(κ θ)) = fun θ ↦ evidence (κ θ) L := by
    ext θ
    rw [evidence_def]
    refine integral_congr_ae ?_
    filter_upwards [hL_nn θ] with q hq
    exact Real.norm_of_nonneg hq
  have hev_int : Integrable (fun θ ↦ evidence (κ θ) L / evidence (κ ∘ₘ γ) L) γ :=
    (h_eq ▸ hnorm_int).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hev_int hev_nn, integral_div,
    ← evidence_comp_eq_integral γ κ hL_int, div_self hev.ne', ENNReal.ofReal_one]

/-- Hierarchical decomposition of the posterior mean estimator:
`⟨F | n⟩ = ∫ ⟨F | n, f⟩ dp(f | n)`. -/
theorem posteriorMean_comp_eq_integral (γ : Measure Θ) (κ : Kernel Θ Q)
    [SFinite γ] [IsSFiniteKernel κ] {L F : Q → ℝ}
    (hL_meas : Measurable L) (hL_nn : ∀ q, 0 ≤ L q)
    (hFL_int : Integrable (fun q ↦ F q * L q) (κ ∘ₘ γ))
    (hev : 0 < evidence (κ ∘ₘ γ) L)
    (hev_pos : ∀ᵐ θ ∂γ, 0 < evidence (κ θ) L) :
    posteriorMean (κ ∘ₘ γ) L F =
      ∫ θ, posteriorMean (κ θ) L F ∂(evidencePosteriorMeasure γ κ L) := by
  rw [posteriorMean_eq_div_integral hL_meas.aemeasurable
    (Filter.Eventually.of_forall hL_nn) hev]
  rw [evidencePosteriorMeasure_def]
  have hθ_meas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal (evidence (κ θ) L / evidence (κ ∘ₘ γ) L)) γ := by
    have h1 : Measurable (fun θ ↦ ∫ q, L q ∂(κ θ)) :=
      hL_meas.stronglyMeasurable.integral_kernel.measurable
    exact ((h1.div_const _).aemeasurable).ennreal_ofReal
  have h_lt_top : ∀ᵐ θ ∂γ,
      ENNReal.ofReal (evidence (κ θ) L / evidence (κ ∘ₘ γ) L) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hθ_meas h_lt_top]
  have h_ae : (fun θ ↦ (ENNReal.ofReal (evidence (κ θ) L / evidence (κ ∘ₘ γ) L)).toReal •
      posteriorMean (κ θ) L F) =ᵐ[γ]
      fun θ ↦ (evidence (κ ∘ₘ γ) L)⁻¹ * ∫ q, F q * L q ∂(κ θ) := by
    filter_upwards [hev_pos] with θ hθ
    rw [ENNReal.toReal_ofReal (div_nonneg hθ.le hev.le), smul_eq_mul,
      posteriorMean_eq_div_integral hL_meas.aemeasurable
        (Filter.Eventually.of_forall hL_nn) hθ]
    field_simp [hθ.ne', hev.ne']
  rw [integral_congr_ae h_ae, integral_const_mul, ← integral_comp_measure_eq γ κ hFL_int,
    div_eq_inv_mul]

end HierarchicalPrior

end Papers.arxiv_2112_00671
