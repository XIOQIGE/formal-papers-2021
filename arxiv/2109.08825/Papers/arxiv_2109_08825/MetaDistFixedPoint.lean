module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08825.MetaDistribution
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2109_08825.Defs
import TauCeti.Probability.Cdf
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.Quantile

/-!
# Theorem 1 Fixed-Point Existence (`thm:Meta_SINR`, eq. (11))

Complements `MetaDistribution.lean` for Section III.B (`thm:Meta_SINR`, eq. (11)) of
`arXiv:2109.08825v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
for **every** spatial intensity `λ ≥ 0` (with `0 < θ, r, ρ`, `2 < α`, `0 < ξ ≤ 1`, `0 ≤ p < 1`),
`exists_metaDist_fixedPoint` constructs a probability law `F` on `[0, 1]` and a marked PPP `M` of
intensity `(λ dx) ⊗ F` solving the stationary fixed-point law
`HasLaw (metaCondSuccessProb θ r α ρ p ξ ∘ M) F P`. The proof uses stochastic-dominance monotonicity
of `metaDistStep` via quantile coupling, pointwise convergence of the monotone quantile sequence
from `Measure.dirac 0`, and polynomial/Weierstrass moment identification against `metaMoment`.
(See `BetaApproxConv.lean` for Corollary 1 convergence proofs.)
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Polynomial Topology

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private instance instSigmaFinite_ofReal_smul_volume (lam : ℝ) :
    SigmaFinite (ENNReal.ofReal lam • (volume : Measure E2)) := by
  rw [ENNReal.ofReal]; infer_instance

/-- Canonical one-step operator for Theorem 1 (`thm:Meta_SINR`): maps a mark law `F : Measure ℝ`
to the law of `metaCondSuccessProb theta r alpha rho p xi` under the Poisson law of intensity
`(ENNReal.ofReal lam • volume).prod F`. -/
def metaDistStep (theta r alpha rho lam xi p : ℝ) (F : Measure ℝ) [SigmaFinite F] :
    Measure ℝ :=
  let _ : SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    rw [ENNReal.ofReal]; infer_instance
  (((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F).poissonLaw).map
    (metaCondSuccessProb theta r alpha rho p xi)

/-- Defining equation for `metaDistStep`. -/
theorem metaDistStep_def (theta r alpha rho lam xi p : ℝ) (F : Measure ℝ) [SigmaFinite F] :
    metaDistStep theta r alpha rho lam xi p F =
      let _ : SigmaFinite (ENNReal.ofReal lam •
          (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
        rw [ENNReal.ofReal]; infer_instance
      (((ENNReal.ofReal lam •
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F).poissonLaw).map
          (metaCondSuccessProb theta r alpha rho p xi) :=
  (rfl)

/-- `metaDistStep ... F` is a probability measure whenever `F` is a probability measure. -/
theorem isProbabilityMeasure_metaDistStep (theta r alpha rho lam xi p : ℝ)
    (F : Measure ℝ) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (metaDistStep theta r alpha rho lam xi p F) := by
  have _ := instSigmaFinite_ofReal_smul_volume lam
  have _ : IsProbabilityMeasure
      (((ENNReal.ofReal lam • (volume : Measure E2)).prod F).poissonLaw) :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _).isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_metaCondSuccessProb theta r alpha rho p xi).aemeasurable).mpr inferInstance

/-- `metaDistStep ... F` is supported a.e. on `[0, 1]` whenever `0 < θ, r, ρ`. -/
theorem ae_mem_Icc_metaDistStep {theta r alpha rho lam xi p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (F : Measure ℝ) [SigmaFinite F] :
    ∀ᵐ t ∂metaDistStep theta r alpha rho lam xi p F, t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [metaDistStep_def]
  dsimp only
  have hmeas : MeasurableSet {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc
  rw [ae_map_iff (measurable_metaCondSuccessProb theta r alpha rho p xi).aemeasurable hmeas]
  exact ae_of_all _ fun ν ↦ ⟨metaCondSuccessProb_nonneg theta r alpha rho p xi ν,
    metaCondSuccessProb_le_one p xi htheta hr hrho ν⟩

private def cdfLE (F₁ F₂ : Measure ℝ) : Prop :=
  ∀ x : ℝ, ProbabilityTheory.cdf F₂ x ≤ ProbabilityTheory.cdf F₁ x

private lemma cdfLE_dirac_zero {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : ∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1) : cdfLE (Measure.dirac 0) F := by
  intro x
  by_cases hx : x < 0
  · have hsub : Set.Iic x ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro y hy hmem; exact (not_le_of_gt hx) (hmem.1.trans hy)
    have h0 : F (Set.Iic x) = 0 := measure_mono_null hsub (ae_iff.mp hF)
    have hcdf : ProbabilityTheory.cdf F x = 0 := by
      rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
    rw [hcdf]
    exact cdf_nonneg _ x
  · have hx0 : 0 ≤ x := not_lt.mp hx
    have hdir : ProbabilityTheory.cdf (Measure.dirac (0 : ℝ)) x = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (Set.mem_Iic.mpr hx0)]
      simp
    rw [hdir]
    exact cdf_le_one F x

private lemma quantile_mem_Icc_of_ae_mem_Icc {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : ∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    F.quantile u ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · by_contra hlt
    have hq : F.quantile u < 0 := not_le.mp hlt
    have hsub : Set.Iic (F.quantile u) ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro y hy hmem; exact (not_le_of_gt hq) (hmem.1.trans hy)
    have h0 : F (Set.Iic (F.quantile u)) = 0 := measure_mono_null hsub (ae_iff.mp hF)
    have hcdf : ProbabilityTheory.cdf F (F.quantile u) = 0 := by
      rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
    have hle := Measure.le_cdf_quantile F hu.2
    linarith [hu.1]
  · rw [Measure.quantile_le_iff F hu.1 hu.2]
    have hcdf1 : ProbabilityTheory.cdf F 1 = 1 :=
      Measure.cdf_eq_one_of_ae_le F (hF.mono fun _ ht ↦ ht.2)
    rw [hcdf1]
    exact hu.2.le

private lemma metaCondSuccessProbFactor_mono {theta r alpha p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p)
    (x : E2) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) :
    metaCondSuccessProbFactor theta r alpha p xi (x, t₁) ≤
      metaCondSuccessProbFactor theta r alpha p xi (x, t₂) := by
  rw [metaCondSuccessProbFactor_eq, metaCondSuccessProbFactor_eq]
  have h1mx : 0 ≤ 1 - xi := sub_nonneg.mpr hxi1
  have hden1 : 0 < xi + (1 - xi) * p * t₁ := by positivity
  have hpath : 0 < 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) := by
    have : 0 ≤ ‖x‖ ^ alpha / (theta * r ^ alpha) :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg x) alpha) (by positivity)
    linarith
  have hden12 : xi + (1 - xi) * p * t₁ ≤ xi + (1 - xi) * p * t₂ := by gcongr
  have hfrac : p * (xi / (xi + (1 - xi) * p * t₂)) / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ≤
      p * (xi / (xi + (1 - xi) * p * t₁)) / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) := by
    gcongr
  linarith

private def metaLogFactor (theta r alpha p xi : ℝ) (z : E2 × ℝ) : ℝ≥0∞ :=
  if metaCondSuccessProbFactor theta r alpha p xi z ≤ 0 then ⊤
  else ENNReal.ofReal (-Real.log (metaCondSuccessProbFactor theta r alpha p xi z))

private lemma measurable_metaLogFactor (theta r alpha p xi : ℝ) :
    Measurable (metaLogFactor theta r alpha p xi) := by
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurable_metaCondSuccessProbFactor theta r alpha p xi) measurableSet_Iic
  · exact ((measurable_metaCondSuccessProbFactor theta r alpha p xi).log.neg).ennreal_ofReal

private lemma cdfLE_metaDistStep_mono {theta r alpha rho lam xi p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) {F₁ F₂ : Measure ℝ}
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    (hF₁ : ∀ᵐ t ∂F₁, t ∈ Set.Icc (0 : ℝ) 1) (hF₂ : ∀ᵐ t ∂F₂, t ∈ Set.Icc (0 : ℝ) 1)
    (hLE : cdfLE F₁ F₂) :
    cdfLE (metaDistStep theta r alpha rho lam xi p F₁)
      (metaDistStep theta r alpha rho lam xi p F₂) := by
  let Λx : Measure E2 := ENNReal.ofReal lam • (volume : Measure E2)
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure U := ⟨by
    simp only [U, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let Q : Measure (Measure (E2 × ℝ)) := (Λx.prod U).poissonLaw
  have hQ : IsPoissonRandomMeasure Q id (Λx.prod U) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (Λx.prod U)
  have _ : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let pushF : Measure ℝ → E2 × ℝ → E2 × ℝ := fun F ↦ Prod.map id F.quantile
  have hpush_meas : ∀ F : Measure ℝ, Measurable (pushF F) := fun F ↦
    measurable_id.prodMap (Measure.measurable_quantile F)
  have hM₁ : IsPoissonRandomMeasure Q (fun ω ↦ ω.map (pushF F₁)) (Λx.prod F₁) := by
    have hmp : MeasurePreserving (pushF F₁) (Λx.prod U) (Λx.prod F₁) :=
      (MeasurePreserving.id Λx).prod (Measure.measurePreserving_quantile F₁)
    simpa only [id_eq, hmp.map_eq] using hQ.map (hpush_meas F₁)
  have hM₂ : IsPoissonRandomMeasure Q (fun ω ↦ ω.map (pushF F₂)) (Λx.prod F₂) := by
    have hmp : MeasurePreserving (pushF F₂) (Λx.prod U) (Λx.prod F₂) :=
      (MeasurePreserving.id Λx).prod (Measure.measurePreserving_quantile F₂)
    simpa only [id_eq, hmp.map_eq] using hQ.map (hpush_meas F₂)
  have hlaw₁ : metaDistStep theta r alpha rho lam xi p F₁ =
      Q.map (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (ω.map (pushF F₁))) := by
    rw [metaDistStep_def]
    dsimp only
    rw [← hM₁.hasLaw_poissonLaw.map_eq,
      Measure.map_map (measurable_metaCondSuccessProb theta r alpha rho p xi) hM₁.measurable]
    rfl
  have hlaw₂ : metaDistStep theta r alpha rho lam xi p F₂ =
      Q.map (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (ω.map (pushF F₂))) := by
    rw [metaDistStep_def]
    dsimp only
    rw [← hM₂.hasLaw_poissonLaw.map_eq,
      Measure.map_map (measurable_metaCondSuccessProb theta r alpha rho p xi) hM₂.measurable]
    rfl
  have hnull_Ioo : (Λx.prod U) (Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    rw [Measure.prod_prod]
    have hU0 : U (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
      simp [U, Measure.restrict_apply measurableSet_Ioo.compl]
    simp [hU0]
  have hae_Q : ∀ᵐ ω ∂Q, ω (Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 :=
    hQ.ae_eq_zero hnull_Ioo
  have hq_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1, F₁.quantile u ≤ F₂.quantile u := fun u hu ↦
    (Measure.cdf_le_iff_quantile_le F₁ F₂).mp hLE u hu.1 hu.2
  have hae_mono : ∀ᵐ ω ∂Q,
      metaCondSuccessProb theta r alpha rho p xi (ω.map (pushF F₁)) ≤
        metaCondSuccessProb theta r alpha rho p xi (ω.map (pushF F₂)) := by
    refine hae_Q.mono fun ω hω ↦ ?_
    have hae_z : ∀ᵐ z ∂ω, z.2 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      convert hω using 2
      ext z; simp
    have hlint1 : (∫⁻ w, metaLogFactor theta r alpha p xi w ∂(ω.map (pushF F₁))) =
        ∫⁻ z, metaLogFactor theta r alpha p xi (pushF F₁ z) ∂ω :=
      lintegral_map (measurable_metaLogFactor theta r alpha p xi) (hpush_meas F₁)
    have hlint2 : (∫⁻ w, metaLogFactor theta r alpha p xi w ∂(ω.map (pushF F₂))) =
        ∫⁻ z, metaLogFactor theta r alpha p xi (pushF F₂ z) ∂ω :=
      lintegral_map (measurable_metaLogFactor theta r alpha p xi) (hpush_meas F₂)
    have hlint_le : (∫⁻ w, metaLogFactor theta r alpha p xi w ∂(ω.map (pushF F₂))) ≤
        ∫⁻ w, metaLogFactor theta r alpha p xi w ∂(ω.map (pushF F₁)) := by
      rw [hlint1, hlint2]
      refine lintegral_mono_ae (hae_z.mono fun z hz ↦ ?_)
      have hq1 := quantile_mem_Icc_of_ae_mem_Icc hF₁ hz
      have hq2 := quantile_mem_Icc_of_ae_mem_Icc hF₂ hz
      have hq12 : F₁.quantile z.2 ≤ F₂.quantile z.2 := hq_le z.2 hz
      have hf1_pos : 0 < metaCondSuccessProbFactor theta r alpha p xi (pushF F₁ z) :=
        metaCondSuccessProbFactor_pos htheta hr hxi0 hxi1 hp0 hp1 hq1.1
      have hf2_pos : 0 < metaCondSuccessProbFactor theta r alpha p xi (pushF F₂ z) :=
        metaCondSuccessProbFactor_pos htheta hr hxi0 hxi1 hp0 hp1 hq2.1
      have hf12 : metaCondSuccessProbFactor theta r alpha p xi (pushF F₁ z) ≤
          metaCondSuccessProbFactor theta r alpha p xi (pushF F₂ z) :=
        metaCondSuccessProbFactor_mono htheta hr hxi0 hxi1 hp0 z.1 hq1.1 hq12
      have hf2_le1 : metaCondSuccessProbFactor theta r alpha p xi (pushF F₂ z) ≤ 1 :=
        metaCondSuccessProbFactor_le_one htheta hr hxi0 hxi1 hp0 hq2.1
      dsimp only [metaLogFactor]
      rw [ite_eq_right (not_le.mpr hf2_pos), ite_eq_right (not_le.mpr hf1_pos)]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hf1_pos hf12))
    rw [metaCondSuccessProb_def, metaCondSuccessProb_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hlint_le)
  intro x
  rw [hlaw₁, hlaw₂]
  rw [Measure.cdf_map Q (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (ω.map (pushF F₂)))
      ((measurable_metaCondSuccessProb theta r alpha rho p xi).comp hM₂.measurable).aemeasurable,
    Measure.cdf_map Q (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (ω.map (pushF F₁)))
      ((measurable_metaCondSuccessProb theta r alpha rho p xi).comp hM₁.measurable).aemeasurable]
  simp only [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae ?_)
  exact hae_mono.mono fun ω hω h2 ↦ hω.trans h2

private lemma integral_pow_poly_eq_of_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν) (P : ℝ[X]) :
    ∫ x, P.eval x ∂μ = ∫ x, P.eval x ∂ν := by
  have hint_pow : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1) → ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ := by
    intro ρ _ hρ k
    refine Integrable.of_bound (measurable_id.pow_const k).aestronglyMeasurable 1 ?_
    refine hρ.mono fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg hx.1 k)]
    exact pow_le_one₀ hx.1 hx.2
  have heq : ∀ s : Finset ℕ,
      ∫ x, (∑ k ∈ s, P.coeff k * x ^ k) ∂μ = ∫ x, (∑ k ∈ s, P.coeff k * x ^ k) ∂ν := by
    intro s
    rw [integral_finsetSum _ (fun k _ ↦ (hint_pow μ hμ k).const_mul _),
      integral_finsetSum _ (fun k _ ↦ (hint_pow ν hν k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hmom k]
  simpa only [Polynomial.eval_eq_sum_range] using heq (Finset.range (P.natDegree + 1))

private lemma integral_continuousOn_eq_of_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_meas : Measurable g) :
    ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
  have hμ_int : Integrable g μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    exact Integrable.of_bound hg_meas.aestronglyMeasurable M (hμ.mono fun x hx ↦ hM x hx)
  have hν_int : Integrable g ν := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    exact Integrable.of_bound hg_meas.aestronglyMeasurable M (hν.mono fun x hx ↦ hM x hx)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg_cont (ε / 2) hhalf
  obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  have hP_int_μ : Integrable (fun x ↦ P.eval x) μ :=
    Integrable.of_bound P.continuous.measurable.aestronglyMeasurable MP
      (hμ.mono fun x hx ↦ hMP x hx)
  have hP_int_ν : Integrable (fun x ↦ P.eval x) ν :=
    Integrable.of_bound P.continuous.measurable.aestronglyMeasurable MP
      (hν.mono fun x hx ↦ hMP x hx)
  have hbound : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1) →
      Integrable g ρ → Integrable (fun x ↦ P.eval x) ρ →
      ‖∫ x, g x ∂ρ - ∫ x, P.eval x ∂ρ‖ ≤ ε / 2 := by
    intro ρ _ hρ hgρ hPρ
    rw [← integral_sub hgρ hPρ]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖g x - P.eval x‖ ∂ρ
        ≤ ∫ _, ε / 2 ∂ρ := by
          refine integral_mono_ae (hgρ.sub hPρ).norm (integrable_const _) ?_
          exact hρ.mono fun x hx ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (hP x hx).le
      _ = ε / 2 := by simp [integral_const]
  have h1 := hbound μ hμ hμ_int hP_int_μ
  have h2 := hbound ν hν hν_int hP_int_ν
  have heq_P : ∫ x, P.eval x ∂μ = ∫ x, P.eval x ∂ν :=
    integral_pow_poly_eq_of_moments hμ hν hmom P
  rw [Real.dist_eq]
  calc |∫ x, g x ∂μ - ∫ x, g x ∂ν|
      = |(∫ x, g x ∂μ - ∫ x, P.eval x ∂μ) + (∫ x, P.eval x ∂ν - ∫ x, g x ∂ν)| := by
        rw [heq_P]; ring_nf
    _ ≤ |∫ x, g x ∂μ - ∫ x, P.eval x ∂μ| + |∫ x, P.eval x ∂ν - ∫ x, g x ∂ν| :=
        abs_add_le _ _
    _ = ‖∫ x, g x ∂μ - ∫ x, P.eval x ∂μ‖ + ‖∫ x, g x ∂ν - ∫ x, P.eval x ∂ν‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (∫ x, P.eval x ∂ν)]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

private lemma eq_of_moments_on_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν) :
    μ = ν := by
  refine Measure.eq_of_cdf μ ν ?_
  ext b
  by_cases hb0 : b < 0
  · have hc : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        (∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1) → ProbabilityTheory.cdf ρ b = 0 := by
      intro ρ _ hρ
      have hsub : Set.Iic b ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
        intro y hy hmem; exact (not_le_of_gt hb0) (hmem.1.trans hy)
      have h0 : ρ (Set.Iic b) = 0 := measure_mono_null hsub (ae_iff.mp hρ)
      rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
    rw [hc μ hμ, hc ν hν]
  · have hb0' : 0 ≤ b := not_lt.mp hb0
    by_cases hb1 : 1 ≤ b
    · rw [Measure.cdf_eq_one_of_ae_le μ (hμ.mono fun _ ht ↦ ht.2.trans hb1),
        Measure.cdf_eq_one_of_ae_le ν (hν.mono fun _ ht ↦ ht.2.trans hb1)]
    · let φ : ℕ → ℝ → ℝ := fun k x ↦ max 0 (min 1 (1 - ((k : ℝ) + 1) * (x - b)))
      have hφ_cont : ∀ k : ℕ, Continuous (φ k) := fun k ↦ by dsimp only [φ]; fun_prop
      have hφ_bound : ∀ k x, ‖φ k x‖ ≤ (1 : ℝ) := fun k x ↦ by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      have hφ_eq : ∀ k : ℕ, ∫ x, φ k x ∂μ = ∫ x, φ k x ∂ν := fun k ↦
        integral_continuousOn_eq_of_moments hμ hν hmom (hφ_cont k).continuousOn
          (hφ_cont k).measurable
      have hφ_lim : ∀ x : ℝ,
          Tendsto (fun k : ℕ ↦ φ k x) atTop
            (𝓝 ((Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) x)) := by
        intro x
        by_cases hx : x ≤ b
        · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
          refine tendsto_const_nhds.congr fun k ↦ ?_
          have h1 : 1 ≤ 1 - ((k : ℝ) + 1) * (x - b) := by
            have hle : ((k : ℝ) + 1) * (x - b) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
            linarith
          dsimp only [φ]
          rw [min_eq_left h1, max_eq_right zero_le_one]
        · have hx' : 0 < x - b := sub_pos.mpr (not_le.mp hx)
          rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx)]
          obtain ⟨K, hK⟩ := exists_nat_gt (1 / (x - b))
          refine tendsto_const_nhds.congr' (eventually_ge_atTop K |>.mono fun k hk ↦ ?_)
          have hk1 : 1 / (x - b) < (k : ℝ) + 1 := by
            have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          have hmul : 1 ≤ ((k : ℝ) + 1) * (x - b) := by
            have := (div_lt_iff₀ hx').mp hk1
            linarith
          have hnonpos : 1 - ((k : ℝ) + 1) * (x - b) ≤ 0 := by linarith
          dsimp only [φ]
          rw [min_eq_right (hnonpos.trans zero_le_one), max_eq_left hnonpos]
      have hμ_tend : Tendsto (fun k : ℕ ↦ ∫ x, φ k x ∂μ) atTop
          (𝓝 (∫ x, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (hφ_cont k).measurable.aestronglyMeasurable) (integrable_const _)
          (fun k ↦ ae_of_all _ (hφ_bound k)) (ae_of_all _ hφ_lim)
      have hν_tend : Tendsto (fun k : ℕ ↦ ∫ x, φ k x ∂ν) atTop
          (𝓝 (∫ x, (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) x ∂ν)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (hφ_cont k).measurable.aestronglyMeasurable) (integrable_const _)
          (fun k ↦ ae_of_all _ (hφ_bound k)) (ae_of_all _ hφ_lim)
      have hμ_tend' :
          Tendsto (fun k : ℕ ↦ ∫ x, φ k x ∂μ) atTop (𝓝 (ProbabilityTheory.cdf μ b)) := by
        simpa [integral_indicator_one measurableSet_Iic, cdf_eq_real] using hμ_tend
      have hν_tend' :
          Tendsto (fun k : ℕ ↦ ∫ x, φ k x ∂ν) atTop (𝓝 (ProbabilityTheory.cdf ν b)) := by
        simpa [integral_indicator_one measurableSet_Iic, cdf_eq_real] using hν_tend
      simp_rw [hφ_eq] at hμ_tend'
      exact tendsto_nhds_unique hμ_tend' hν_tend'

private noncomputable def metaDistIterPair (theta r alpha rho lam xi p : ℝ) :
    ℕ → { F : Measure ℝ // IsProbabilityMeasure F }
  | 0 => ⟨Measure.dirac 0, inferInstance⟩
  | n + 1 =>
    let prev := metaDistIterPair theta r alpha rho lam xi p n
    let _ := prev.2
    ⟨metaDistStep theta r alpha rho lam xi p prev.1,
      isProbabilityMeasure_metaDistStep theta r alpha rho lam xi p prev.1⟩

/-- **Theorem 1 Fixed-Point Existence (`thm:Meta_SINR`, eq. (11)) for all `λ ≥ 0`**:
for any `0 ≤ lam`, `0 < theta`, `0 < r`, `0 < rho`, `2 < alpha`, `0 < xi ≤ 1`, and `0 ≤ p < 1`,
there exist a probability law `F` a.e. supported on `[0, 1]`, a probability space `(Ω, P)`, and
a marked Poisson random measure `M` with intensity `(ENNReal.ofReal lam • volume).prod F`
such that `metaCondSuccessProb θ r α ρ p ξ (M ω)` has exact law `F`, i.e., `F` is a
stationary fixed point of `metaDistStep` satisfying `metaDist_fixedPoint_eq`. -/
theorem exists_metaDist_fixedPoint {lam theta r alpha rho p xi : ℝ}
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (F : Measure ℝ),
      IsProbabilityMeasure F ∧
      IsPoissonRandomMeasure P M
        ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F) ∧
      (∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1) ∧
      HasLaw (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)) F P := by
  let step := fun (F : Measure ℝ) [SigmaFinite F] ↦ metaDistStep theta r alpha rho lam xi p F
  let Fpair := metaDistIterPair theta r alpha rho lam xi p
  let Fseq : ℕ → Measure ℝ := fun n ↦ (Fpair n).1
  have hFprob : ∀ n : ℕ, IsProbabilityMeasure (Fseq n) := fun n ↦ (Fpair n).2
  have hFicc : ∀ n : ℕ, ∀ᵐ t ∂Fseq n, t ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    cases n with
    | zero =>
      simp only [Fseq, Fpair, metaDistIterPair, ae_dirac_eq, eventually_pure, Set.mem_Icc]
      exact ⟨le_rfl, zero_le_one⟩
    | succ n =>
      let _ := hFprob n
      exact ae_mem_Icc_metaDistStep htheta hr hrho (Fseq n)
  have hFmono : ∀ n : ℕ, cdfLE (Fseq n) (Fseq (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have _ := hFprob 1
      exact cdfLE_dirac_zero (hFicc 1)
    | succ n ih =>
      have _ := hFprob n
      have _ := hFprob (n + 1)
      exact cdfLE_metaDistStep_mono htheta hr hxi0 hxi1 hp0 hp1 (hFicc n) (hFicc (n + 1)) ih
  have hq_mono : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Monotone fun n : ℕ ↦ (Fseq n).quantile u := by
    intro u hu
    refine monotone_nat_of_le_succ fun n ↦ ?_
    exact (Measure.cdf_le_iff_quantile_le (Fseq n) (Fseq (n + 1))).mp (hFmono n) u hu.1 hu.2
  have hq_icc : ∀ n : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1, (Fseq n).quantile u ∈ Set.Icc (0 : ℝ) 1 :=
    fun n _ hu ↦ let _ := hFprob n; quantile_mem_Icc_of_ae_mem_Icc (hFicc n) hu
  let qInf : ℝ → ℝ := fun u ↦
    if u ∈ Set.Ioo (0 : ℝ) 1 then (⨆ n : ℕ, ((Fseq n).quantile u : EReal)).toReal else 0
  have hqInf_meas : Measurable qInf := by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact (Measurable.iSup fun n ↦
      measurable_coe_real_ereal.comp (Measure.measurable_quantile (Fseq n))).ereal_toReal
  have hqInf_icc : ∀ u ∈ Set.Ioo (0 : ℝ) 1, qInf u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u hu
    dsimp only [qInf]
    rw [ite_eq_left hu]
    let S : EReal := ⨆ n : ℕ, ((Fseq n).quantile u : EReal)
    have hlo : (0 : EReal) ≤ S :=
      le_iSup_of_le 0 (EReal.coe_le_coe_iff.mpr (hq_icc 0 u hu).1)
    have hhi : S ≤ (1 : EReal) :=
      iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (hq_icc n u hu).2
    have hS_ne_bot : S ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot 0)) hlo)
    refine ⟨EReal.toReal_nonneg hlo, ?_⟩
    simpa only [EReal.toReal_one] using EReal.toReal_le_toReal hhi hS_ne_bot (EReal.coe_ne_top 1)
  have hqInf_tend : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Fseq n).quantile u) atTop (𝓝 (qInf u)) := by
    intro u hu
    let S : EReal := ⨆ n : ℕ, ((Fseq n).quantile u : EReal)
    have hlo : (0 : EReal) ≤ S :=
      le_iSup_of_le 0 (EReal.coe_le_coe_iff.mpr (hq_icc 0 u hu).1)
    have hhi : S ≤ (1 : EReal) :=
      iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (hq_icc n u hu).2
    have hS_ne_bot : S ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot 0)) hlo)
    have hS_ne_top : S ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hhi (lt_top_iff_ne_top.mpr (EReal.coe_ne_top 1)))
    have hS_eq : (qInf u : EReal) = S := by
      dsimp only [qInf]
      rw [ite_eq_left hu]
      exact EReal.coe_toReal hS_ne_top hS_ne_bot
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : ((qInf u - ε : ℝ) : EReal) < S := by
      rw [← hS_eq, EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : qInf u - ε < (Fseq n).quantile u :=
      (EReal.coe_lt_coe_iff.mp hN).trans_le (hq_mono u hu hn)
    have h2 : (Fseq n).quantile u ≤ qInf u := by
      rw [← EReal.coe_le_coe_iff, hS_eq]
      exact le_iSup (fun k ↦ ((Fseq k).quantile u : EReal)) n
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure U := ⟨by
    simp only [U, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let Finf : Measure ℝ := U.map qInf
  have hFinf_prob : IsProbabilityMeasure Finf :=
    (Measure.isProbabilityMeasure_map_iff hqInf_meas.aemeasurable).mpr inferInstance
  have hFinf_icc : ∀ᵐ t ∂Finf, t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [Finf]
    have hmeas_icc : MeasurableSet {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc
    rw [ae_map_iff hqInf_meas.aemeasurable hmeas_icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ hqInf_icc u hu
  have h_weak : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc (0 : ℝ) 1) → Measurable g →
      Tendsto (fun n : ℕ ↦ ∫ x, g x ∂Fseq n) atTop (𝓝 (∫ x, g x ∂Finf)) := by
    intro g hg_cont hg_meas
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hint_U : Tendsto (fun n : ℕ ↦ ∫ u, g ((Fseq n).quantile u) ∂U) atTop
        (𝓝 (∫ u, g (qInf u) ∂U)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun n ↦ (hg_meas.comp (Measure.measurable_quantile (Fseq n))).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ?_) ?_
      · exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ hM _ (hq_icc n u hu)
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_
        exact (hg_cont.continuousWithinAt (hqInf_icc u hu)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hqInf_tend u hu)
            (Filter.Eventually.of_forall fun n ↦ hq_icc n u hu))
    have h_lhs : ∀ n : ℕ, ∫ x, g x ∂Fseq n = ∫ u, g ((Fseq n).quantile u) ∂U := fun n ↦ by
      let _ := hFprob n
      conv_lhs => rw [← Measure.map_quantile_volume_Ioo (Fseq n)]
      exact integral_map (Measure.measurable_quantile (Fseq n)).aemeasurable
        hg_meas.aestronglyMeasurable
    have h_rhs : ∫ x, g x ∂Finf = ∫ u, g (qInf u) ∂U :=
      integral_map hqInf_meas.aemeasurable hg_meas.aestronglyMeasurable
    simpa only [← h_lhs, ← h_rhs] using hint_U
  have hmom_eq : ∀ m : ℕ, ∫ x, x ^ m ∂Finf = ∫ x, x ^ m ∂step Finf := by
    intro m
    have h1 : Tendsto (fun n : ℕ ↦ ∫ x, x ^ m ∂Fseq (n + 1)) atTop (𝓝 (∫ x, x ^ m ∂Finf)) :=
      (h_weak (fun x ↦ x ^ m) (continuous_id.pow m).continuousOn
        (measurable_id.pow_const m)).comp (tendsto_add_atTop_nat 1)
    have h_step_mom : ∀ n : ℕ,
        ∫ x, x ^ m ∂Fseq (n + 1) = metaMoment theta r alpha rho lam xi p (Fseq n) m := by
      intro n
      let _ := hFprob n
      let Λx : Measure E2 := ENNReal.ofReal lam • (volume : Measure E2)
      have hM_n := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (Λx.prod (Fseq n))
      have hpow := integral_metaCondSuccessProb_pow_eq (rho := rho) hM_n hlam htheta hr halpha
        hxi0 hxi1 hp0 hp1 (hFicc n) m
      rw [← hpow]
      dsimp only [Fseq, Fpair, metaDistIterPair]
      rw [metaDistStep_def]
      simpa only [id_eq] using
        integral_map (measurable_metaCondSuccessProb theta r alpha rho p xi).aemeasurable
          (measurable_id.pow_const m).aestronglyMeasurable
    have h_ker_tend : ∀ k : ℕ,
        Tendsto (fun n : ℕ ↦ ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂Fseq n) atTop
          (𝓝 (∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂Finf)) := by
      intro k
      let fk : ℝ → ℝ := fun t ↦ (p * xi / (xi + (1 - xi) * p * t)) ^ k
      have hfk_cont : ContinuousOn fk (Set.Icc (0 : ℝ) 1) := by
        refine ContinuousOn.pow ?_ k
        refine continuousOn_const.div
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun t ht ↦ ?_
        have h1mx : 0 ≤ 1 - xi := sub_nonneg.mpr hxi1
        have hnonneg : 0 ≤ (1 - xi) * p * t := mul_nonneg (mul_nonneg h1mx hp0) ht.1
        exact (by linarith : 0 < xi + (1 - xi) * p * t).ne'
      have hfk_meas : Measurable fk :=
        ((measurable_const.div
          (measurable_const.add (measurable_const.mul measurable_id))).pow_const k)
      exact h_weak fk hfk_cont hfk_meas
    have h2 : Tendsto (fun n : ℕ ↦ ∫ x, x ^ m ∂Fseq (n + 1)) atTop
        (𝓝 (metaMoment theta r alpha rho lam xi p Finf m)) := by
      simp_rw [h_step_mom, metaMoment_def]
      refine Continuous.tendsto Real.continuous_exp _ |>.comp ?_
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      exact tendsto_const_nhds.mul (h_ker_tend k)
    have hFinf_mom :
        ∫ x, x ^ m ∂step Finf = metaMoment theta r alpha rho lam xi p Finf m := by
      let Λx : Measure E2 := ENNReal.ofReal lam • (volume : Measure E2)
      have hM_inf := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (Λx.prod Finf)
      have hpow := integral_metaCondSuccessProb_pow_eq (rho := rho) hM_inf hlam htheta hr halpha
        hxi0 hxi1 hp0 hp1 hFinf_icc m
      rw [← hpow]
      dsimp only [step]
      rw [metaDistStep_def]
      simpa only [id_eq] using
        integral_map (measurable_metaCondSuccessProb theta r alpha rho p xi).aemeasurable
          (measurable_id.pow_const m).aestronglyMeasurable
    rw [hFinf_mom]
    exact tendsto_nhds_unique h1 h2
  have hstep_prob : IsProbabilityMeasure (step Finf) :=
    isProbabilityMeasure_metaDistStep theta r alpha rho lam xi p Finf
  have hstep_icc : ∀ᵐ t ∂step Finf, t ∈ Set.Icc (0 : ℝ) 1 :=
    ae_mem_Icc_metaDistStep htheta hr hrho Finf
  have hfix : Finf = step Finf := eq_of_moments_on_Icc hFinf_icc hstep_icc hmom_eq
  let Λx : Measure E2 := ENNReal.ofReal lam • (volume : Measure E2)
  let P : Measure (Measure (E2 × ℝ)) := (Λx.prod Finf).poissonLaw
  have hM : IsPoissonRandomMeasure P id (Λx.prod Finf) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (Λx.prod Finf)
  refine ⟨Measure (E2 × ℝ), inferInstance, P, id, Finf, hFinf_prob, hM, hFinf_icc, ?_⟩
  refine ⟨(measurable_metaCondSuccessProb theta r alpha rho p xi).aemeasurable, ?_⟩
  dsimp only [step] at hfix
  rw [metaDistStep_def] at hfix
  dsimp only at hfix
  simpa only [id_eq] using hfix.symm

end Papers.arxiv_2109_08825
