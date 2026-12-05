module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01412.BootstrapConsistency
public import Papers.arxiv_2105_01412.GaussianNoiseConvergence

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Consistency of the Conditional Gaussian Estimator and Prediction Sets (`t:main2`, `cor-predsets`)

Formalizes the conditional Slutsky lemma (`l:conditionalslutsky`), consistency in probability of
the conditional Gaussian estimator `Gauss` (`t:main2`) in both separable Hilbert space `H₂` and
`C(unitInterval, ℝ)`, and consistency of pointwise and uniform prediction bands (`example:pred`,
`cor-predsets`) from Hörmann, Kuenzer, and Rice (`arXiv:2105.01412v1`, Sections 2 and 6):

* `tendstoInMeasure_conditionalSlutsky_ae`, `tendstoInMeasure_conditionalSlutsky`
  (Lemma `l:conditionalslutsky`): conditional Slutsky weak-convergence transfer in probability on a
  Polish metric space.
* `tendstoInMeasure_hatPGaussHilbert`, `tendstoInMeasure_hatPGaussC` (Theorem `t:main2`):
  consistency in probability of `hatPGaussHilbert` and `hatPGaussC` to `condProb`.
* `pointPredSet`, `hatPointPredSet`, `unifPredSet`, `hatUnifPredSet` (Example `example:pred`)
  and `tendstoInMeasure_hatPB_pointPredSet`, `tendstoInMeasure_hatPB_unifPredSet`,
  `tendstoInMeasure_hatPGaussC_pointPredSet`, `tendstoInMeasure_hatPGaussC_unifPredSet`
  (Corollary `cor-predsets`).
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

public section

section ConditionalSlutsky

private noncomputable def condSlutskyProb
    {H₂ : Type*} [MeasurableSpace H₂]
    (g : H₂ × H₂ → H₂) (p : H₂ × ProbabilityMeasure H₂) : ProbabilityMeasure H₂ :=
  p.2.map (fun e ↦ g (e, p.1))

private lemma continuous_condSlutskyProb
    {H₂ : Type*} [MetricSpace H₂] [PolishSpace H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    {g : H₂ × H₂ → H₂} (hg : Continuous g) :
    Continuous (condSlutskyProb g) := by
  have hg' : Continuous (Function.uncurry (fun w e ↦ g (e, w))) := hg.comp continuous_swap
  exact ProbabilityMeasure.continuous_map_of_continuous_uncurry hg'

/-- **Lemma `l:conditionalslutsky` (a.e.-frontier form):** on a Polish Borel metric space `H₂`, if
random conditional noise measures `ν n` converge in `P`-probability in Lévy–Prokhorov distance to
`ν₀`, `fHat n (Xstar)` converges in `P`-probability to `f (Xstar)`, `g : H₂ × H₂ → H₂` is
continuous, and `((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))) (frontier A) = 0` for
`P`-a.e. `ω`, then `((ν n ω : Measure H₂).map (fun e ↦ g (e, fHat n ω (Xstar ω)))).real A`
converges in `P`-probability to `((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))).real A`. -/
theorem tendstoInMeasure_conditionalSlutsky_ae
    {H₁ H₂ Ω : Type*}
    [MetricSpace H₂] [PolishSpace H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → Ω → ProbabilityMeasure H₂} {ν₀ : ProbabilityMeasure H₂}
    (hν_meas : ∀ n, Measurable (ν n))
    (hν_tend : TendstoInMeasure P
      (fun n ω ↦ LevyProkhorov.ofMeasure (ν n ω)) atTop
      (fun _ ↦ LevyProkhorov.ofMeasure ν₀))
    {Xstar : Ω → H₁} (f : H₁ → H₂) (fHat : ℕ → Ω → H₁ → H₂)
    (hfHat_meas : ∀ n, Measurable (fun ω ↦ fHat n ω (Xstar ω)))
    (hf_tend : TendstoInMeasure P (fun n ω ↦ fHat n ω (Xstar ω)) atTop (fun ω ↦ f (Xstar ω)))
    {g : H₂ × H₂ → H₂} (hg : Continuous g)
    {A : Set H₂} (hA : MeasurableSet A)
    (hfront : ∀ᵐ ω ∂P,
      ((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))) (frontier A) = 0) :
    TendstoInMeasure P
      (fun n ω ↦ ((ν n ω : Measure H₂).map (fun e ↦ g (e, fHat n ω (Xstar ω)))).real A)
      atTop
      (fun ω ↦ ((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))).real A) := by
  let evalA : ProbabilityMeasure H₂ → ℝ := fun μ ↦ (μ : Measure H₂).real A
  have hevalA_meas : Measurable evalA :=
    ((Measure.measurable_coe hA).comp measurable_subtype_coe).ennreal_toReal
  have hΦ_cont : Continuous (condSlutskyProb g) := continuous_condSlutskyProb hg
  have hΦ_meas : Measurable (condSlutskyProb g) := hΦ_cont.measurable
  have heq_LHS (n : ℕ) (ω : Ω) :
      ((ν n ω : Measure H₂).map (fun e ↦ g (e, fHat n ω (Xstar ω)))).real A =
        evalA (condSlutskyProb g (fHat n ω (Xstar ω), ν n ω)) := by
    simp only [evalA, condSlutskyProb, ProbabilityMeasure.toMeasure_map]
  have h_aem (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ ((ν n ω : Measure H₂).map (fun e ↦ g (e, fHat n ω (Xstar ω)))).real A) P := by
    simp_rw [heq_LHS]
    exact (hevalA_meas.comp (hΦ_meas.comp ((hfHat_meas n).prodMk (hν_meas n)))).aestronglyMeasurable
  rw [exists_seq_tendstoInMeasure_atTop_iff h_aem]
  intro ns hns
  obtain ⟨ms, hms, hae_ν⟩ := (hν_tend.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hae_f⟩ :=
    ((hf_tend.comp hns.tendsto_atTop).comp hms.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, hms.comp hks, ?_⟩
  have hae_ν' : ∀ᵐ ω ∂P,
      Tendsto (fun i ↦ ν (ns (ms (ks i))) ω) atTop (𝓝 ν₀) := by
    filter_upwards [hae_ν] with ω hω
    exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp
      (hω.comp hks.tendsto_atTop)
  filter_upwards [hae_ν', hae_f, hfront] with ω hων hωf hωfront
  have hpair : Tendsto (fun i ↦ (fHat (ns (ms (ks i))) ω (Xstar ω), ν (ns (ms (ks i))) ω))
      atTop (𝓝 (f (Xstar ω), ν₀)) :=
    hωf.prodMk_nhds hων
  have hprob : Tendsto
      (fun i ↦ condSlutskyProb g (fHat (ns (ms (ks i))) ω (Xstar ω), ν (ns (ms (ks i))) ω))
      atTop (𝓝 (condSlutskyProb g (f (Xstar ω), ν₀))) :=
    (hΦ_cont.tendsto _).comp hpair
  have hnull : ((condSlutskyProb g (f (Xstar ω), ν₀) : ProbabilityMeasure H₂) : Measure H₂)
      (frontier A) = 0 := by
    simpa only [condSlutskyProb, ProbabilityMeasure.toMeasure_map] using hωfront
  have hmeas_tend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hprob hnull
  have hreal_tend := (ENNReal.tendsto_toReal
    (measure_ne_top ((condSlutskyProb g (f (Xstar ω), ν₀) : ProbabilityMeasure H₂) : Measure H₂)
      A)).comp hmeas_tend
  simpa only [Function.comp_def, condSlutskyProb, ProbabilityMeasure.toMeasure_map,
    Measure.real_def] using hreal_tend

/-- **Lemma `l:conditionalslutsky` (integrated-frontier form):** if
`∫ x, ((ν₀ : Measure H₂).map (fun e ↦ g (e, f x))).real (frontier A) ∂(P.map Xstar) = 0` for
measurable `Xstar : Ω → H₁` and `f : H₁ → H₂`, then the conditional pushforward probability
`((ν n ω : Measure H₂).map (fun e ↦ g (e, fHat n ω (Xstar ω)))).real A` converges in
`P`-probability to `((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))).real A`. -/
theorem tendstoInMeasure_conditionalSlutsky
    {H₁ H₂ Ω : Type*} [MeasurableSpace H₁]
    [MetricSpace H₂] [PolishSpace H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℕ → Ω → ProbabilityMeasure H₂} {ν₀ : ProbabilityMeasure H₂}
    (hν_meas : ∀ n, Measurable (ν n))
    (hν_tend : TendstoInMeasure P
      (fun n ω ↦ LevyProkhorov.ofMeasure (ν n ω)) atTop
      (fun _ ↦ LevyProkhorov.ofMeasure ν₀))
    {Xstar : Ω → H₁} (hX : Measurable Xstar)
    {f : H₁ → H₂} (hf : Measurable f) (fHat : ℕ → Ω → H₁ → H₂)
    (hfHat_meas : ∀ n, Measurable (fun ω ↦ fHat n ω (Xstar ω)))
    (hf_tend : TendstoInMeasure P (fun n ω ↦ fHat n ω (Xstar ω)) atTop (fun ω ↦ f (Xstar ω)))
    {g : H₂ × H₂ → H₂} (hg : Continuous g)
    {A : Set H₂} (hA : MeasurableSet A)
    (hfront : ∫ x, ((ν₀ : Measure H₂).map (fun e ↦ g (e, f x))).real (frontier A)
      ∂(P.map Xstar) = 0) :
    TendstoInMeasure P
      (fun n ω ↦ ((ν n ω : Measure H₂).map (fun e ↦ g (e, fHat n ω (Xstar ω)))).real A)
      atTop
      (fun ω ↦ ((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))).real A) := by
  let ψ : H₁ → ℝ := fun x ↦ ((ν₀ : Measure H₂).map (fun e ↦ g (e, f x))).real (frontier A)
  have hψ_meas : Measurable ψ := by
    have heval : Measurable (fun μ : ProbabilityMeasure H₂ ↦ (μ : Measure H₂).real (frontier A)) :=
      ((Measure.measurable_coe isClosed_frontier.measurableSet).comp
        measurable_subtype_coe).ennreal_toReal
    have hcomp : ψ = fun x ↦
        (condSlutskyProb g (f x, ν₀) : Measure H₂).real (frontier A) := by
      ext x
      simp only [ψ, condSlutskyProb, ProbabilityMeasure.toMeasure_map]
    rw [hcomp]
    exact heval.comp ((continuous_condSlutskyProb hg).measurable.comp (hf.prodMk measurable_const))
  have hψ_int : Integrable ψ (P.map Xstar) :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      have : IsProbabilityMeasure ((ν₀ : Measure H₂).map (fun e ↦ g (e, f x))) :=
        (Measure.isProbabilityMeasure_map_iff
          (hg.comp (continuous_id.prodMk continuous_const)).measurable.aemeasurable).mpr
          inferInstance
      exact measureReal_le_one)
  have hψ_ae : ψ =ᵐ[P.map Xstar] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg) hψ_int).mp hfront
  have hfront_ae : ∀ᵐ ω ∂P,
      ((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))) (frontier A) = 0 := by
    filter_upwards [ae_of_ae_map hX.aemeasurable hψ_ae] with ω hω
    have : IsProbabilityMeasure ((ν₀ : Measure H₂).map (fun e ↦ g (e, f (Xstar ω)))) :=
      (Measure.isProbabilityMeasure_map_iff
        (hg.comp (continuous_id.prodMk continuous_const)).measurable.aemeasurable).mpr
        inferInstance
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hω
  exact tendstoInMeasure_conditionalSlutsky_ae hν_meas hν_tend f fHat hfHat_meas hf_tend hg hA
    hfront_ae

end ConditionalSlutsky

section GaussianMainTheorem

private lemma ae_frontier_map_add_eq_zero
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    {A : Set H₂} (hfront : P {ω | M.Ystar ω ∈ frontier A} = 0) :
    ∀ᵐ ω ∂P,
      ((P.map M.εstar).map (fun e ↦ M.ρ (M.Xstar ω) + e)) (frontier A) = 0 := by
  let S : Set (H₁ × H₂) := (fun p : H₁ × H₂ ↦ M.ρ p.1 + p.2) ⁻¹' frontier A
  have hadd_meas : Measurable (fun p : H₁ × H₂ ↦ M.ρ p.1 + p.2) :=
    (M.measurable_ρ.comp measurable_fst).add measurable_snd
  have hS_meas : MeasurableSet S := hadd_meas isClosed_frontier.measurableSet
  have hprod_eq : P.map (fun ω ↦ (M.Xstar ω, M.εstar ω)) = (P.map M.Xstar).prod (P.map M.εstar) :=
    (indepFun_iff_map_prod_eq_prod_map_map M.measurable_Xstar.aemeasurable
      M.measurable_εstar.aemeasurable).mp M.indep_Xstar_εstar
  have hprod_null : ((P.map M.Xstar).prod (P.map M.εstar)) S = 0 := by
    rw [← hprod_eq, Measure.map_apply (M.measurable_Xstar.prodMk M.measurable_εstar) hS_meas]
    convert hfront using 2
    ext ω
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, RegressionModel.Ystar_apply]
  have hae_X : (fun x ↦ (P.map M.εstar) (Prod.mk x ⁻¹' S)) =ᵐ[P.map M.Xstar] 0 :=
    (Measure.measure_prod_null hS_meas).mp hprod_null
  filter_upwards [ae_of_ae_map M.measurable_Xstar.aemeasurable hae_X] with ω hω
  rw [Measure.map_apply (continuous_const_add (M.ρ (M.Xstar ω))).measurable
    isClosed_frontier.measurableSet]
  exact hω

/-- **Theorem `t:main2` (`Gauss`, separable Hilbert `H₂`):** under `OutOfSampleConsistent`,
`HilbertGaussConsistency`, centered Gaussian errors, and `P(Y* ∈ ∂A) = 0`,
the conditional Gaussian estimator `hatPGaussHilbert` converges in `P`-probability to `condProb`. -/
theorem tendstoInMeasure_hatPGaussHilbert
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {A : Set H₂} (hA : MeasurableSet A) (hfront : P {ω | M.Ystar ω ∈ frontier A} = 0) :
    TendstoInMeasure P (fun n ω ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω A (M.Xstar ω)) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) := by
  rw [outOfSampleConsistent_def] at hout
  have hslut := tendstoInMeasure_conditionalSlutsky_ae
    (measurable_gaussNoiseLawHilbert M E)
    (tendstoInMeasure_gaussNoiseLawHilbert M E hmean hcons)
    M.ρ E.ρHat E.measurable_ρHat_Xstar hout
    (g := fun p : H₂ × H₂ ↦ p.2 + p.1) (continuous_snd.add continuous_fst) hA
    (by simpa only [Measure.coe_toProbabilityMeasure] using ae_frontier_map_add_eq_zero M hfront)
  have hLHS (n : ℕ) (ω : Ω) :
      hatPGaussHilbert E.ρHat M.X M.Y n ω A (M.Xstar ω) =
        (((gaussNoiseLawHilbert E.ρHat M.X M.Y n ω).toProbabilityMeasure : Measure H₂).map
          (fun e ↦ E.ρHat n ω (M.Xstar ω) + e)).real A := by
    rw [hatPGaussHilbert_def, gaussPredLawHilbert_eq_map_add, Measure.coe_toProbabilityMeasure]
  have hRHS :
      (fun ω ↦ (((P.map M.εstar).toProbabilityMeasure : Measure H₂).map
          (fun e ↦ M.ρ (M.Xstar ω) + e)).real A) =ᵐ[P]
        fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω) := by
    filter_upwards [condProb_model_ae_eq M A] with ω hω
    rw [hω, trueCondProb_def, Measure.coe_toProbabilityMeasure]
  simp_rw [← hLHS] at hslut
  exact hslut.congr_right hRHS

/-- **Theorem `t:main2` (`Gauss`, `C[0, 1]`):** under `OutOfSampleConsistent`,
`ContinuousGaussConsistency`, centered Gaussian errors in `C(unitInterval, ℝ)`, and
`P(Y* ∈ ∂A) = 0`, `hatPGaussC` converges in `P`-probability to `condProb`. -/
theorem tendstoInMeasure_hatPGaussC
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {A : Set C(unitInterval, ℝ)} (hA : MeasurableSet A)
    (hfront : P {ω | M.Ystar ω ∈ frontier A} = 0) :
    TendstoInMeasure P (fun n ω ↦ hatPGaussC E.ρHat M.X M.Y n ω A (M.Xstar ω)) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) := by
  rw [outOfSampleConsistent_def] at hout
  have hslut := tendstoInMeasure_conditionalSlutsky_ae
    (measurable_gaussNoiseLawC M E)
    (tendstoInMeasure_gaussNoiseLawC M E hmean hcons)
    M.ρ E.ρHat E.measurable_ρHat_Xstar hout
    (g := fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦ p.2 + p.1)
    (continuous_snd.add continuous_fst) hA
    (by simpa only [Measure.coe_toProbabilityMeasure] using ae_frontier_map_add_eq_zero M hfront)
  have hLHS (n : ℕ) (ω : Ω) :
      hatPGaussC E.ρHat M.X M.Y n ω A (M.Xstar ω) =
        (((gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n).toProbabilityMeasure :
            Measure C(unitInterval, ℝ)).map
          (fun e ↦ E.ρHat n ω (M.Xstar ω) + e)).real A := by
    rw [hatPGaussC_def, gaussPredLawC_def, Measure.coe_toProbabilityMeasure]
  have hRHS :
      (fun ω ↦ (((P.map M.εstar).toProbabilityMeasure : Measure C(unitInterval, ℝ)).map
          (fun e ↦ M.ρ (M.Xstar ω) + e)).real A) =ᵐ[P]
        fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω) := by
    filter_upwards [condProb_model_ae_eq M A] with ω hω
    rw [hω, trueCondProb_def, Measure.coe_toProbabilityMeasure]
  simp_rw [← hLHS] at hslut
  exact hslut.congr_right hRHS

end GaussianMainTheorem

section PredictionSets

/-- **Example `example:pred` (Pointwise prediction set `A_{a,b}(s)`):**
`{y ∈ C[0, 1] | ρ(x)(s) - a(s) ≤ y(s) ≤ ρ(x)(s) + b(s)}`. -/
def pointPredSet {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (s : unitInterval) (x : H₁) : Set C(unitInterval, ℝ) :=
  {y | ρ x s - a s ≤ y s ∧ y s ≤ ρ x s + b s}

theorem pointPredSet_def {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (s : unitInterval) (x : H₁) :
    pointPredSet ρ a b s x = {y | ρ x s - a s ≤ y s ∧ y s ≤ ρ x s + b s} := by rfl

theorem mem_pointPredSet_iff {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (s : unitInterval) (x : H₁) (y : C(unitInterval, ℝ)) :
    y ∈ pointPredSet ρ a b s x ↔ ρ x s - a s ≤ y s ∧ y s ≤ ρ x s + b s :=
  Iff.rfl

theorem isClosed_pointPredSet {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (s : unitInterval) (x : H₁) :
    IsClosed (pointPredSet ρ a b s x) := by
  have heq : pointPredSet ρ a b s x =
      (fun y : C(unitInterval, ℝ) ↦ y s) ⁻¹' Set.Icc (ρ x s - a s) (ρ x s + b s) := by
    ext y; rfl
  rw [heq]
  exact isClosed_Icc.preimage (ContinuousMap.evalCLM ℝ s).continuous

theorem measurableSet_pointPredSet {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (s : unitInterval) (x : H₁) :
    MeasurableSet (pointPredSet ρ a b s x) :=
  (isClosed_pointPredSet ρ a b s x).measurableSet

/-- **Example `example:pred` (Estimated pointwise prediction set `Â_{a,b}^{(n)}(s)`):**
`{y ∈ C[0, 1] | ρ̂ₙ(x)(s) - a(s) ≤ y(s) ≤ ρ̂ₙ(x)(s) + b(s)}`. -/
def hatPointPredSet {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (s : unitInterval) (x : H₁) : Set C(unitInterval, ℝ) :=
  {y | ρHat n ω x s - a s ≤ y s ∧ y s ≤ ρHat n ω x s + b s}

theorem hatPointPredSet_def {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (s : unitInterval) (x : H₁) :
    hatPointPredSet ρHat n ω a b s x =
      {y | ρHat n ω x s - a s ≤ y s ∧ y s ≤ ρHat n ω x s + b s} := by rfl

theorem mem_hatPointPredSet_iff {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (s : unitInterval) (x : H₁) (y : C(unitInterval, ℝ)) :
    y ∈ hatPointPredSet ρHat n ω a b s x ↔
      ρHat n ω x s - a s ≤ y s ∧ y s ≤ ρHat n ω x s + b s :=
  Iff.rfl

/-- **Example `example:pred` (Uniform prediction set `U_{a,b}`):**
`{y ∈ C[0, 1] | λ(t : ρ(x)(t) - a(t) ≤ y(t) ≤ ρ(x)(t) + b(t)) = 1}`. -/
noncomputable def unifPredSet {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (x : H₁) : Set C(unitInterval, ℝ) :=
  {y | (volume : Measure unitInterval)
    {t : unitInterval | ρ x t - a t ≤ y t ∧ y t ≤ ρ x t + b t} = 1}

theorem unifPredSet_def {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ)) (x : H₁) :
    unifPredSet ρ a b x = {y | (volume : Measure unitInterval)
      {t : unitInterval | ρ x t - a t ≤ y t ∧ y t ≤ ρ x t + b t} = 1} := by rfl

theorem mem_unifPredSet_iff {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (x : H₁) (y : C(unitInterval, ℝ)) :
    y ∈ unifPredSet ρ a b x ↔
      (volume : Measure unitInterval)
        {t : unitInterval | ρ x t - a t ≤ y t ∧ y t ≤ ρ x t + b t} = 1 :=
  Iff.rfl

private lemma volume_pos_of_isOpen_nonempty_unitInterval
    {U : Set unitInterval} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure unitInterval) U := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  let a : unitInterval := ⟨max 0 ((t₀ : ℝ) - r / 2),
    le_max_left _ _, max_le zero_le_one (by linarith [t₀.2.2])⟩
  let b : unitInterval := ⟨min 1 ((t₀ : ℝ) + r / 2),
    le_min zero_le_one (by linarith [t₀.2.1]), min_le_left _ _⟩
  have hab : a < b := by
    change (a : ℝ) < (b : ℝ)
    rcases lt_or_eq_of_le t₀.2.2 with ht1 | ht1
    · have ha_le : (a : ℝ) ≤ (t₀ : ℝ) := max_le t₀.2.1 (by linarith)
      have htb : (t₀ : ℝ) < (b : ℝ) := lt_min ht1 (by linarith)
      exact ha_le.trans_lt htb
    · have ha_lt : (a : ℝ) < 1 := max_lt zero_lt_one (by linarith [ht1])
      have hb_eq : (b : ℝ) = 1 := min_eq_left (by linarith [ht1])
      rwa [hb_eq]
  have hsub : Set.Icc a b ⊆ U := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (t₀ : ℝ) - r / 2 ≤ t := le_trans (le_max_right _ _) ht.1
    have h2 : (t : ℝ) ≤ (t₀ : ℝ) + r / 2 := le_trans ht.2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hpos : 0 < (volume : Measure unitInterval) (Set.Icc a b) := by
    rw [unitInterval.volume_Icc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact hpos.trans_le (measure_mono hsub)

theorem mem_unifPredSet_iff_forall {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (x : H₁) (y : C(unitInterval, ℝ)) :
    y ∈ unifPredSet ρ a b x ↔ ∀ t : unitInterval, ρ x t - a t ≤ y t ∧ y t ≤ ρ x t + b t := by
  let S : Set unitInterval := {t | ρ x t - a t ≤ y t ∧ y t ≤ ρ x t + b t}
  have hS_closed : IsClosed S := by
    have heq : S = {t : unitInterval | 0 ≤ y t - (ρ x t - a t)} ∩
        {t : unitInterval | 0 ≤ (ρ x t + b t) - y t} := by
      ext t; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_nonneg]
    rw [heq]
    exact (isClosed_Ici.preimage (y.continuous.sub ((ρ x).continuous.sub a.continuous))).inter
      (isClosed_Ici.preimage (((ρ x).continuous.add b.continuous).sub y.continuous))
  constructor
  · intro hy t
    by_contra hnot
    have hne : Sᶜ.Nonempty := ⟨t, hnot⟩
    have hpos : 0 < (volume : Measure unitInterval) Sᶜ :=
      volume_pos_of_isOpen_nonempty_unitInterval hS_closed.isOpen_compl hne
    have hcompl : (volume : Measure unitInterval) Sᶜ =
        (volume : Measure unitInterval) Set.univ - (volume : Measure unitInterval) S :=
      measure_compl hS_closed.measurableSet (measure_ne_top _ _)
    rw [measure_univ, hy, tsub_self] at hcompl
    exact hpos.ne' hcompl
  · intro hall
    have hS_univ : S = Set.univ := Set.eq_univ_iff_forall.mpr hall
    change (volume : Measure unitInterval) S = 1
    rw [hS_univ, measure_univ]

theorem isClosed_unifPredSet {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ)) (x : H₁) :
    IsClosed (unifPredSet ρ a b x) := by
  have heq : unifPredSet ρ a b x = ⋂ t : unitInterval, pointPredSet ρ a b t x := by
    ext y
    simp only [Set.mem_iInter, mem_unifPredSet_iff_forall, mem_pointPredSet_iff]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_pointPredSet ρ a b t x

theorem measurableSet_unifPredSet {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ)) (x : H₁) :
    MeasurableSet (unifPredSet ρ a b x) :=
  (isClosed_unifPredSet ρ a b x).measurableSet

/-- **Example `example:pred` (Estimated uniform prediction set `Û_{a,b}^{(n)}`):**
`{y ∈ C[0, 1] | λ(t : ρ̂ₙ(x)(t) - a(t) ≤ y(t) ≤ ρ̂ₙ(x)(t) + b(t)) = 1}`. -/
noncomputable def hatUnifPredSet {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (x : H₁) : Set C(unitInterval, ℝ) :=
  {y | (volume : Measure unitInterval)
    {t : unitInterval | ρHat n ω x t - a t ≤ y t ∧ y t ≤ ρHat n ω x t + b t} = 1}

theorem hatUnifPredSet_def {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (x : H₁) :
    hatUnifPredSet ρHat n ω a b x = {y | (volume : Measure unitInterval)
      {t : unitInterval | ρHat n ω x t - a t ≤ y t ∧ y t ≤ ρHat n ω x t + b t} = 1} := by rfl

theorem mem_hatUnifPredSet_iff {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (x : H₁) (y : C(unitInterval, ℝ)) :
    y ∈ hatUnifPredSet ρHat n ω a b x ↔
      (volume : Measure unitInterval)
        {t : unitInterval | ρHat n ω x t - a t ≤ y t ∧ y t ≤ ρHat n ω x t + b t} = 1 :=
  Iff.rfl

private def errPointPredSet (a b : C(unitInterval, ℝ)) (s : unitInterval) :
    Set C(unitInterval, ℝ) :=
  pointPredSet (fun _ : Unit ↦ 0) a b s ()

private noncomputable def errUnifPredSet (a b : C(unitInterval, ℝ)) :
    Set C(unitInterval, ℝ) :=
  unifPredSet (fun _ : Unit ↦ 0) a b ()

private lemma pointPredSet_eq_preimage_subRight {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ))
    (s : unitInterval) (x : H₁) :
    pointPredSet ρ a b s x = (Homeomorph.subRight (ρ x)) ⁻¹' errPointPredSet a b s := by
  ext y
  simp only [mem_pointPredSet_iff, Set.mem_preimage, Homeomorph.coe_subRight, errPointPredSet,
    ContinuousMap.sub_apply, ContinuousMap.zero_apply, zero_sub]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma hatPointPredSet_eq_preimage_subRight {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (s : unitInterval) (x : H₁) :
    hatPointPredSet ρHat n ω a b s x =
      (Homeomorph.subRight (ρHat n ω x)) ⁻¹' errPointPredSet a b s :=
  pointPredSet_eq_preimage_subRight (ρHat n ω) a b s x

private lemma unifPredSet_eq_preimage_subRight {H₁ : Type*}
    (ρ : H₁ → C(unitInterval, ℝ)) (a b : C(unitInterval, ℝ)) (x : H₁) :
    unifPredSet ρ a b x = (Homeomorph.subRight (ρ x)) ⁻¹' errUnifPredSet a b := by
  ext y
  simp only [mem_unifPredSet_iff, Set.mem_preimage, Homeomorph.coe_subRight, errUnifPredSet]
  have hset : {t : unitInterval | ρ x t - a t ≤ y t ∧ y t ≤ ρ x t + b t} =
      {t : unitInterval | (0 : C(unitInterval, ℝ)) t - a t ≤ (y - ρ x) t ∧
        (y - ρ x) t ≤ (0 : C(unitInterval, ℝ)) t + b t} := by
    ext t
    simp only [Set.mem_ofPred_eq, ContinuousMap.sub_apply, ContinuousMap.zero_apply, zero_sub]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset]

private lemma hatUnifPredSet_eq_preimage_subRight {H₁ Ω : Type*}
    (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (n : ℕ) (ω : Ω)
    (a b : C(unitInterval, ℝ)) (x : H₁) :
    hatUnifPredSet ρHat n ω a b x =
      (Homeomorph.subRight (ρHat n ω x)) ⁻¹' errUnifPredSet a b :=
  unifPredSet_eq_preimage_subRight (ρHat n ω) a b x

private lemma condProb_shiftPredSet_ae_eq
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    {B : Set C(unitInterval, ℝ)} (hB : MeasurableSet B) :
    (fun ω ↦ condProb M.Ystar M.Xstar P
        ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B) (M.Xstar ω)) =ᵐ[P]
      fun _ ↦ (P.map M.εstar).real B := by
  have hae := ae_of_ae_map M.measurable_Xstar.aemeasurable
    (condDistrib_add_ae_eq M.measurable_ρ M.measurable_Xstar M.measurable_εstar
      M.indep_Xstar_εstar)
  have hYstar : M.Ystar = fun ω ↦ M.ρ (M.Xstar ω) + M.εstar ω := funext M.Ystar_apply
  filter_upwards [hae] with ω hω
  have hS_meas : MeasurableSet ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B) :=
    (continuous_id.sub continuous_const).measurable hB
  rw [condProb_def, hYstar, hω, Measure.real_def,
    Measure.map_apply (continuous_const_add (M.ρ (M.Xstar ω))).measurable hS_meas]
  have hpre2 : (fun e : C(unitInterval, ℝ) ↦ M.ρ (M.Xstar ω) + e) ⁻¹'
      ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B) = B := by
    ext e; simp [Homeomorph.coe_subRight]
  rw [hpre2, Measure.real_def]

private lemma frontier_shiftPredSet_null
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (B : Set C(unitInterval, ℝ))
    (hfront : P {ω | M.Ystar ω ∈ frontier ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B)} = 0) :
    P {ω | M.εstar ω ∈ frontier B} = 0 := by
  have heq : {ω | M.εstar ω ∈ frontier B} =
      {ω | M.Ystar ω ∈ frontier ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B)} := by
    ext ω
    change M.εstar ω ∈ frontier B ↔
      M.Ystar ω ∈ frontier ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B)
    rw [← Homeomorph.preimage_frontier, Set.mem_preimage, Homeomorph.coe_subRight,
      RegressionModel.Ystar_apply]
    dsimp only
    rw [add_sub_cancel_left]
  rwa [heq]

private lemma tendstoInMeasure_hatPB_shiftPredSet
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    (hcons : InSampleConsistent P M.ρ E.ρHat M.X)
    {B : Set C(unitInterval, ℝ)} (hB : MeasurableSet B)
    (hfront : P {ω | M.Ystar ω ∈ frontier ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B)} = 0) :
    TendstoInMeasure P
      (fun n ω ↦ hatPB E.ρHat M.X M.Y n ω
        ((Homeomorph.subRight (E.ρHat n ω (M.Xstar ω))) ⁻¹' B) (M.Xstar ω))
      atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P
        ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B) (M.Xstar ω)) := by
  have hfront_B : P {ω | M.εstar ω ∈ frontier B} = 0 := frontier_shiftPredSet_null M B hfront
  let M₀ : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)) :=
    { ρ := fun _ ↦ 0
      X := M.X
      ε := M.ε
      Xstar := M.Xstar
      εstar := M.εstar
      measurable_ρ := measurable_const
      measurable_X := M.measurable_X
      measurable_ε := M.measurable_ε
      measurable_Xstar := M.measurable_Xstar
      measurable_εstar := M.measurable_εstar
      stationary_X := M.stationary_X
      iid_ε := M.iid_ε
      identDistrib_ε := M.identDistrib_ε
      indep_Xstar_εstar := M.indep_Xstar_εstar
      indep_Xstar_ε := M.indep_Xstar_ε }
  let empOracle : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (M.ε (k : ℤ) ω)
  have hemp_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ empOracle n ω) atTop (𝓝 ((P.map M.εstar).real B)) := by
    have hae1 := tendsto_ae_empirical_condProb M₀ hB
    have hYstar0 : M₀.Ystar = M.εstar := by ext1 ω; simp [M₀, RegressionModel.Ystar_apply]
    have hae2 := condProb_model_ae_eq M₀ B
    filter_upwards [hae1, hae2] with ω h1 h2
    have htarget : condProb M₀.Ystar M₀.Xstar P B (M₀.Xstar ω) = (P.map M.εstar).real B := by
      rw [h2, trueCondProb_def]
      have hmap_id : (P.map M₀.εstar).map (fun e : C(unitInterval, ℝ) ↦ M₀.ρ (M₀.Xstar ω) + e) =
          P.map M.εstar := by
        simp [M₀]
      rw [hmap_id]
    rw [htarget] at h1
    simpa only [empOracle, M₀, zero_add] using h1
  have hemp_meas (n : ℕ) : Measurable (empOracle n) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator hB).comp (M.measurable_ε (k : ℤ)))
  have hemp_prob : TendstoInMeasure P empOracle atTop (fun _ ↦ (P.map M.εstar).real B) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hemp_meas n).aestronglyMeasurable) hemp_ae
  have hρHat_X (n k : ℕ) : Measurable (fun ω ↦ E.ρHat n ω (M.X (k : ℤ) ω)) :=
    ((E.measurable_ρHat_uncurry n).mono (MeasurableSpace.prod_mono (E.sampleSigma_le n) le_rfl)
      le_rfl).comp (measurable_id.prodMk (M.measurable_X (k : ℤ)))
  let Q : ℕ → Measure (Ω × ℕ) := fun n ↦ P.prod (uniformIndexMeasure n)
  let Xn : ∀ _n : ℕ, Ω × ℕ → C(unitInterval, ℝ) := fun n p ↦ hatEps E.ρHat M.X M.Y n p.2 p.1
  let Yn : Ω × ℕ → C(unitInterval, ℝ) := fun p ↦ M.ε (p.2 : ℤ) p.1
  have hXn_meas (n : ℕ) : Measurable (Xn n) :=
    measurable_from_prod_countable_left fun k ↦ by
      have heq : (fun ω ↦ Xn n (ω, k)) = fun ω ↦ M.Y (k : ℤ) ω - E.ρHat n ω (M.X (k : ℤ) ω) :=
        funext fun ω ↦ hatEps_apply E.ρHat M.X M.Y n k ω
      rw [heq]
      exact (M.measurable_Y (k : ℤ)).sub (hρHat_X n k)
  have hYn_meas : Measurable Yn :=
    measurable_from_prod_countable_left fun k ↦ M.measurable_ε (k : ℤ)
  have hid (n : ℕ) : IdentDistrib Yn M.εstar (Q n) P := by
    refine ⟨hYn_meas.aemeasurable, M.measurable_εstar.aemeasurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hYn_meas hs, Measure.map_apply M.measurable_εstar hs,
      Measure.prod_apply_symm (hYn_meas hs)]
    have hfib (k : ℕ) : P ((Prod.mk · k) ⁻¹' (Yn ⁻¹' s)) = P (M.εstar ⁻¹' s) := by
      rw [← Measure.map_apply M.measurable_εstar hs, ← (M.identDistrib_ε (k : ℤ)).map_eq,
        Measure.map_apply (M.measurable_ε (k : ℤ)) hs]
      rfl
    simp_rw [hfib, lintegral_const, measure_univ, mul_one]
  have hdiff : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ Q n {p | δ ≤ ‖Xn n p - Yn p‖}) atTop (𝓝 0) := by
    intro δ hδ
    have hin := (inSampleConsistent_iff P M.ρ E.ρHat M.X).mp hcons δ hδ
    simp_rw [Measure.real_def] at hin
    have henn := (ENNReal.tendsto_toReal_zero_iff
      (fun n ↦ measure_ne_top (Q n) _)).mp hin
    refine henn.congr fun n ↦ congrArg (Q n) ?_
    ext p
    have heq : Xn n p - Yn p = -(E.ρHat n p.1 (M.X (p.2 : ℤ) p.1) - M.ρ (M.X (p.2 : ℤ) p.1)) := by
      simp only [Xn, Yn, hatEps_apply, RegressionModel.Y_apply]; abel
    simp only [Set.mem_ofPred_eq, heq, norm_neg]
  let gB : C(unitInterval, ℝ) → ℝ := B.indicator (fun _ ↦ 1)
  have hcont_gB : P {ω | ¬ ContinuousAt gB (M.εstar ω)} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hfront_B
    by_contra hmem
    exact hω (continuousOn_const.continuousAt_indicator hmem)
  have hD_prob := tendsto_measure_comp_sub_of_identDistrib_norm (X_n := Xn) (Y_n := fun _ ↦ Yn)
    hid hdiff hcont_gB
  let D : ℕ → Ω × ℕ → ℝ := fun n p ↦ |gB (Xn n p) - gB (Yn p)|
  have hD_meas (n : ℕ) : Measurable (D n) :=
    continuous_abs.measurable.comp
      (((measurable_const.indicator hB).comp (hXn_meas n)).sub
        ((measurable_const.indicator hB).comp hYn_meas))
  have hD_bd (n : ℕ) (p : Ω × ℕ) : 0 ≤ D n p ∧ D n p ≤ 1 := by
    have hb (x : C(unitInterval, ℝ)) : 0 ≤ gB x ∧ gB x ≤ 1 := by
      by_cases hx : x ∈ B <;> simp [gB, hx]
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hb (Xn n p)).1, (hb (Yn p)).2],
      by linarith [(hb (Xn n p)).2, (hb (Yn p)).1]⟩⟩
  have hED_tend : Tendsto (fun n ↦ ∫ p, D n p ∂Q n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro τ hτ
    have hr := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (Q n) _)).mpr
      (hD_prob (τ / 2) (half_pos hτ))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr (τ / 2) (half_pos hτ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hD_int : Integrable (D n) (Q n) :=
      Integrable.of_bound (hD_meas n).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_bd n p).1]; exact (hD_bd n p).2)
    let E_set : Set (Ω × ℕ) := {p | τ / 2 ≤ D n p}
    have hE_meas : MeasurableSet E_set := (hD_meas n) measurableSet_Ici
    have hpt (p : Ω × ℕ) : D n p ≤ τ / 2 + E_set.indicator (fun _ ↦ (1 : ℝ)) p := by
      by_cases hp : p ∈ E_set
      · rw [Set.indicator_of_mem hp]; linarith [(hD_bd n p).2]
      · rw [Set.indicator_of_notMem hp, add_zero]; exact (not_le.mp hp).le
    have h_int_le : ∫ p, D n p ∂Q n ≤ τ / 2 + (Q n).real E_set := by
      calc ∫ p, D n p ∂Q n
          ≤ ∫ p, (τ / 2 + E_set.indicator (fun _ ↦ (1 : ℝ)) p) ∂Q n :=
            integral_mono hD_int
              ((integrable_const _).add ((integrable_const _).indicator hE_meas)) hpt
        _ = τ / 2 + (Q n).real E_set := by
            rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas),
              integral_const, probReal_univ, one_smul]
            congr 1
            exact integral_indicator_one hE_meas
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p ↦ (hD_bd n p).1)]
    have hreal : (Q n).real E_set < τ / 2 := by simpa only [Measure.real_def, E_set] using hNn
    linarith
  let hatBoot : ℕ → Ω → ℝ := fun n ω ↦
    hatPB E.ρHat M.X M.Y n ω ((Homeomorph.subRight (E.ρHat n ω (M.Xstar ω))) ⁻¹' B) (M.Xstar ω)
  have hhatBoot_eq (n : ℕ) (ω : Ω) :
      hatBoot n ω = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gB (Xn n (ω, k)) := by
    simp only [hatBoot, hatPB_def]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [gB, Xn]
    have hmem : E.ρHat n ω (M.Xstar ω) + hatEps E.ρHat M.X M.Y n k ω ∈
        (Homeomorph.subRight (E.ρHat n ω (M.Xstar ω))) ⁻¹' B ↔
        hatEps E.ρHat M.X M.Y n k ω ∈ B := by
      simp [Homeomorph.coe_subRight]
    by_cases hk : hatEps E.ρHat M.X M.Y n k ω ∈ B
    · rw [Set.indicator_of_mem (hmem.mpr hk), Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem (mt hmem.mp hk), Set.indicator_of_notMem hk]
  have hhatBoot_meas (n : ℕ) : Measurable (hatBoot n) := by
    rw [show hatBoot n = fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gB (Xn n (ω, k)) from
      funext (hhatBoot_eq n)]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator hB).comp ((hXn_meas n).comp measurable_prodMk_right))
  have h_sub_tend : TendstoInMeasure P (fun n ω ↦ hatBoot n ω - empOracle n ω) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hED_tend.const_mul ε⁻¹) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hdiff_int : Integrable (fun ω ↦ |hatBoot n ω - empOracle n ω|) P :=
      Integrable.of_bound ((continuous_abs.measurable.comp
        ((hhatBoot_meas n).sub (hemp_meas n))).aestronglyMeasurable) 2
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have h1 := hatPB_nonneg E.ρHat M.X M.Y n ω
            ((Homeomorph.subRight (E.ρHat n ω (M.Xstar ω))) ⁻¹' B) (M.Xstar ω)
          have h2 := hatPB_le_one E.ρHat M.X M.Y n ω
            ((Homeomorph.subRight (E.ρHat n ω (M.Xstar ω))) ⁻¹' B) (M.Xstar ω)
          have h3 : 0 ≤ empOracle n ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
            (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          have h4 : empOracle n ω ≤ 1 := by
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            calc empOracle n ω
                ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
                    Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
                    (inv_nonneg.mpr hn_pos.le)
              _ = 1 := by simp [inv_mul_cancel₀ hn_pos.ne']
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hD_int : Integrable (D n) (Q n) :=
      Integrable.of_bound (hD_meas n).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_bd n p).1]; exact (hD_bd n p).2)
    have hD_k_int (k : ℕ) : Integrable (fun ω ↦ D n (ω, k)) P :=
      Integrable.of_bound ((hD_meas n).comp measurable_prodMk_right).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hD_bd n (ω, k)).1]; exact (hD_bd n (ω, k)).2)
    have hunif_int : ∫ k, (∫ ω, D n (ω, k) ∂P) ∂uniformIndexMeasure n =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, D n (ω, k) ∂P := by
      have hdirac_sum : ∀ m : ℕ, Integrable (fun k ↦ ∫ ω, D n (ω, k) ∂P)
          (∑ k ∈ Finset.range m, Measure.dirac k) ∧
          ∫ k, (∫ ω, D n (ω, k) ∂P) ∂(∑ k ∈ Finset.range m, Measure.dirac k) =
            ∑ k ∈ Finset.range m, ∫ ω, D n (ω, k) ∂P := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hd : Integrable (fun k ↦ ∫ ω, D n (ω, k) ∂P) (Measure.dirac m) :=
            integrable_dirac (by simp : ‖∫ ω, D n (ω, m) ∂P‖ₑ < ∞)
          refine ⟨ih.1.add_measure hd, ?_⟩
          rw [integral_add_measure ih.1 hd, ih.2, integral_dirac]
      have hunif : uniformIndexMeasure n =
          (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac k := by
        simp [uniformIndexMeasure_def, hn]
      rw [hunif, integral_smul_measure, (hdirac_sum n).2, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_eq_mul]
    have hpt (ω : Ω) : |hatBoot n ω - empOracle n ω| ≤
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D n (ω, k) := by
      rw [hhatBoot_eq]
      have heq : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gB (Xn n (ω, k)) - empOracle n ω =
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (gB (Xn n (ω, k)) - gB (Yn (ω, k))) := by
        simp only [empOracle, gB, Yn, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hle_int : ∫ ω, |hatBoot n ω - empOracle n ω| ∂P ≤ ∫ p, D n p ∂Q n := by
      calc ∫ ω, |hatBoot n ω - empOracle n ω| ∂P
          ≤ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D n (ω, k)) ∂P :=
            integral_mono hdiff_int ((integrable_finsetSum _ fun k _ ↦ hD_k_int k).const_mul _) hpt
        _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, D n (ω, k) ∂P := by
            rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hD_k_int k]
        _ = ∫ p, D n p ∂Q n := by rw [integral_prod_symm _ hD_int, hunif_int]
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hdiff_int ε
    rw [← mul_le_mul_iff_right₀ hε]
    calc ε * P.real {ω | ε ≤ ‖hatBoot n ω - empOracle n ω - 0‖}
        = ε * P.real {ω | ε ≤ |hatBoot n ω - empOracle n ω|} := by
          simp only [sub_zero, Real.norm_eq_abs]
      _ ≤ ∫ ω, |hatBoot n ω - empOracle n ω| ∂P := hmk
      _ ≤ ∫ p, D n p ∂Q n := hle_int
      _ = ε * (ε⁻¹ * ∫ p, D n p ∂Q n) := by field_simp
  have h_const : TendstoInMeasure P hatBoot atTop (fun _ ↦ (P.map M.εstar).real B) := by
    rw [tendstoInMeasure_iff_norm] at h_sub_tend hemp_prob ⊢
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h_sub_tend
    simp only [Real.norm_eq_abs] at hemp_prob ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (h_sub_tend (ε / 2) (half_pos hε)).add (hemp_prob (ε / 2) (half_pos hε)))
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hsub : {ω | ε ≤ |hatBoot n ω - (P.map M.εstar).real B|} ⊆
        {ω | ε / 2 ≤ |hatBoot n ω - empOracle n ω|} ∪
          {ω | ε / 2 ≤ |empOracle n ω - (P.map M.εstar).real B|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      change ε ≤ |hatBoot n ω - (P.map M.εstar).real B| at hω
      have htri : |hatBoot n ω - (P.map M.εstar).real B| ≤
          |hatBoot n ω - empOracle n ω| + |empOracle n ω - (P.map M.εstar).real B| := by
        rw [show hatBoot n ω - (P.map M.εstar).real B =
            (hatBoot n ω - empOracle n ω) + (empOracle n ω - (P.map M.εstar).real B) by ring]
        exact abs_add_le _ _
      linarith
    exact (measure_mono hsub).trans (measure_union_le _ _)
  exact h_const.congr_right (condProb_shiftPredSet_ae_eq M hB).symm

private lemma tendstoInMeasure_hatPGaussC_shiftPredSet
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {B : Set C(unitInterval, ℝ)} (hB : MeasurableSet B)
    (hfront : P {ω | M.Ystar ω ∈ frontier ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B)} = 0) :
    TendstoInMeasure P
      (fun n ω ↦ hatPGaussC E.ρHat M.X M.Y n ω
        ((Homeomorph.subRight (E.ρHat n ω (M.Xstar ω))) ⁻¹' B) (M.Xstar ω))
      atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P
        ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B) (M.Xstar ω)) := by
  have hfront_B : P {ω | M.εstar ω ∈ frontier B} = 0 := frontier_shiftPredSet_null M B hfront
  have hconst_tend : TendstoInMeasure P (fun _ _ ↦ (0 : C(unitInterval, ℝ))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ measurable_const.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  have hslut := tendstoInMeasure_conditionalSlutsky_ae
    (measurable_gaussNoiseLawC M E)
    (tendstoInMeasure_gaussNoiseLawC M E hmean hcons)
    (Xstar := M.Xstar) (fun _ ↦ (0 : C(unitInterval, ℝ))) (fun _ _ _ ↦ 0)
    (fun _ ↦ measurable_const) hconst_tend
    (g := fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦ p.1) continuous_fst hB
    (ae_of_all _ fun _ ↦ by
      rw [Measure.coe_toProbabilityMeasure, Measure.map_id',
        Measure.map_apply M.measurable_εstar isClosed_frontier.measurableSet]
      exact hfront_B)
  have hLHS (n : ℕ) (ω : Ω) :
      hatPGaussC E.ρHat M.X M.Y n ω
          ((Homeomorph.subRight (E.ρHat n ω (M.Xstar ω))) ⁻¹' B) (M.Xstar ω) =
        (((gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n).toProbabilityMeasure :
            Measure C(unitInterval, ℝ)).map (fun e ↦ e)).real B := by
    rw [hatPGaussC_def, gaussPredLawC_def, Measure.coe_toProbabilityMeasure, Measure.map_id',
      Measure.real_def, Measure.real_def,
      Measure.map_apply (continuous_const_add (E.ρHat n ω (M.Xstar ω))).measurable
        ((Homeomorph.subRight _).continuous.measurable hB)]
    congr 2; ext e; simp [Homeomorph.coe_subRight]
  have hRHS :
      (fun _ : Ω ↦ (((P.map M.εstar).toProbabilityMeasure :
          Measure C(unitInterval, ℝ)).map (fun e ↦ e)).real B) =ᵐ[P]
        fun ω ↦ condProb M.Ystar M.Xstar P
          ((Homeomorph.subRight (M.ρ (M.Xstar ω))) ⁻¹' B) (M.Xstar ω) := by
    filter_upwards [condProb_shiftPredSet_ae_eq M hB] with ω hω
    simpa only [Measure.coe_toProbabilityMeasure, Measure.map_id'] using hω.symm
  simp_rw [← hLHS] at hslut
  exact hslut.congr_right hRHS

/-- **Corollary `cor-predsets` (`boot`, pointwise prediction sets):**
under `InSampleConsistent` and `P(Y* ∈ ∂(pointPredSet M.ρ a b s (M.Xstar))) = 0`,
`hatPB` on `hatPointPredSet` converges in probability to `condProb` on `pointPredSet`.
(Stronger than requiring full `PredictionConsistency`, since `ρ̂ₙ(X*)` cancels identically inside
`hatPointPredSet`.) -/
theorem tendstoInMeasure_hatPB_pointPredSet
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    (hcons : InSampleConsistent P M.ρ E.ρHat M.X)
    (a b : C(unitInterval, ℝ)) (s : unitInterval)
    (hfront : P {ω | M.Ystar ω ∈ frontier (pointPredSet M.ρ a b s (M.Xstar ω))} = 0) :
    TendstoInMeasure P
      (fun n ω ↦ hatPB E.ρHat M.X M.Y n ω
        (hatPointPredSet E.ρHat n ω a b s (M.Xstar ω)) (M.Xstar ω))
      atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (pointPredSet M.ρ a b s (M.Xstar ω)) (M.Xstar ω)) := by
  simp_rw [hatPointPredSet_eq_preimage_subRight, pointPredSet_eq_preimage_subRight] at hfront ⊢
  exact tendstoInMeasure_hatPB_shiftPredSet M E hcons
    (measurableSet_pointPredSet (fun _ : Unit ↦ 0) a b s ()) hfront

/-- **Corollary `cor-predsets` (`boot`, uniform prediction sets):**
under `InSampleConsistent` and `P(Y* ∈ ∂(unifPredSet M.ρ a b (M.Xstar))) = 0`,
`hatPB` on `hatUnifPredSet` converges in probability to `condProb` on `unifPredSet`. -/
theorem tendstoInMeasure_hatPB_unifPredSet
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    (hcons : InSampleConsistent P M.ρ E.ρHat M.X)
    (a b : C(unitInterval, ℝ))
    (hfront : P {ω | M.Ystar ω ∈ frontier (unifPredSet M.ρ a b (M.Xstar ω))} = 0) :
    TendstoInMeasure P
      (fun n ω ↦ hatPB E.ρHat M.X M.Y n ω
        (hatUnifPredSet E.ρHat n ω a b (M.Xstar ω)) (M.Xstar ω))
      atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (unifPredSet M.ρ a b (M.Xstar ω)) (M.Xstar ω)) := by
  simp_rw [hatUnifPredSet_eq_preimage_subRight, unifPredSet_eq_preimage_subRight] at hfront ⊢
  exact tendstoInMeasure_hatPB_shiftPredSet M E hcons
    (measurableSet_unifPredSet (fun _ : Unit ↦ 0) a b ()) hfront

/-- **Corollary `cor-predsets` (`Gauss`, pointwise prediction sets):**
under `ContinuousGaussConsistency`, centered Gaussian errors, and
`P(Y* ∈ ∂(pointPredSet M.ρ a b s (M.Xstar))) = 0`, `hatPGaussC` on `hatPointPredSet` converges
in probability to `condProb` on `pointPredSet`. (Stronger than requiring `OutOfSampleConsistent`,
since `ρ̂ₙ(X*)` cancels identically inside `hatPointPredSet`.) -/
theorem tendstoInMeasure_hatPGaussC_pointPredSet
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    (a b : C(unitInterval, ℝ)) (s : unitInterval)
    (hfront : P {ω | M.Ystar ω ∈ frontier (pointPredSet M.ρ a b s (M.Xstar ω))} = 0) :
    TendstoInMeasure P
      (fun n ω ↦ hatPGaussC E.ρHat M.X M.Y n ω
        (hatPointPredSet E.ρHat n ω a b s (M.Xstar ω)) (M.Xstar ω))
      atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (pointPredSet M.ρ a b s (M.Xstar ω)) (M.Xstar ω)) := by
  simp_rw [hatPointPredSet_eq_preimage_subRight, pointPredSet_eq_preimage_subRight] at hfront ⊢
  exact tendstoInMeasure_hatPGaussC_shiftPredSet M E hmean hcons
    (measurableSet_pointPredSet (fun _ : Unit ↦ 0) a b s ()) hfront

/-- **Corollary `cor-predsets` (`Gauss`, uniform prediction sets):**
under `ContinuousGaussConsistency`, centered Gaussian errors, and
`P(Y* ∈ ∂(unifPredSet M.ρ a b (M.Xstar))) = 0`, `hatPGaussC` on `hatUnifPredSet` converges
in probability to `condProb` on `unifPredSet`. -/
theorem tendstoInMeasure_hatPGaussC_unifPredSet
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    (a b : C(unitInterval, ℝ))
    (hfront : P {ω | M.Ystar ω ∈ frontier (unifPredSet M.ρ a b (M.Xstar ω))} = 0) :
    TendstoInMeasure P
      (fun n ω ↦ hatPGaussC E.ρHat M.X M.Y n ω
        (hatUnifPredSet E.ρHat n ω a b (M.Xstar ω)) (M.Xstar ω))
      atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (unifPredSet M.ρ a b (M.Xstar ω)) (M.Xstar ω)) := by
  simp_rw [hatUnifPredSet_eq_preimage_subRight, unifPredSet_eq_preimage_subRight] at hfront ⊢
  exact tendstoInMeasure_hatPGaussC_shiftPredSet M E hmean hcons
    (measurableSet_unifPredSet (fun _ : Unit ↦ 0) a b ()) hfront

end PredictionSets

end

end Papers.arxiv_2105_01412
