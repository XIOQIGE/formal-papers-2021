module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04992.FokkerPlanckUniqueness

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Martingale Problem Uniqueness

Formalization of the Ethier–Kurtz conditioning argument (Proposition 4.2) and
uniqueness of finite-dimensional distributions for any solution of the martingale
problem for $(L, \mathcal{D}(L), \mu_0)$ in Jasińska–Kozitsky (`arXiv:2112.04992v1`, Section 5.1,
lines 2049–2088) under standard Lean axioms:

- **One-dimensional marginals satisfy `(FPE)`**:
  `isFokkerPlanckSolution_map_of_isAgeStructuredMartingaleProblem`.
- **Conditioning identity**:
  `setIntegral_comp_add_eq_transitionKernel`.
- **Finite-dimensional marginal uniqueness**:
  `markovFinLaw_eq_of_isAgeStructuredMartingaleProblemInitial` and
  `markovFiniteDimLaw_eq_of_isAgeStructuredMartingaleProblemInitial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section MartingaleUniqueness

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- The one-dimensional marginals `t ↦ P.map (𝒳 t)` of any solution of the martingale problem
for `(L, 𝒟(L), μ₀)` satisfy the Fokker–Planck equation `(FPE)`. -/
theorem isFokkerPlanckSolution_map_of_isAgeStructuredMartingaleProblem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ₀ : Measure (MarkedConfig V σ)}
    {ℱ : Filtration ℝ≥0 mΩ} {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hprob : IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P) :
    IsFokkerPlanckSolution V σ hm χ μ₀ (fun t ↦ P.map (𝒳 t)) := by
  rw [isAgeStructuredMartingaleProblemInitial_def, isAgeStructuredMartingaleSolution_def] at hprob
  rcases hprob with ⟨⟨hP, hmeas, hadp, _, hmp⟩, hinit⟩
  have h𝒳_meas : ∀ t : ℝ≥0, Measurable (𝒳 t) := fun t ↦
    hmeas.comp (measurable_const.prodMk measurable_id)
  rw [isFokkerPlanckSolution_iff]
  refine ⟨fun t ↦ (Measure.isProbabilityMeasure_map_iff (h𝒳_meas t).aemeasurable).mpr hP, hinit,
    fun F ↦ ?_, fun F t ↦ ?_⟩
  · have hrew : (fun t : ℝ≥0 ↦ ∫ γ, F γ ∂(P.map (𝒳 t))) =
        fun t : ℝ≥0 ↦ ∫ ω, F (𝒳 t ω) ∂P := funext fun t ↦
      integral_map (h𝒳_meas t).aemeasurable F.continuous.measurable.aestronglyMeasurable
    rw [hrew]
    have hsm : StronglyMeasurable (Function.uncurry fun t ω ↦ F (𝒳 t ω)) :=
      (F.continuous.measurable.comp hmeas).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  · let Fb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
      (F : ↥(kolmogorovBanachSpace V σ hm χ))
    let LFb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
      (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
    have hcomp := hmp.integral_comp_sub_eq (coe_mem_kolmogorovDomainSet V σ hm χ F)
      (Integrable.of_bound (Fb.measurable.comp (h𝒳_meas t)).aestronglyMeasurable ‖Fb‖
        (Filter.Eventually.of_forall fun ω ↦ Fb.norm_coe_le_norm (𝒳 t ω)))
      (Integrable.of_bound (Fb.measurable.comp (h𝒳_meas 0)).aestronglyMeasurable ‖Fb‖
        (Filter.Eventually.of_forall fun ω ↦ Fb.norm_coe_le_norm (𝒳 0 ω)))
    rw [kolmogorovDomainOp_coe] at hcomp
    let μI : Measure ℝ := volume.restrict (Set.Ioc 0 (t : ℝ))
    have hfin_I : IsFiniteMeasure μI :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let Φ : Ω → ℝ → ℝ := fun ω u ↦ LFb (𝒳 (Real.toNNReal u) ω)
    have hΦ_meas : Measurable (Function.uncurry Φ) :=
      LFb.measurable.comp (hmeas.comp
        ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))
    have hΦ_int : Integrable (Function.uncurry Φ) (P.prod μI) :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable ‖LFb‖
        (Filter.Eventually.of_forall fun p ↦ LFb.norm_coe_le_norm _)
    have hswap := integral_integral_swap hΦ_int
    have hL_swap : (∫ ω, ∫ u, Φ ω u ∂μI ∂P) =
        ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒳 (Real.toNNReal u) ω)) ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      exact (intervalIntegral.integral_of_le t.coe_nonneg).symm
    have hR_swap : (∫ u, ∫ ω, Φ ω u ∂P ∂μI) =
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ γ, LFb γ ∂(P.map (𝒳 (Real.toNNReal u))) := by
      dsimp only [μI]
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      exact (integral_map (h𝒳_meas (Real.toNNReal u)).aemeasurable
        LFb.measurable.aestronglyMeasurable).symm
    have hmap_t : ∫ γ, Fb γ ∂(P.map (𝒳 t)) = ∫ ω, Fb (𝒳 t ω) ∂P :=
      integral_map (h𝒳_meas t).aemeasurable Fb.measurable.aestronglyMeasurable
    have hmap_0 : ∫ γ, Fb γ ∂μ₀ = ∫ ω, Fb (𝒳 0 ω) ∂P := by
      rw [← hinit]
      exact integral_map (h𝒳_meas 0).aemeasurable Fb.measurable.aestronglyMeasurable
    rw [hmap_t, hmap_0]
    have hdouble : (∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒳 (Real.toNNReal u) ω)) ∂P) =
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ γ, LFb γ ∂(P.map (𝒳 (Real.toNNReal u))) :=
      hL_swap.symm.trans (hswap.trans hR_swap)
    linarith

omit [MeasurableSpace X] [BorelSpace X] in
private lemma intervalIntegral_shift_eq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} (hmeas : Measurable (Function.uncurry 𝒳))
    (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (s t : ℝ≥0) (ω : Ω) :
    ∫ u in (0 : ℝ)..(t : ℝ), G (𝒳 (s + Real.toNNReal u) ω) =
      (∫ r in (0 : ℝ)..((s + t : ℝ≥0) : ℝ), G (𝒳 (Real.toNNReal r) ω)) -
        ∫ r in (0 : ℝ)..(s : ℝ), G (𝒳 (Real.toNNReal r) ω) := by
  let φ : ℝ → ℝ := fun r ↦ G (𝒳 (Real.toNNReal r) ω)
  have hφ_meas : Measurable φ :=
    G.measurable.comp (hmeas.comp (continuous_real_toNNReal.measurable.prodMk measurable_const))
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦
    (intervalIntegrable_const (c := ‖G‖)).mono_fun' hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ by
        simpa [Real.norm_eq_abs, φ] using G.norm_coe_le_norm (𝒳 (Real.toNNReal r) ω))
  have hcongr : ∫ u in (0 : ℝ)..(t : ℝ), G (𝒳 (s + Real.toNNReal u) ω) =
      ∫ u in (0 : ℝ)..(t : ℝ), φ ((s : ℝ) + u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hu
    have hnn : s + Real.toNNReal u = Real.toNNReal ((s : ℝ) + u) :=
      NNReal.eq (by simp [NNReal.coe_add, Real.coe_toNNReal u hu.1,
        add_nonneg s.coe_nonneg hu.1])
    dsimp only [φ]
    rw [hnn]
  rw [hcongr, intervalIntegral.integral_comp_add_left φ (s : ℝ), add_zero, ← NNReal.coe_add]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hφ_int 0 (s : ℝ)) (hφ_int (s : ℝ) ((s + t : ℝ≥0) : ℝ))
  linarith

private lemma isAgeStructuredMartingaleSolution_cond_shift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hsol : IsAgeStructuredMartingaleSolution V σ hm χ ℱ 𝒳 P)
    (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (hPA : P A ≠ 0) :
    let P_A : Measure Ω := (P A)⁻¹ • P.restrict A
    let 𝒢 : Filtration ℝ≥0 mΩ :=
      { seq := fun t ↦ ℱ (s + t)
        mono' := fun _ _ h ↦ ℱ.mono (add_le_add_right h s)
        le' := fun t ↦ ℱ.le (s + t) }
    let 𝒴 : ℝ≥0 → Ω → MarkedConfig V σ := fun t ω ↦ 𝒳 (s + t) ω
    IsAgeStructuredMartingaleSolution V σ hm χ 𝒢 𝒴 P_A := by
  intro P_A 𝒢 𝒴
  rw [isAgeStructuredMartingaleSolution_def] at hsol ⊢
  rcases hsol with ⟨hP, hmeas, hadp, hint, hmp⟩
  have hA_meas : MeasurableSet A := ℱ.le s A hA
  have hPA_lt : P A < ⊤ := measure_lt_top P A
  have hP_A : IsProbabilityMeasure P_A :=
    ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hPA hPA_lt.ne]⟩
  have h𝒴_meas : Measurable (Function.uncurry 𝒴) :=
    hmeas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have h𝒴_adp : Adapted 𝒢 𝒴 := fun t ↦ hadp (s + t)
  have h𝒴_int : ∀ (t : ℝ≥0) (G : BoundedBorelMap (MarkedConfig V σ) ℝ),
      Measurable[𝒢 t] (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G (𝒴 (Real.toNNReal u) ω)) := by
    intro t G
    have hrew : (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G (𝒴 (Real.toNNReal u) ω)) =
        fun ω ↦ (∫ r in (0 : ℝ)..((s + t : ℝ≥0) : ℝ), G (𝒳 (Real.toNNReal r) ω)) -
          ∫ r in (0 : ℝ)..(s : ℝ), G (𝒳 (Real.toNNReal r) ω) := funext fun ω ↦
      intervalIntegral_shift_eq_sub V σ hmeas G s t ω
    rw [hrew]
    exact (hint (s + t) G).sub ((hint s G).mono (ℱ.mono le_self_add) le_rfl)
  refine ⟨hP_A, h𝒴_meas, h𝒴_adp, h𝒴_int, fun f hf ↦ ?_⟩
  obtain ⟨F, rfl, _⟩ := exists_rep_kolmogorovDomainSet V σ hm χ hf
  let Fb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (F : ↥(kolmogorovBanachSpace V σ hm χ))
  let LFb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
  have hL_eq : kolmogorovDomainOp V σ hm χ ⇑Fb = ⇑LFb :=
    kolmogorovDomainOp_coe V σ hm χ F
  have hL_ii_y : ∀ (r : ℝ≥0) (ω : Ω),
      IntervalIntegrable (fun u : ℝ ↦ kolmogorovDomainOp V σ hm χ ⇑Fb (𝒴 (Real.toNNReal u) ω))
        volume 0 (r : ℝ) := fun r ω ↦ by
    rw [hL_eq]
    have hu_meas : Measurable fun u : ℝ ↦ LFb (𝒴 (Real.toNNReal u) ω) :=
      LFb.measurable.comp (h𝒴_meas.comp
        (continuous_real_toNNReal.measurable.prodMk measurable_const))
    exact (intervalIntegrable_const (c := ‖LFb‖)).mono_fun' hu_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ LFb.norm_coe_le_norm _)
  refine ⟨fun t ↦ Filter.Eventually.of_forall (hL_ii_y t), ?_⟩
  let M_𝒳 := dynkinProcess (kolmogorovDomainOp V σ hm χ) 𝒳 ⇑Fb
  let M_𝒴 := dynkinProcess (kolmogorovDomainOp V σ hm χ) 𝒴 ⇑Fb
  have hM_𝒴_adp : StronglyAdapted 𝒢 M_𝒴 := fun t ↦ by
    have h1 : StronglyMeasurable[𝒢 t] fun ω ↦ Fb (𝒴 t ω) :=
      (Fb.measurable.comp (h𝒴_adp t)).stronglyMeasurable
    have h2 : StronglyMeasurable[𝒢 t] fun ω ↦ Fb (𝒳 s ω) :=
      ((Fb.measurable.comp (hadp s)).stronglyMeasurable).mono (ℱ.mono le_self_add)
    have h3 : StronglyMeasurable[𝒢 t] fun ω ↦
        ∫ u in (0 : ℝ)..(t : ℝ), kolmogorovDomainOp V σ hm χ ⇑Fb (𝒴 (Real.toNNReal u) ω) := by
      rw [hL_eq]; exact (h𝒴_int t LFb).stronglyMeasurable
    have hM_eq : (fun ω ↦ Fb (𝒴 t ω) - Fb (𝒳 s ω) -
        ∫ u in (0 : ℝ)..(t : ℝ), kolmogorovDomainOp V σ hm χ ⇑Fb (𝒴 (Real.toNNReal u) ω)) =
        M_𝒴 t := by
      ext ω
      dsimp only [M_𝒴]
      rw [dynkinProcess_apply]
      dsimp only [𝒴]
      rw [add_zero]
    rw [← hM_eq]
    exact (h1.sub h2).sub h3
  have hM_𝒴_bd : ∀ (t : ℝ≥0) (ω : Ω), ‖M_𝒴 t ω‖ ≤ 2 * ‖Fb‖ + (t : ℝ) * ‖LFb‖ := fun t ω ↦ by
    dsimp only [M_𝒴]
    rw [Real.norm_eq_abs, dynkinProcess_apply, hL_eq]
    have h1 : |Fb (𝒴 t ω)| ≤ ‖Fb‖ := by
      simpa [Real.norm_eq_abs] using Fb.norm_coe_le_norm (𝒴 t ω)
    have h2 : |Fb (𝒴 0 ω)| ≤ ‖Fb‖ := by
      simpa [Real.norm_eq_abs] using Fb.norm_coe_le_norm (𝒴 0 ω)
    have h3 : |∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒴 (Real.toNNReal u) ω)| ≤ (t : ℝ) * ‖LFb‖ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
        (C := ‖LFb‖) fun u _ ↦ LFb.norm_coe_le_norm (𝒴 (Real.toNNReal u) ω)
      simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] using hle
    calc |Fb (𝒴 t ω) - Fb (𝒴 0 ω) - ∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒴 (Real.toNNReal u) ω)|
        ≤ |Fb (𝒴 t ω) - Fb (𝒴 0 ω)| +
            |∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒴 (Real.toNNReal u) ω)| := abs_sub _ _
      _ ≤ (|Fb (𝒴 t ω)| + |Fb (𝒴 0 ω)|) + (t : ℝ) * ‖LFb‖ := add_le_add (abs_sub _ _) h3
      _ ≤ 2 * ‖Fb‖ + (t : ℝ) * ‖LFb‖ := by linarith
  have hM_𝒴_int : ∀ t : ℝ≥0, Integrable (M_𝒴 t) P_A := fun t ↦
    Integrable.of_bound ((hM_𝒴_adp t).mono (𝒢.le t)).aestronglyMeasurable
      (2 * ‖Fb‖ + (t : ℝ) * ‖LFb‖) (Filter.Eventually.of_forall (hM_𝒴_bd t))
  have hM_𝒴_intP : ∀ t : ℝ≥0, Integrable (M_𝒴 t) P := fun t ↦
    Integrable.of_bound ((hM_𝒴_adp t).mono (𝒢.le t)).aestronglyMeasurable
      (2 * ‖Fb‖ + (t : ℝ) * ‖LFb‖) (Filter.Eventually.of_forall (hM_𝒴_bd t))
  refine ⟨hM_𝒴_adp, fun t₁ t₂ ht₁₂ ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le t₁) (hM_𝒴_int t₂)
    (fun B _ _ ↦ (hM_𝒴_int t₁).integrableOn) (fun B hB _ ↦ ?_)
    (hM_𝒴_adp t₁).aestronglyMeasurable).symm
  have hB_meas : MeasurableSet B := 𝒢.le t₁ B hB
  have hBA : MeasurableSet[ℱ (s + t₁)] (B ∩ A) :=
    hB.inter (ℱ.mono le_self_add A hA)
  have hdiff_eq : ∀ ω : Ω, M_𝒴 t₂ ω - M_𝒴 t₁ ω = M_𝒳 (s + t₂) ω - M_𝒳 (s + t₁) ω := fun ω ↦ by
    have hs1 := intervalIntegral_shift_eq_sub V σ hmeas LFb s t₁ ω
    have hs2 := intervalIntegral_shift_eq_sub V σ hmeas LFb s t₂ ω
    dsimp only [M_𝒴, M_𝒳]
    simp_rw [dynkinProcess_apply, hL_eq]
    dsimp only [𝒴]
    rw [hs1, hs2]
    ring
  have hmart_eq : ∫ ω in B ∩ A, M_𝒳 (s + t₁) ω ∂P = ∫ ω in B ∩ A, M_𝒳 (s + t₂) ω ∂P :=
    (hmp hf).2.setIntegral_eq (add_le_add_right ht₁₂ s) hBA
  have hsubP : ∫ ω in B ∩ A, M_𝒴 t₂ ω ∂P = ∫ ω in B ∩ A, M_𝒴 t₁ ω ∂P := by
    have hzero : ∫ ω in B ∩ A, (M_𝒴 t₂ ω - M_𝒴 t₁ ω) ∂P = 0 := by
      have hrew : (fun ω ↦ M_𝒴 t₂ ω - M_𝒴 t₁ ω) = fun ω ↦ M_𝒳 (s + t₂) ω - M_𝒳 (s + t₁) ω :=
        funext hdiff_eq
      rw [hrew, integral_sub ((hmp hf).2.integrable (s + t₂)).integrableOn
        ((hmp hf).2.integrable (s + t₁)).integrableOn,
        hmart_eq, sub_self]
    rw [integral_sub (hM_𝒴_intP t₂).integrableOn (hM_𝒴_intP t₁).integrableOn] at hzero
    linarith
  have hset_eq : ∀ r : ℝ≥0, ∫ ω in B, M_𝒴 r ω ∂P_A =
      ((P A)⁻¹).toReal * ∫ ω in B ∩ A, M_𝒴 r ω ∂P := fun r ↦ by
    dsimp only [P_A]
    rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict hB_meas, Set.inter_comm B A]
  rw [hset_eq t₁, hset_eq t₂, hsubP]

/-- Conditioning identity (Ethier–Kurtz Prop 4.2): for any solution of the
martingale problem and any $A \in \mathcal{F}_s$,
$\int_A f(\mathcal{X}(s + h))\, dP = \int_A (P_h f)(\mathcal{X}(s))\, dP$. -/
theorem setIntegral_comp_add_eq_transitionKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hsol : IsAgeStructuredMartingaleSolution V σ hm χ ℱ 𝒳 P)
    (s h : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (f : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    ∫ ω in A, f (𝒳 (s + h) ω) ∂P =
      ∫ ω in A, (∫ γ', f γ' ∂transitionKernel V σ hm χ (h, 𝒳 s ω)) ∂P := by
  by_cases hPA : P A = 0
  · have hr : P.restrict A = 0 := Measure.restrict_eq_zero.mpr hPA
    simp [hr]
  have hsol' := (isAgeStructuredMartingaleSolution_def V σ hm χ ℱ 𝒳 P).mp hsol
  have hP : IsProbabilityMeasure P := hsol'.1
  have hPA_lt : P A < ⊤ := measure_lt_top P A
  let P_A : Measure Ω := (P A)⁻¹ • P.restrict A
  let 𝒢 : Filtration ℝ≥0 mΩ :=
    { seq := fun t ↦ ℱ (s + t)
      mono' := fun _ _ hle ↦ ℱ.mono (add_le_add_right hle s)
      le' := fun t ↦ ℱ.le (s + t) }
  let 𝒴 : ℝ≥0 → Ω → MarkedConfig V σ := fun t ω ↦ 𝒳 (s + t) ω
  have hsol_A : IsAgeStructuredMartingaleSolution V σ hm χ 𝒢 𝒴 P_A :=
    isAgeStructuredMartingaleSolution_cond_shift V σ hm χ hsol s hA hPA
  have hP_A : IsProbabilityMeasure P_A :=
    ((isAgeStructuredMartingaleSolution_def _ _ _ _ _ _ _).mp hsol_A).1
  have h𝒳_meas : ∀ r : ℝ≥0, Measurable (𝒳 r) := fun r ↦
    hsol'.2.1.comp (measurable_const.prodMk measurable_id)
  have hprob_A : IsAgeStructuredMartingaleProblemInitial V σ hm χ (P_A.map (𝒳 s)) 𝒢 𝒴 P_A := by
    rw [isAgeStructuredMartingaleProblemInitial_def]
    exact ⟨hsol_A, by simp [𝒴]⟩
  have hfp_A := isFokkerPlanckSolution_map_of_isAgeStructuredMartingaleProblem V σ hm χ hprob_A
  have hmap_s_prob : IsProbabilityMeasure (P_A.map (𝒳 s)) :=
    (Measure.isProbabilityMeasure_map_iff (h𝒳_meas s).aemeasurable).mpr hP_A
  have hev := isFokkerPlanckSolution_eq_evolvedMeasure V σ hm χ hfp_A h
  change P_A.map (𝒳 (s + h)) = evolvedMeasure V σ hm χ h (P_A.map (𝒳 s)) at hev
  rw [evolvedMeasure_eq_bind_transitionKernel V σ hm χ h (P_A.map (𝒳 s))] at hev
  have hint_eq : ∫ γ, f γ ∂(P_A.map (𝒳 (s + h))) =
      ∫ γ, f γ ∂((P_A.map (𝒳 s)).bind fun γ ↦ transitionKernel V σ hm χ (h, γ)) := by
    rw [hev]
  have hk : Measurable fun γ ↦ transitionKernel V σ hm χ (h, γ) :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  have hbind_prob : IsProbabilityMeasure
      ((P_A.map (𝒳 s)).bind fun γ ↦ transitionKernel V σ hm χ (h, γ)) :=
    isProbabilityMeasure_bind hk.aemeasurable (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  have hL : ∫ γ, f γ ∂(P_A.map (𝒳 (s + h))) = ∫ ω, f (𝒳 (s + h) ω) ∂P_A :=
    integral_map (h𝒳_meas (s + h)).aemeasurable f.measurable.aestronglyMeasurable
  have hR : ∫ γ, f γ ∂((P_A.map (𝒳 s)).bind fun γ ↦ transitionKernel V σ hm χ (h, γ)) =
      ∫ ω, markovBorelOp V σ hm χ h f (𝒳 s ω) ∂P_A := by
    rw [Measure.integral_bind hk.aemeasurable (f.integrable _)]
    have hrew : (fun γ ↦ ∫ γ', f γ' ∂transitionKernel V σ hm χ (h, γ)) =
        fun γ ↦ markovBorelOp V σ hm χ h f γ := funext fun γ ↦ by
      rw [markovBorelOp_apply]
    rw [hrew, integral_map (h𝒳_meas s).aemeasurable
      (markovBorelOp V σ hm χ h f).measurable.aestronglyMeasurable]
  have hPA_eq : ∫ ω, f (𝒳 (s + h) ω) ∂P_A = ∫ ω, markovBorelOp V σ hm χ h f (𝒳 s ω) ∂P_A :=
    hL.symm.trans (hint_eq.trans hR)
  have hsmul : ∀ g : Ω → ℝ, ∫ ω, g ω ∂P_A = ((P A)⁻¹).toReal * ∫ ω in A, g ω ∂P := fun g ↦ by
    dsimp only [P_A]; rw [integral_smul_measure, smul_eq_mul]
  rw [hsmul, hsmul] at hPA_eq
  have hinv_pos : ((P A)⁻¹).toReal ≠ 0 :=
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hPA_lt.ne) (ENNReal.inv_ne_top.mpr hPA)).ne'
  have hfin := mul_left_cancel₀ hinv_pos hPA_eq
  simpa only [markovBorelOp_apply] using hfin

private lemma measurable_markovStepCylinder (n : ℕ) (t₀ : ℝ≥0) (t : Fin n → ℝ≥0)
    {B : Fin n → Set (MarkedConfig V σ)} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (markovStepCylinder V σ hm χ n t₀ t B) := by
  let S : Set (Fin n → MarkedConfig V σ) := {x | ∀ i, x i ∈ B i}
  have hS_meas : MeasurableSet S := by
    have heq : S = Set.univ.pi B := by ext x; simp [S]
    rw [heq]
    exact MeasurableSet.univ_pi hB
  have hrew : markovStepCylinder V σ hm χ n t₀ t B =
      fun γ₀ ↦ markovStepMeasure V σ hm χ n t₀ t γ₀ S := funext fun γ₀ ↦
    (markovStepMeasure_cylinder V σ hm χ n t₀ t hB γ₀).symm
  rw [hrew]
  exact (Measure.measurable_coe hS_meas).comp (measurable_markovStepMeasure V σ hm χ n t₀ t)

private lemma markovStepCylinder_le_one (n : ℕ) (t₀ : ℝ≥0) (t : Fin n → ℝ≥0)
    {B : Fin n → Set (MarkedConfig V σ)} (hB : ∀ i, MeasurableSet (B i))
    (γ₀ : MarkedConfig V σ) :
    markovStepCylinder V σ hm χ n t₀ t B γ₀ ≤ 1 := by
  rw [← markovStepMeasure_cylinder V σ hm χ n t₀ t hB γ₀]
  exact prob_le_one

private lemma measure_inter_cylinder_eq_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hsol : IsAgeStructuredMartingaleSolution V σ hm χ ℱ 𝒳 P) :
    ∀ (n : ℕ) (t₀ : ℝ≥0) (t : Fin n → ℝ≥0),
      (∀ i, t₀ ≤ t i) → Monotone t → ∀ {A : Set Ω}, MeasurableSet[ℱ t₀] A →
      ∀ {B : Fin n → Set (MarkedConfig V σ)}, (∀ i, MeasurableSet (B i)) →
        P (A ∩ {ω | ∀ i : Fin n, 𝒳 (t i) ω ∈ B i}) =
          ∫⁻ ω in A, markovStepCylinder V σ hm χ n t₀ t B (𝒳 t₀ ω) ∂P
  | 0, t₀, t, _, _, A, _, B, _ => by
    have huniv : ({ω : Ω | ∀ i : Fin 0, 𝒳 (t i) ω ∈ B i} : Set Ω) = Set.univ := by ext; simp
    rw [huniv, Set.inter_univ]
    simp only [markovStepCylinder_zero, setLIntegral_one]
  | n + 1, t₀, t, ht₀, ht, A, hA, B, hB => by
    have hsol' := (isAgeStructuredMartingaleSolution_def V σ hm χ ℱ 𝒳 P).mp hsol
    have hP : IsProbabilityMeasure P := hsol'.1
    have h𝒳_meas : ∀ r : ℝ≥0, Measurable (𝒳 r) := fun r ↦
      hsol'.2.1.comp (measurable_const.prodMk measurable_id)
    let A' : Set Ω := A ∩ (𝒳 (t 0) ⁻¹' B 0)
    have hA' : MeasurableSet[ℱ (t 0)] A' :=
      (ℱ.mono (ht₀ 0) A hA).inter ((hB 0).preimage (hsol'.2.2.1 (t 0)))
    have hinter : A ∩ {ω | ∀ i : Fin (n + 1), 𝒳 (t i) ω ∈ B i} =
        A' ∩ {ω | ∀ j : Fin n, 𝒳 (t j.succ) ω ∈ B j.succ} := by
      ext ω
      simp only [A', Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨hωA, hωB⟩
        exact ⟨⟨hωA, hωB 0⟩, fun j ↦ hωB j.succ⟩
      · rintro ⟨⟨hωA, hω0⟩, hωs⟩
        exact ⟨hωA, Fin.cases hω0 hωs⟩
    rw [hinter, measure_inter_cylinder_eq_lintegral hsol n (t 0) (fun j ↦ t j.succ)
      (fun j ↦ ht (Fin.zero_le j.succ)) (fun _ _ hij ↦ ht (Fin.succ_le_succ_iff.mpr hij))
      hA' (fun j ↦ hB j.succ)]
    let tailCyl : MarkedConfig V σ → ℝ≥0∞ :=
      markovStepCylinder V σ hm χ n (t 0) (fun j ↦ t j.succ) (fun j ↦ B j.succ)
    have htail_meas : Measurable tailCyl :=
      measurable_markovStepCylinder V σ hm χ n (t 0) (fun j ↦ t j.succ) fun j ↦ hB j.succ
    have htail_le : ∀ γ, tailCyl γ ≤ 1 := fun γ ↦
      markovStepCylinder_le_one V σ hm χ n (t 0) (fun j ↦ t j.succ) (fun j ↦ hB j.succ) γ
    have htail_ne_top : ∀ γ, tailCyl γ ≠ ⊤ := fun γ ↦
      ((htail_le γ).trans_lt ENNReal.one_lt_top).ne
    let gFun : MarkedConfig V σ → ℝ := fun γ ↦ (B 0).indicator (fun γ ↦ (tailCyl γ).toReal) γ
    have hg_meas : Measurable gFun :=
      (htail_meas.ennreal_toReal).indicator (hB 0)
    have hg_bd : ∀ γ, ‖gFun γ‖ ≤ 1 := fun γ ↦ by
      rw [Real.norm_eq_abs]
      by_cases hγ : γ ∈ B 0
      · simp only [gFun, Set.indicator_of_mem hγ, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using htail_le γ)
      · simp [gFun, hγ]
    let g : BoundedBorelMap (MarkedConfig V σ) ℝ :=
      BoundedBorelMap.ofFunction gFun hg_meas ⟨1, zero_le_one, hg_bd⟩
    have hg_nonneg : ∀ γ, 0 ≤ g γ := fun γ ↦ by
      rw [BoundedBorelMap.ofFunction_apply]
      by_cases hγ : γ ∈ B 0 <;> simp [gFun, hγ, ENNReal.toReal_nonneg]
    have hLHS_ofReal :
        (∫⁻ ω in A', tailCyl (𝒳 (t 0) ω) ∂P) = ENNReal.ofReal (∫ ω in A, g (𝒳 (t 0) ω) ∂P) := by
      have hA_m : MeasurableSet A := ℱ.le t₀ A hA
      have hpre_m : MeasurableSet (𝒳 (t 0) ⁻¹' B 0) := (hB 0).preimage (h𝒳_meas (t 0))
      have hL1 : (∫⁻ ω in A', tailCyl (𝒳 (t 0) ω) ∂P) =
          ∫⁻ ω in A, ENNReal.ofReal (g (𝒳 (t 0) ω)) ∂P := by
        dsimp only [A']
        rw [Set.inter_comm A _, ← Measure.restrict_restrict hpre_m, ← lintegral_indicator hpre_m]
        refine setLIntegral_congr_fun hA_m fun ω _ ↦ ?_
        rw [BoundedBorelMap.ofFunction_apply]
        by_cases hω : 𝒳 (t 0) ω ∈ B 0
        · simp [gFun, hω, ENNReal.ofReal_toReal (htail_ne_top _)]
        · simp [gFun, hω]
      have hg_int_A : IntegrableOn (fun ω ↦ g (𝒳 (t 0) ω)) A P :=
        (Integrable.of_bound (f := fun ω ↦ g (𝒳 (t 0) ω))
          (g.measurable.comp (h𝒳_meas (t 0))).aestronglyMeasurable ‖g‖
          (Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)).integrableOn
      rw [hL1, ← ofReal_integral_eq_lintegral_ofReal hg_int_A
        (Filter.Eventually.of_forall fun ω ↦ hg_nonneg (𝒳 (t 0) ω))]
    have hcond := setIntegral_comp_add_eq_transitionKernel V σ hm χ hsol t₀ (t 0 - t₀) hA g
    rw [add_tsub_cancel_of_le (ht₀ 0)] at hcond
    rw [hLHS_ofReal, hcond, ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun (ℱ.le t₀ A hA) fun ω _ ↦ ?_
      have hker_int : ∫ γ₁, g γ₁ ∂transitionKernel V σ hm χ (t 0 - t₀, 𝒳 t₀ ω) =
          (∫⁻ γ₁ in B 0, tailCyl γ₁ ∂transitionKernel V σ hm χ (t 0 - t₀, 𝒳 t₀ ω)).toReal := by
        rw [← lintegral_indicator (hB 0)]
        have hrew : (fun γ₁ ↦ ENNReal.ofReal (g γ₁)) = (B 0).indicator tailCyl :=
          funext fun γ₁ ↦ by
            rw [BoundedBorelMap.ofFunction_apply]
            by_cases hγ : γ₁ ∈ B 0
            · simp [gFun, hγ, ENNReal.ofReal_toReal (htail_ne_top _)]
            · simp [gFun, hγ]
        rw [← hrew, ← ofReal_integral_eq_lintegral_ofReal (g.integrable _)
          (Filter.Eventually.of_forall hg_nonneg), ENNReal.toReal_ofReal
          (integral_nonneg fun γ₁ ↦ hg_nonneg γ₁)]
      rw [hker_int, ENNReal.ofReal_toReal, markovStepCylinder_succ]
      have hne :
          (∫⁻ γ₁ in B 0, tailCyl γ₁ ∂transitionKernel V σ hm χ (t 0 - t₀, 𝒳 t₀ ω)) ≤ 1 := by
        calc ∫⁻ γ₁ in B 0, tailCyl γ₁ ∂transitionKernel V σ hm χ (t 0 - t₀, 𝒳 t₀ ω)
            ≤ ∫⁻ _ in B 0, (1 : ℝ≥0∞) ∂transitionKernel V σ hm χ (t 0 - t₀, 𝒳 t₀ ω) :=
              setLIntegral_mono' (hB 0) fun γ₁ _ ↦ htail_le γ₁
          _ = transitionKernel V σ hm χ (t 0 - t₀, 𝒳 t₀ ω) (B 0) := setLIntegral_one _
          _ ≤ 1 := prob_le_one
      exact (hne.trans_lt ENNReal.one_lt_top).ne
    · have hint_mb : Integrable (fun ω ↦ markovBorelOp V σ hm χ (t 0 - t₀) g (𝒳 t₀ ω))
          (P.restrict A) :=
        (Integrable.of_bound (f := fun ω ↦ markovBorelOp V σ hm χ (t 0 - t₀) g (𝒳 t₀ ω))
          ((markovBorelOp V σ hm χ (t 0 - t₀) g).measurable.comp
            (h𝒳_meas t₀)).aestronglyMeasurable ‖markovBorelOp V σ hm χ (t 0 - t₀) g‖
          (Filter.Eventually.of_forall fun ω ↦
            (markovBorelOp V σ hm χ (t 0 - t₀) g).norm_coe_le_norm _)).integrableOn
      exact hint_mb.congr (Filter.Eventually.of_forall fun ω ↦
        markovBorelOp_apply V σ hm χ (t 0 - t₀) g (𝒳 t₀ ω))
    · exact Filter.Eventually.of_forall fun ω ↦ integral_nonneg fun γ₁ ↦ hg_nonneg γ₁

/-- Uniqueness of ordered finite-dimensional marginals for any solution of the martingale problem
for `(L, 𝒟(L), μ₀)`. -/
theorem markovFinLaw_eq_of_isAgeStructuredMartingaleProblemInitial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ₀ : Measure (MarkedConfig V σ)}
    {ℱ : Filtration ℝ≥0 mΩ} {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hprob : IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P)
    {n : ℕ} {t : Fin n → ℝ≥0} (ht : Monotone t) :
    P.map (fun ω i ↦ 𝒳 (t i) ω) = markovFinLaw V σ hm χ t μ₀ := by
  rw [isAgeStructuredMartingaleProblemInitial_def] at hprob
  have hsol := (isAgeStructuredMartingaleSolution_def V σ hm χ ℱ 𝒳 P).mp hprob.1
  have hP : IsProbabilityMeasure P := hsol.1
  have h𝒳_meas : ∀ r : ℝ≥0, Measurable (𝒳 r) := fun r ↦
    hsol.2.1.comp (measurable_const.prodMk measurable_id)
  have hmap_meas : Measurable (fun ω (i : Fin n) ↦ 𝒳 (t i) ω) :=
    measurable_pi_iff.mpr fun i ↦ h𝒳_meas (t i)
  have hmap_prob : IsProbabilityMeasure (P.map (fun ω i ↦ 𝒳 (t i) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmap_meas.aemeasurable).mpr hP
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    rw [← hprob.2]; exact (Measure.isProbabilityMeasure_map_iff (h𝒳_meas 0).aemeasurable).mpr hP
  refine ext_of_generate_finite
    (Set.pi Set.univ '' Set.pi Set.univ fun _ ↦ {s : Set (MarkedConfig V σ) | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi (fun S hS ↦ ?_) (by simp)
  rcases hS with ⟨B, hB, rfl⟩
  have hB' : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
  have hpi_meas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB'
  have hpi_set : Set.univ.pi B = {x | ∀ i, x i ∈ B i} := by ext x; simp
  rw [Measure.map_apply hmap_meas hpi_meas, hpi_set,
    markovFinLaw_cylinder V σ hm χ t μ₀ hB']
  have hpre : (fun ω (i : Fin n) ↦ 𝒳 (t i) ω) ⁻¹' {x | ∀ i, x i ∈ B i} =
      Set.univ ∩ {ω | ∀ i, 𝒳 (t i) ω ∈ B i} := by ext ω; simp
  rw [hpre, measure_inter_cylinder_eq_lintegral V σ hm χ hprob.1 n 0 t (fun _ ↦ bot_le) ht
    MeasurableSet.univ hB', Measure.restrict_univ, ← hprob.2]
  exact (lintegral_map (measurable_markovStepCylinder V σ hm χ n 0 t hB') (h𝒳_meas 0)).symm

/-- Well-posedness / uniqueness of all finite-dimensional marginals for any
solution of the martingale problem for `(L, 𝒟(L), μ₀)`. -/
theorem markovFiniteDimLaw_eq_of_isAgeStructuredMartingaleProblemInitial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ₀ : Measure (MarkedConfig V σ)}
    {ℱ : Filtration ℝ≥0 mΩ} {𝒳 : ℝ≥0 → Ω → MarkedConfig V σ} {P : Measure Ω}
    (hprob : IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P)
    (J : Finset ℝ≥0) :
    P.map (fun ω (j : J) ↦ 𝒳 j.1 ω) = markovFiniteDimLaw V σ hm χ μ₀ J := by
  have hprob' := (isAgeStructuredMartingaleProblemInitial_def V σ hm χ μ₀ ℱ 𝒳 P).mp hprob
  have hsol := (isAgeStructuredMartingaleSolution_def V σ hm χ ℱ 𝒳 P).mp hprob'.1
  let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let t : Fin J.card → ℝ≥0 := fun i ↦ (eJ i : ℝ≥0)
  have ht : Monotone t := fun _ _ hij ↦ Subtype.coe_le_coe.mpr (eJ.monotone hij)
  have h𝒳_meas : ∀ r : ℝ≥0, Measurable (𝒳 r) := fun r ↦
    hsol.2.1.comp (measurable_const.prodMk measurable_id)
  have hmap_t : Measurable (fun ω (i : Fin J.card) ↦ 𝒳 (t i) ω) :=
    measurable_pi_iff.mpr fun i ↦ h𝒳_meas (t i)
  have hproj : Measurable (fun (x : Fin J.card → MarkedConfig V σ) (j : J) ↦ x (eJ.symm j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (eJ.symm j)
  have hcomp : (fun ω (j : J) ↦ 𝒳 j.1 ω) =
      (fun (x : Fin J.card → MarkedConfig V σ) (j : J) ↦ x (eJ.symm j)) ∘
        (fun ω i ↦ 𝒳 (t i) ω) := by
    ext ω j
    simp only [Function.comp_apply, t]
    rw [eJ.apply_symm_apply j]
  rw [markovFiniteDimLaw_def,
    ← markovFinLaw_eq_of_isAgeStructuredMartingaleProblemInitial V σ hm χ hprob ht,
    Measure.map_map hproj hmap_t, hcomp]

end MartingaleUniqueness

end

end Papers.arxiv_2112_04992
