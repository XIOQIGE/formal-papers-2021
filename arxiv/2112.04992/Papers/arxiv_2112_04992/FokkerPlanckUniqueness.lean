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

public import Papers.arxiv_2112_04992.FokkerPlanck

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Uniqueness for the Fokker–Planck Equation

Formalization of the uniqueness half of Lemma 5.2 in
Jasińska–Kozitsky (`arXiv:2112.04992v1`, Section 5.1, lines 2006–2046) under standard Lean
axioms:

- **Laplace-transform identity**:
  `laplace_integral_configObs_of_isFokkerPlanckSolution`.
- **Uniqueness for `(FPE)` (Lemma 5.2 `\label{Q3lm}`)**:
  `isFokkerPlanckSolution_eq_evolvedMeasure` via Lerch's Laplace uniqueness theorem
  (`eq_of_laplace_eq_of_continuousOn`) and the separating family `isSeparating_configObsFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section FokkerPlanckUniqueness

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

private lemma ibp_exp_intervalIntegral {lam T : ℝ} (hT : 0 ≤ T) {g h : ℝ → ℝ}
    (hh_meas : Measurable h) {C : ℝ} (hh_bd : ∀ u, |h u| ≤ C)
    (hrel : ∀ s ∈ Set.Icc (0 : ℝ) T, g s = g 0 + ∫ u in (0 : ℝ)..s, h u) :
    ∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) * (lam * g s - h s) =
      g 0 - Real.exp (-(lam * T)) * g T := by
  have hh_int : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦
    (intervalIntegrable_const (c := C)).mono_fun' hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hh_bd u)
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hfin_T : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let Φ : ℝ → ℝ → ℝ := fun u s ↦
    if u ≤ s then lam * Real.exp (-(lam * s)) * h u else 0
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_zero
    exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_snd).neg)).mul (hh_meas.comp measurable_fst))
  have hΦ_int : Integrable (Function.uncurry Φ) (μT.prod μT) := by
    let B : ℝ := |lam| * Real.exp (|lam| * T) * C
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable B ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μT.prod μT), p ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with ⟨u, s⟩ ⟨_, hs⟩
    rw [Real.norm_eq_abs]
    dsimp only [Function.uncurry, Φ]
    split_ifs with hus
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(lam * s)) ≤ Real.exp (|lam| * T) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -(lam * s) ≤ |lam * s| := neg_le_abs _
        have h2 : |lam * s| = |lam| * s := by rw [abs_mul, abs_of_pos hs.1]
        have h3 : |lam| * s ≤ |lam| * T := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)) (hh_bd u)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    · rw [abs_zero]
      have hC_nn : 0 ≤ C := (abs_nonneg (h 0)).trans (hh_bd 0)
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hC_nn
  have hswap := integral_integral_swap hΦ_int
  have hL : (∫ s, ∫ u, Φ u s ∂μT ∂μT) =
      ∫ s in (0 : ℝ)..T, lam * Real.exp (-(lam * s)) * (g s - g 0) := by
    dsimp only [μT]
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsub : ∫ u, Φ u s ∂(volume.restrict (Set.Ioc 0 T)) =
        ∫ u in Set.Ioc (0 : ℝ) s, lam * Real.exp (-(lam * s)) * h u := by
      have hind : ∀ u ∈ Set.Ioc (0 : ℝ) T,
          Φ u s = (Set.Ioc (0 : ℝ) s).indicator
            (fun r ↦ lam * Real.exp (-(lam * s)) * h r) u :=
        fun u hu ↦ by
          dsimp only [Φ]
          by_cases hus : u ≤ s
          · simp [hus, Set.mem_Ioc, hu.1]
          · simp [hus, Set.mem_Ioc]
      rw [setIntegral_congr_fun measurableSet_Ioc hind,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hs.2)]
    rw [hsub, integral_const_mul, ← intervalIntegral.integral_of_le hs.1.le,
      hrel s ⟨hs.1.le, hs.2⟩]
    ring
  have hR : (∫ u, ∫ s, Φ u s ∂μT ∂μT) =
      (∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * h u) -
        Real.exp (-(lam * T)) * (g T - g 0) := by
    have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) T,
        (∫ s, Φ u s ∂μT) = (Real.exp (-(lam * u)) - Real.exp (-(lam * T))) * h u := by
      intro u hu
      have hind : ∀ s ∈ Set.Ioc (0 : ℝ) T,
          Φ u s = (Set.Icc u T).indicator (fun r ↦ lam * Real.exp (-(lam * r)) * h u) s :=
        fun s hs ↦ by
          dsimp only [Φ]
          by_cases hus : u ≤ s
          · simp [hus, Set.mem_Icc, hs.2]
          · simp [hus, Set.mem_Icc]
      dsimp only [μT]
      rw [setIntegral_congr_fun measurableSet_Ioc hind,
        setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr ((Set.Icc_subset_Ioc_iff hu.2).mpr ⟨hu.1, le_rfl⟩),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2,
        intervalIntegral.integral_mul_const]
      have hftc : ∫ r in u..T, lam * Real.exp (-(lam * r)) =
          (-Real.exp (-(lam * T))) - (-Real.exp (-(lam * u))) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ -Real.exp (-(lam * x))) (f' := fun r ↦ lam * Real.exp (-(lam * r)))
          (fun r _ ↦ ?_) ?_
        · exact (((hasDerivAt_id r).const_mul lam).neg.exp).neg.congr_deriv
            (by simp only [Pi.neg_apply, id_eq]; ring)
        · exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg)).intervalIntegrable u T
      rw [hftc]; ring
    dsimp only [μT]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hT]
    have hsub_fn : (fun u ↦ (Real.exp (-(lam * u)) - Real.exp (-(lam * T))) * h u) =
        fun u ↦ Real.exp (-(lam * u)) * h u - Real.exp (-(lam * T)) * h u := by
      ext u; ring
    have he1 : IntervalIntegrable (fun u ↦ Real.exp (-(lam * u)) * h u) volume 0 T :=
      (hh_int 0 T).continuousOn_mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    have he2 : IntervalIntegrable (fun u ↦ Real.exp (-(lam * T)) * h u) volume 0 T :=
      (hh_int 0 T).const_mul _
    rw [hsub_fn, intervalIntegral.integral_sub he1 he2, intervalIntegral.integral_const_mul,
      hrel T ⟨hT, le_rfl⟩]
    ring
  have heq : (∫ s in (0 : ℝ)..T, lam * Real.exp (-(lam * s)) * (g s - g 0)) =
      (∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * h u) -
        Real.exp (-(lam * T)) * (g T - g 0) := hL.symm.trans (hswap.symm.trans hR)
  have hg_int : IntervalIntegrable (fun s ↦ Real.exp (-(lam * s)) * g s) volume 0 T := by
    have hg_cont : ContinuousOn g (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      intro s hs
      have hm_at : ContinuousAt (fun r ↦ g 0 + ∫ u in (0 : ℝ)..r, h u) s :=
        continuousAt_const.add (intervalIntegral.continuous_primitive hh_int 0).continuousAt
      exact hm_at.continuousWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun r hr ↦ hrel r hr) (hrel s hs)
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).continuousOn.mul hg_cont).intervalIntegrable
  have he_int : IntervalIntegrable (fun s ↦ Real.exp (-(lam * s))) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 T
  have heh_int : IntervalIntegrable (fun s ↦ Real.exp (-(lam * s)) * h s) volume 0 T :=
    (hh_int 0 T).continuousOn_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hlhs_split :
      (∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) * (lam * g s - h s)) =
        lam * (∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) * g s) -
          ∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) * h s := by
    have hr : (fun s ↦ Real.exp (-(lam * s)) * (lam * g s - h s)) =
        fun s ↦ lam * (Real.exp (-(lam * s)) * g s) - Real.exp (-(lam * s)) * h s := by
      ext s; ring
    rw [hr, intervalIntegral.integral_sub (hg_int.const_mul lam) heh_int,
      intervalIntegral.integral_const_mul]
  have heq_split :
      (∫ s in (0 : ℝ)..T, lam * Real.exp (-(lam * s)) * (g s - g 0)) =
        lam * (∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) * g s) -
          lam * g 0 * ∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) := by
    have hr : (fun s ↦ lam * Real.exp (-(lam * s)) * (g s - g 0)) =
        fun s ↦ lam * (Real.exp (-(lam * s)) * g s) - (lam * g 0) * Real.exp (-(lam * s)) := by
      ext s; ring
    rw [hr, intervalIntegral.integral_sub (hg_int.const_mul lam) (he_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hlam0 : lam = 0
  · subst hlam0
    rw [hrel T ⟨hT, le_rfl⟩]
    simp [Real.exp_zero]
  · have hExp_int : ∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) =
        (1 - Real.exp (-(lam * T))) / lam := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
        (f := fun s ↦ -Real.exp (-(lam * s)) / lam) (f' := fun s ↦ Real.exp (-(lam * s)))
        (fun s _ ↦ ((((hasDerivAt_id s).const_mul lam).neg.exp).neg.div_const lam).congr_deriv
          (by simp only [Pi.neg_apply, id_eq]; field_simp [hlam0]))
        he_int
      rw [hftc, mul_zero, neg_zero, Real.exp_zero]; ring
    rw [hlhs_split]
    rw [heq_split, hExp_int] at heq
    have hcancel : lam * g 0 * ((1 - Real.exp (-(lam * T))) / lam) =
        g 0 * (1 - Real.exp (-(lam * T))) := by
      field_simp [hlam0]
    rw [hcancel] at heq
    linarith

private lemma kolmogorovOpPMap_resolventEvolvedObsC (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ hmem : resolventEvolvedObsC V σ hm χ θ s hlam ∈ (kolmogorovOpPMap V σ hm χ).domain,
      ((kolmogorovOpPMap V σ hm χ ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hmem⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) =
        lam • resolventEvolvedObs V σ hm χ θ s hlam - shiftedEvolvedObs V σ hm χ θ s 0 := by
  have hpre : resolventEvolvedObsC V σ hm χ θ s hlam ∈ (kolmogorovPreOp V σ hm χ).domain := by
    rw [kolmogorovPreOp_domain, kolmogorovPreDomain₀_def, kolmogorovPreDomainGen_def]
    exact Submodule.subset_span ⟨θ, s, lam, hlam, rfl⟩
  have hmem : resolventEvolvedObsC V σ hm χ θ s hlam ∈ (kolmogorovOpPMap V σ hm χ).domain := by
    rw [← kolmogorovDomain_def]
    exact kolmogorovPreDomain₀_le_kolmogorovDomain V σ hm χ
      (by rwa [← kolmogorovPreOp_domain V σ hm χ])
  refine ⟨hmem, ?_⟩
  have hle : kolmogorovPreOp V σ hm χ ≤ kolmogorovOpPMap V σ hm χ := by
    rw [kolmogorovOpPMap_def]; exact LinearPMap.le_closure _
  obtain ⟨y, hy1, hy2⟩ := LinearPMap.exists_of_le hle
    ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hpre⟩
  have hy_sub : y = ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hmem⟩ := Subtype.ext hy1.symm
  rw [hy_sub] at hy2
  have hpre_eq := kolmogorovPreOp_resolventEvolvedObsC V σ hm χ θ s hlam
  have hdom_eq : (⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
      rw [kolmogorovPreOp_domain, kolmogorovPreDomain₀_def, kolmogorovPreDomainGen_def]
      exact Submodule.subset_span ⟨θ, s, lam, hlam, rfl⟩⟩ :
      (kolmogorovPreOp V σ hm χ).domain) =
      ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hpre⟩ := rfl
  have hval : (kolmogorovOpPMap V σ hm χ
      ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hmem⟩ :
      ↥(kolmogorovBanachSpace V σ hm χ)) =
      ⟨kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam,
        kolmogorovOpResolventEvolvedObsBorel_mem_kolmogorovBanachSpace V σ hm χ θ s hlam⟩ := by
    calc kolmogorovOpPMap V σ hm χ ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hmem⟩
        = kolmogorovPreOp V σ hm χ ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hpre⟩ := hy2.symm
      _ = _ := by rw [← hdom_eq]; exact hpre_eq
  rw [hval]
  ext γ
  simp [kolmogorovOpResolventEvolvedObsBorel_def, resolventEvolvedObs_def]

/-- Laplace-transform identity `\label{Di28}` for any solution $\nu$ of `(FPE)`:
$\mu_0(F_{\lambda, \theta}) = \int_0^\infty e^{-\lambda s} \nu_s(F^\theta)\, ds$. -/
theorem laplace_integral_configObs_of_isFokkerPlanckSolution
    {μ₀ : Measure (MarkedConfig V σ)} {ν : ℝ≥0 → Measure (MarkedConfig V σ)}
    (hν : IsFokkerPlanckSolution V σ hm χ μ₀ ν) (θ : TestPotentialIdx)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ γ, resolventEvolvedObs V σ hm χ θ 0 hlam γ ∂μ₀ =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(lam * s)) *
        ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s)) := by
  rw [isFokkerPlanckSolution_iff] at hν
  obtain ⟨hmem, hL⟩ := kolmogorovOpPMap_resolventEvolvedObsC V σ hm χ θ 0 hlam
  let F : (kolmogorovOpPMap V σ hm χ).domain := ⟨resolventEvolvedObsC V σ hm χ θ 0 hlam, hmem⟩
  let Fb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (F : ↥(kolmogorovBanachSpace V σ hm χ))
  let LFb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
  let g : ℝ → ℝ := fun s ↦ ∫ γ, Fb γ ∂(ν (Real.toNNReal s))
  let h : ℝ → ℝ := fun s ↦ ∫ γ, LFb γ ∂(ν (Real.toNNReal s))
  have hm_h : Measurable h :=
    (measurable_integral_boundedBorelMap hν.1 hν.2.2.1 LFb).comp
      continuous_real_toNNReal.measurable
  have hbd_h : ∀ s, |h s| ≤ ‖LFb‖ := fun s ↦ by
    have := hν.1 (Real.toNNReal s)
    exact abs_integral_boundedBorelMap_le LFb (ν (Real.toNNReal s))
  have hrel : ∀ T ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ) T, g s = g 0 + ∫ u in (0 : ℝ)..s, h u := by
    intro T _ s hs
    have hfp := hν.2.2.2 F (Real.toNNReal s)
    rw [Real.coe_toNNReal s hs.1] at hfp
    simpa only [g, h, Real.toNNReal_zero, hν.2.1] using hfp
  have hdiff : ∀ s : ℝ, lam * g s - h s = ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s)) := by
    intro s
    have := hν.1 (Real.toNNReal s)
    have hLF_eq : LFb = lam • Fb - configObsBorel V σ θ := by
      have h0 : shiftedEvolvedObs V σ hm χ θ 0 0 = configObsBorel V σ θ := by
        rw [shiftedEvolvedObs_zero, evolvedObs_zero]
      simpa only [F, Fb, LFb, resolventEvolvedObs_def, h0] using hL
    have hsub : h s = lam * g s - ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s)) := by
      dsimp only [h]
      rw [hLF_eq]
      have hint1 : Integrable (fun γ ↦ (lam • Fb) γ) (ν (Real.toNNReal s)) :=
        (lam • Fb).integrable _
      have hint2 : Integrable (fun γ ↦ configObsBorel V σ θ γ) (ν (Real.toNNReal s)) :=
        (configObsBorel V σ θ).integrable _
      have hrew : (fun γ ↦ (lam • Fb - configObsBorel V σ θ) γ) =
          fun γ ↦ (lam • Fb) γ - configObsBorel V σ θ γ := funext fun γ ↦ rfl
      rw [hrew, integral_sub hint1 hint2]
      have hsm : ∫ γ, (lam • Fb) γ ∂(ν (Real.toNNReal s)) = lam * g s := by
        simp only [BoundedBorelMap.smul_apply, smul_eq_mul, g]
        exact integral_const_mul lam _
      rw [hsm]
      simp only [configObsBorel_apply]
    linarith
  have hibp_T : ∀ T ≥ (0 : ℝ),
      ∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) *
        ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s)) =
      g 0 - Real.exp (-(lam * T)) * g T := fun T hT ↦ by
    simp_rw [← hdiff]
    exact ibp_exp_intervalIntegral hT hm_h hbd_h (hrel T hT)
  have hf_meas : Measurable fun s : ℝ ↦ ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s)) := by
    have hrew : (fun s : ℝ ↦ ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s))) =
        fun s ↦ ∫ γ, configObsBCF V σ θ γ ∂(ν (Real.toNNReal s)) := funext fun s ↦ by
      simp only [configObsBCF_apply]
    rw [hrew]
    exact (hν.2.2.1 (configObsBCF V σ θ)).comp continuous_real_toNNReal.measurable
  have hf_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam * s)) *
      ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s))) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam * s))) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
    refine hbase.mono' (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).measurable.mul hf_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have := hν.1 (Real.toNNReal s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbd : |∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s))| ≤ 1 := by
      simpa [configObsBorel_apply] using (abs_integral_boundedBorelMap_le (configObsBorel V σ θ)
        (ν (Real.toNNReal s))).trans ((BoundedBorelMap.norm_le zero_le_one).mpr fun γ ↦ by
          rw [Real.norm_eq_abs, configObsBorel_apply, abs_of_pos (configObs_pos V σ θ γ)]
          exact configObs_le_one V σ θ γ)
    exact mul_le_of_le_one_right (Real.exp_pos _).le hbd
  have htend_L := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf_int tendsto_id
  have htend_R : Filter.Tendsto (fun T : ℝ ↦ g 0 - Real.exp (-(lam * T)) * g T)
      Filter.atTop (𝓝 (g 0)) := by
    have ht0 : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-(lam * T)) * g T) Filter.atTop (𝓝 0) := by
      have hneg : Filter.Tendsto (fun T : ℝ ↦ -(lam * T)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun T ↦ ?_) (by simpa only [zero_mul] using
          (Real.tendsto_exp_atBot.comp hneg).mul_const ‖Fb‖))
      have := hν.1 (Real.toNNReal T)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_integral_boundedBorelMap_le Fb (ν (Real.toNNReal T)))
        (Real.exp_pos _).le
    simpa using tendsto_const_nhds.sub ht0
  have hev : (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, Real.exp (-(lam * s)) *
        ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s))) =ᶠ[Filter.atTop]
      fun T : ℝ ↦ g 0 - Real.exp (-(lam * T)) * g T :=
    Filter.eventually_atTop.mpr ⟨0, hibp_T⟩
  have hg0 : g 0 = ∫ γ, resolventEvolvedObs V σ hm χ θ 0 hlam γ ∂μ₀ := by
    simp [g, F, Fb, hν.2.1, resolventEvolvedObs_def]
  rw [← hg0]
  exact (tendsto_nhds_unique htend_L (htend_R.congr' hev.symm)).symm

/-- Uniqueness half of Lemma 5.2: every solution $\nu$ of `(FPE)` with initial
distribution $\mu_0 \in \mathcal{P}(\widehat{\Gamma})$ coincides with `evolvedMeasure`. -/
theorem isFokkerPlanckSolution_eq_evolvedMeasure
    {μ₀ : Measure (MarkedConfig V σ)} [IsProbabilityMeasure μ₀]
    {ν : ℝ≥0 → Measure (MarkedConfig V σ)}
    (hν : IsFokkerPlanckSolution V σ hm χ μ₀ ν) (t : ℝ≥0) :
    ν t = evolvedMeasure V σ hm χ t μ₀ := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [((isFokkerPlanckSolution_iff V σ hm χ).mp hν).2.1, evolvedMeasure_zero]
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  have hμ := isFokkerPlanckSolution_evolvedMeasure V σ hm χ μ₀
  let P₁ : ProbabilityMeasure (MarkedConfig V σ) :=
    ⟨ν t, ((isFokkerPlanckSolution_iff V σ hm χ).mp hν).1 t⟩
  let P₂ : ProbabilityMeasure (MarkedConfig V σ) := ⟨evolvedMeasure V σ hm χ t μ₀, inferInstance⟩
  suffices hP : P₁ = P₂ from congrArg ProbabilityMeasure.toMeasure hP
  refine ProbabilityMeasure.isSeparating_iff.mp (isSeparating_configObsFamily V σ) fun f hf ↦ ?_
  rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
  simp only [P₁, P₂, ProbabilityMeasure.coe_mk, configObsBCF_apply]
  have hdom_mem : ⟨configObsBorel V σ θ, configObsBorel_mem_kolmogorovBanachSpace V σ hm χ θ⟩ ∈
      (kolmogorovOpPMap V σ hm χ).domain := by
    rw [← kolmogorovDomain_def]
    have h0 : shiftedEvolvedObs V σ hm χ θ 0 0 = configObsBorel V σ θ := by
      rw [shiftedEvolvedObs_zero, evolvedObs_zero]
    have hmem := (shiftedEvolvedObs_mem_kolmogorovDomain V σ hm χ θ 0).1
    convert hmem using 2
    exact h0.symm
  let F_θ : (kolmogorovOpPMap V σ hm χ).domain :=
    ⟨⟨configObsBorel V σ θ, configObsBorel_mem_kolmogorovBanachSpace V σ hm χ θ⟩, hdom_mem⟩
  let g₁ : ℝ → ℝ := fun s ↦ ∫ γ, configObs V σ θ γ ∂(ν (Real.toNNReal s))
  let g₂ : ℝ → ℝ := fun s ↦ ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ (Real.toNNReal s) μ₀)
  have hg_cont : ∀ {ν' : ℝ≥0 → Measure (MarkedConfig V σ)},
      IsFokkerPlanckSolution V σ hm χ μ₀ ν' →
      ContinuousOn (fun s : ℝ ↦ ∫ γ, configObs V σ θ γ ∂(ν' (Real.toNNReal s))) (Set.Ioi 0) :=
    fun {ν'} hν' ↦ by
      have hlip := lipschitz_integral_isFokkerPlanckSolution V σ hm χ hν' F_θ
      have hrew : (fun s : ℝ ↦ ∫ γ, configObs V σ θ γ ∂(ν' (Real.toNNReal s))) =
          (fun r : ℝ≥0 ↦ ∫ γ, ((F_θ : ↥(kolmogorovBanachSpace V σ hm χ)) :
            BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν' r)) ∘ Real.toNNReal :=
        funext fun s ↦ by simp [F_θ, configObsBorel_apply]
      rw [hrew]
      exact (hlip.continuous.comp continuous_real_toNNReal).continuousOn
  have hg_int : ∀ {ν' : ℝ≥0 → Measure (MarkedConfig V σ)},
      IsFokkerPlanckSolution V σ hm χ μ₀ ν' →
      IntegrableOn (fun s : ℝ ↦ Real.exp (-((1 : ℝ) * s)) *
        ∫ γ, configObs V σ θ γ ∂(ν' (Real.toNNReal s))) (Set.Ioi 0) := fun {ν'} hν' ↦ by
    rw [isFokkerPlanckSolution_iff] at hν'
    have hbase : IntegrableOn (fun s : ℝ ↦ Real.exp (-((1 : ℝ) * s))) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one
    have hmeas : Measurable fun s : ℝ ↦ ∫ γ, configObs V σ θ γ ∂(ν' (Real.toNNReal s)) := by
      have hrew : (fun s : ℝ ↦ ∫ γ, configObs V σ θ γ ∂(ν' (Real.toNNReal s))) =
          fun s ↦ ∫ γ, configObsBCF V σ θ γ ∂(ν' (Real.toNNReal s)) := funext fun s ↦ by
        simp only [configObsBCF_apply]
      rw [hrew]
      exact (hν'.2.2.1 (configObsBCF V σ θ)).comp continuous_real_toNNReal.measurable
    refine hbase.mono' (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).measurable.mul hmeas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have := hν'.1 (Real.toNNReal s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbd : |∫ γ, configObs V σ θ γ ∂(ν' (Real.toNNReal s))| ≤ 1 := by
      simpa [configObsBorel_apply] using (abs_integral_boundedBorelMap_le (configObsBorel V σ θ)
        (ν' (Real.toNNReal s))).trans ((BoundedBorelMap.norm_le zero_le_one).mpr fun γ ↦ by
          rw [Real.norm_eq_abs, configObsBorel_apply, abs_of_pos (configObs_pos V σ θ γ)]
          exact configObs_le_one V σ θ γ)
    exact mul_le_of_le_one_right (Real.exp_pos _).le hbd
  have hlap : ∀ lam ≥ (1 : ℝ),
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(lam * s)) * g₁ s =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(lam * s)) * g₂ s := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    rw [← laplace_integral_configObs_of_isFokkerPlanckSolution V σ hm χ hν θ hlam_pos,
      ← laplace_integral_configObs_of_isFokkerPlanckSolution V σ hm χ hμ θ hlam_pos]
  have heq := eq_of_laplace_eq_of_continuousOn (hg_cont hν) (hg_cont hμ) (hg_int hν) (hg_int hμ)
    hlap
  have ht_eq := heq ht_pos
  dsimp only [g₁, g₂] at ht_eq
  rwa [Real.toNNReal_coe] at ht_eq

end FokkerPlanckUniqueness

end

end Papers.arxiv_2112_04992
