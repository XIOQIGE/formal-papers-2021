module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2103_08260.Rellich

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hidden Boundary Regularity and Boundary Observability (`Section 3`, `Lemma 3.1` & `Theorem 4.1.1`)

This module completes Section 3 (`main.tex:858-1051`) of `arXiv:2103.08260`:
* Unique continuous linear `L²(0, T)` hidden-regularity trace extensions `normalTraceLeftCLM V hT`
  and `normalTraceRightCLM V hT` for all `V¹_a`-mild solutions (`Lemma 3.1`).
* `Lemma 3.1` (`main.tex:871-889`): Rellich multiplier identity `(4.1.2)` (`rellich_identity_mild`)
  and hidden-regularity bounds `(4.1.1)` and `(4.1.1a)` (`hidden_regularity_left`,
  `hidden_regularity_right`) with the sharp factor `max 4 W.friedrichsCSq` matching `(4.1.5.1)` and
  `Th 4.1.1` (the literal `max 1 C_a²` is refuted in `ObservabilityExamples.lean`).
* Equipartition identity `(4.1.6)` (`equipartition_identity_mild`, `main.tex:946-952`).
* Boundary `V¹_a`-observability `(3.1)` (`IsBoundaryObservable`, `IsObservabilityConstant`,
  `observabilityConstSup`), outer log-derivative conditions `(4.0.1)`–`(4.0.2)`
  (`HasOuterLogDerivBounds`), `Theorem 4.1.1` (`weighted_boundary_observability_estimate`,
  `(4.1.7)`), explicit observability constant `explicitObservabilityConst`, and critical
  observability time `T_a` (`criticalObservabilityTime`, `(4.17)`, `main.tex:1048-1050`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Classical & mild `Lemma 3.1` (`(4.1.1)`–`(4.1.2)`) and Equipartition `(4.1.6)` -/

section Lemma31AndEquipartition

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Repaired hidden-regularity constant factor
`max{4, C_a²} + 2T + 2T max{κ_{1,a} μ_{1,a}, κ_{2,a} μ_{2,a}}` in `Lemma 3.1`
(`(4.1.1)`–`(4.1.1a)` and `(4.1.5.1)`, `main.tex:876, 878, 936`). -/
def hiddenRegularityFactor (D : SpatialDomain) (W : DegenerateWeight D) (T : ℝ) : ℝ :=
  max 4 W.friedrichsCSq + 2 * T + 2 * T * max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)

lemma hiddenRegularityFactor_pos {T : ℝ} (hT : 0 ≤ T) : 0 < hiddenRegularityFactor D W T := by
  dsimp only [hiddenRegularityFactor]
  have h4 : (4 : ℝ) ≤ max 4 W.friedrichsCSq := le_max_left _ _
  have hm : 0 ≤ max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2) :=
    (mul_pos (zero_lt_one.trans_le W.one_le_kappa1) W.mu1_pos).le.trans (le_max_left _ _)
  nlinarith

/-- Classical Rellich identity `(4.1.2)` (`main.tex:883-888`) for `U₀ ∈ D(\mathcal{A})`. -/
theorem rellich_identity_classical {T : ℝ} (hT : 0 ≤ T) (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    (1 - D.c) * W.a D.c *
        (∫ t in Ioo 0 T, (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) +
      (D.d - 1) * W.a D.d *
        (∫ t in Ioo 0 T, (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) =
      2 * (⟪rellichMulCLM V (waveGroup V T (U₀ : StateSpace V)).disp,
            (waveGroup V T (U₀ : StateSpace V)).vel⟫_ℝ -
          ⟪rellichMulCLM V (U₀ : StateSpace V).disp, (U₀ : StateSpace V).vel⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, (‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
          rellichWeightedQuad V (waveGroup V t (U₀ : StateSpace V)).disp) := by
  dsimp only
  let hmem := (isClassicalSolution_waveGroup V U₀).1
  have hderiv_orb := (isClassicalSolution_waveGroup V U₀).2.1
  let ψ : ℝ → ℝ := fun t ↦
    2 * ⟪rellichMulCLM V (waveGroup V t (U₀ : StateSpace V)).disp,
      (waveGroup V t (U₀ : StateSpace V)).vel⟫_ℝ
  let trFun : ℝ → ℝ := fun t ↦
    (1 - D.c) * W.a D.c * (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2 +
      (D.d - 1) * W.a D.d * (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2
  let intFun : ℝ → ℝ := fun t ↦
    ‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
      rellichWeightedQuad V (waveGroup V t (U₀ : StateSpace V)).disp
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (trFun t - intFun t) t := fun t ↦ by
    let Ut : waveDomain V := ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩
    have hd_disp :=
      (((rellichMulCLM V).comp (StateSpace.dispL V)).hasFDerivAt).comp_hasDerivAt t (hderiv_orb t)
    have hd_vel := ((StateSpace.velL V).hasFDerivAt).comp_hasDerivAt t (hderiv_orb t)
    have hd_in := (hd_disp.inner ℝ hd_vel).const_mul 2
    have hd_psi : HasDerivAt ψ
        (2 * (⟪((rellichMulCLM V).comp (StateSpace.dispL V)) (waveGroup V t (U₀ : StateSpace V)),
            (StateSpace.velL V) (waveOperator V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩)⟫_ℝ +
          ⟪((rellichMulCLM V).comp (StateSpace.dispL V))
              (waveOperator V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩),
            (StateSpace.velL V) (waveGroup V t (U₀ : StateSpace V))⟫_ℝ)) t := by
      refine hd_in.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [ψ, Function.comp_def, ContinuousLinearMap.comp_apply]
      rw [StateSpace.dispL_apply, StateSpace.velL_apply]
    refine hd_psi.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, StateSpace.dispL_apply, StateSpace.velL_apply,
      waveOperator_apply, StateSpace.disp_mk, StateSpace.vel_mk]
    have hsp1 := two_mul_inner_rellichMulCLM_valueCLM V (velLift Ut)
    rw [valueCLM_velLift Ut] at hsp1
    have hsp2 := two_mul_inner_rellichMulCLM_fluxDeriv V Ut
    have hterm2 : ⟪rellichMulCLM V (velLift Ut), Ut.1.vel⟫_ℝ =
        ⟪rellichMulCLM V (velLift Ut), V1a0Energy.valueCLM V (velLift Ut)⟫_ℝ := by
      rw [← valueCLM_velLift Ut]
    rw [valueCLM_velLift Ut] at hterm2
    have hsum : 2 * (⟪rellichMulCLM V Ut.1.disp, Ut.2.1.fluxDeriv⟫_ℝ +
        ⟪rellichMulCLM V (velLift Ut), Ut.1.vel⟫_ℝ) =
        ((1 - D.c) * W.a D.c * (domainTraceLeft V Ut) ^ 2 +
          (D.d - 1) * W.a D.d * (domainTraceRight V Ut) ^ 2) -
        (‖Ut.1.vel‖ ^ 2 + rellichWeightedQuad V Ut.1.disp) := by
      linarith [hsp1, hsp2]
    exact hsum
  have htr_cont : Continuous trFun := by
    have hc1 := (continuous_domainTraceLeft_orbit V U₀).pow 2
    have hc2 := (continuous_domainTraceRight_orbit V U₀).pow 2
    exact (((continuous_const (y := (1 - D.c) * W.a D.c)).mul hc1).add
      ((continuous_const (y := (D.d - 1) * W.a D.d)).mul hc2)).congr fun t ↦ by
      simp [trFun]
  have hint_cont : Continuous intFun := by
    have hcont_U := (waveGroup V).continuous_orbit (U₀ : StateSpace V)
    exact (((((StateSpace.velL V).continuous.comp hcont_U).norm).pow 2).add
      ((continuous_rellichWeightedQuad V).comp
        ((StateSpace.dispL V).continuous.comp hcont_U))).congr fun t ↦ by
      simp [intFun, StateSpace.velL_apply, StateSpace.dispL_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ ↦ hψ_deriv t) ((htr_cont.sub hint_cont).intervalIntegrable 0 T)
  have hftc_sub : (∫ t in (0 : ℝ)..T, trFun t) - (∫ t in (0 : ℝ)..T, intFun t) = ψ T - ψ 0 := by
    rw [← intervalIntegral.integral_sub (htr_cont.intervalIntegrable 0 T)
      (hint_cont.intervalIntegrable 0 T)]
    exact hftc
  have htr_split : ∫ t in (0 : ℝ)..T, trFun t =
      (1 - D.c) * W.a D.c *
        (∫ t in Ioo 0 T, (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) +
      (D.d - 1) * W.a D.d *
        (∫ t in Ioo 0 T, (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) := by
    have hc1 : Continuous (fun t : ℝ ↦
        (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) :=
      ((continuous_domainTraceLeft_orbit V U₀).pow 2).congr fun _ ↦ rfl
    have hc2 : Continuous (fun t : ℝ ↦
        (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) :=
      ((continuous_domainTraceRight_orbit V U₀).pow 2).congr fun _ ↦ rfl
    have hc1m : Continuous (fun t : ℝ ↦ (1 - D.c) * W.a D.c *
        (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) :=
      (continuous_const.mul hc1).congr fun _ ↦ rfl
    have hc2m : Continuous (fun t : ℝ ↦ (D.d - 1) * W.a D.d *
        (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) :=
      (continuous_const.mul hc2).congr fun _ ↦ rfl
    dsimp only [trFun]
    rw [intervalIntegral.integral_add (hc1m.intervalIntegrable 0 T)
      (hc2m.intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hψ0 : ψ 0 = 2 * ⟪rellichMulCLM V (U₀ : StateSpace V).disp, (U₀ : StateSpace V).vel⟫_ℝ := by
    dsimp only [ψ]
    rw [(waveGroup V).map_zero_apply]
  linarith [hftc_sub, htr_split, hψ0]

/-- Classical hidden-regularity bound (`Lemma 3.1`) on `D(\mathcal{A})`. -/
theorem hidden_regularity_classical {T : ℝ} (hT : 0 ≤ T) (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    (1 - D.c) * W.a D.c *
        (∫ t in Ioo 0 T, (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) +
      (D.d - 1) * W.a D.d *
        (∫ t in Ioo 0 T, (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) ^ 2) ≤
      hiddenRegularityFactor D W T * waveEnergy (U₀ : StateSpace V) := by
  dsimp only
  rw [rellich_identity_classical V hT U₀]
  have hendT := abs_inner_rellichMulCLM_vel_le (waveGroup V T (U₀ : StateSpace V))
  rw [waveEnergy_waveGroup_eq V (U₀ : StateSpace V) T] at hendT
  have hend0 := abs_inner_rellichMulCLM_vel_le (U₀ : StateSpace V)
  have hend : 2 * (⟪rellichMulCLM V (waveGroup V T (U₀ : StateSpace V)).disp,
        (waveGroup V T (U₀ : StateSpace V)).vel⟫_ℝ -
      ⟪rellichMulCLM V (U₀ : StateSpace V).disp, (U₀ : StateSpace V).vel⟫_ℝ) ≤
      max 4 W.friedrichsCSq * waveEnergy (U₀ : StateSpace V) := by
    have h1 := le_abs_self ⟪rellichMulCLM V (waveGroup V T (U₀ : StateSpace V)).disp,
      (waveGroup V T (U₀ : StateSpace V)).vel⟫_ℝ
    have h2 := neg_le_abs ⟪rellichMulCLM V (U₀ : StateSpace V).disp, (U₀ : StateSpace V).vel⟫_ℝ
    linarith
  let K : ℝ := 1 + max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]
    linarith [mul_pos (zero_lt_one.trans_le W.one_le_kappa1) W.mu1_pos,
      le_max_left (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)]
  have hint_pt : ∀ t : ℝ, ‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
      rellichWeightedQuad V (waveGroup V t (U₀ : StateSpace V)).disp ≤
      (2 * K) * waveEnergy (U₀ : StateSpace V) := fun t ↦ by
    have hq := rellichWeightedQuad_le (waveGroup V t (U₀ : StateSpace V)).disp
    have hen := waveEnergy_waveGroup_eq V (U₀ : StateSpace V) t
    rw [waveEnergy_eq_half_norm_sq, StateSpace.norm_sq_eq] at hen
    calc
      ‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
          rellichWeightedQuad V (waveGroup V t (U₀ : StateSpace V)).disp
          ≤ 1 * ‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
              K * ‖(waveGroup V t (U₀ : StateSpace V)).disp‖ ^ 2 := by linarith
      _ ≤ K * ‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
              K * ‖(waveGroup V t (U₀ : StateSpace V)).disp‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hK_ge1 (sq_nonneg _)) le_rfl
      _ = (2 * K) * ((1 / 2 : ℝ) * (‖(waveGroup V t (U₀ : StateSpace V)).disp‖ ^ 2 +
              ‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2)) := by ring
      _ = (2 * K) * waveEnergy (U₀ : StateSpace V) := by rw [hen]
  have hint_cont : Continuous (fun t : ℝ ↦
      ‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
        rellichWeightedQuad V (waveGroup V t (U₀ : StateSpace V)).disp) := by
    have hcont_U := (waveGroup V).continuous_orbit (U₀ : StateSpace V)
    exact (((((StateSpace.velL V).continuous.comp hcont_U).norm).pow 2).add
      ((continuous_rellichWeightedQuad V).comp
        ((StateSpace.dispL V).continuous.comp hcont_U))).congr fun t ↦ by
      simp [StateSpace.velL_apply, StateSpace.dispL_apply]
  have hint_le : ∫ t in (0 : ℝ)..T, (‖(waveGroup V t (U₀ : StateSpace V)).vel‖ ^ 2 +
      rellichWeightedQuad V (waveGroup V t (U₀ : StateSpace V)).disp) ≤
      (2 * T * K) * waveEnergy (U₀ : StateSpace V) := by
    have hmono := intervalIntegral.integral_mono_on hT
      (hint_cont.intervalIntegrable 0 T) (continuous_const.intervalIntegrable (μ := volume) 0 T)
      fun t _ ↦ hint_pt t
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  dsimp only [hiddenRegularityFactor, K] at hint_le ⊢
  linarith

private lemma memLp_domainTraceLeft_Ioo {T : ℝ} (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    MemLp (fun t ↦ domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) 2
      (volume.restrict (Ioo 0 T)) := by
  dsimp only
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hcont := continuous_domainTraceLeft_orbit V U₀
  rcases le_or_gt T 0 with hT | hT
  · refine MemLp.of_bound hcont.aestronglyMeasurable 0 ?_
    rw [Ioo_eq_empty (not_lt.2 hT), Measure.restrict_empty]
    simp
  · obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT.le⟩
      hcont.norm.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable
      ‖domainTraceLeft V ⟨waveGroup V t₀ (U₀ : StateSpace V),
        (isClassicalSolution_waveGroup V U₀).1 t₀⟩‖
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hmax (Ioo_subset_Icc_self ht))

private lemma memLp_domainTraceRight_Ioo {T : ℝ} (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    MemLp (fun t ↦ domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) 2
      (volume.restrict (Ioo 0 T)) := by
  dsimp only
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hcont := continuous_domainTraceRight_orbit V U₀
  rcases le_or_gt T 0 with hT | hT
  · refine MemLp.of_bound hcont.aestronglyMeasurable 0 ?_
    rw [Ioo_eq_empty (not_lt.2 hT), Measure.restrict_empty]
    simp
  · obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT.le⟩
      hcont.norm.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable
      ‖domainTraceRight V ⟨waveGroup V t₀ (U₀ : StateSpace V),
        (isClassicalSolution_waveGroup V U₀).1 t₀⟩‖
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hmax (Ioo_subset_Icc_self ht))

/-- Continuous linear map on `D(\mathcal{A})` (with the ambient `StateSpace V` norm) sending `U₀`
to `y_x(·, c) ∈ L²(0, T)`. -/
def traceLeftDomCLM {T : ℝ} (hT : 0 < T) :
    waveDomain V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  let C : ℝ := Real.sqrt (hiddenRegularityFactor D W T / (2 * (1 - D.c) * W.a D.c))
  LinearMap.mkContinuous
    { toFun := fun U₀ ↦ (memLp_domainTraceLeft_Ioo V (T := T) U₀).toLp _
      map_add' := fun U Z ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_domainTraceLeft_Ioo V (T := T) (U + Z))
        have h3 := (Lp.coeFn_add ((memLp_domainTraceLeft_Ioo V (T := T) U).toLp _)
          ((memLp_domainTraceLeft_Ioo V (T := T) Z).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_domainTraceLeft_Ioo V (T := T) U)).add
            (MemLp.coeFn_toLp (memLp_domainTraceLeft_Ioo V (T := T) Z)))
        filter_upwards [h1, h3] with t ht1 ht3
        dsimp only [Pi.add_apply] at ht3 ⊢
        rw [ht1, ht3]
        have hsum : (⟨waveGroup V t ((U + Z : waveDomain V) : StateSpace V),
            (isClassicalSolution_waveGroup V (U + Z)).1 t⟩ : waveDomain V) =
            ⟨waveGroup V t (U : StateSpace V), (isClassicalSolution_waveGroup V U).1 t⟩ +
              ⟨waveGroup V t (Z : StateSpace V), (isClassicalSolution_waveGroup V Z).1 t⟩ := by
          ext1; exact map_add (waveGroup V t) _ _
        rw [hsum, domainTraceLeft_add]
      map_smul' := fun c U ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_domainTraceLeft_Ioo V (T := T) (c • U))
        have h3 := (Lp.coeFn_smul c ((memLp_domainTraceLeft_Ioo V (T := T) U).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_domainTraceLeft_Ioo V (T := T) U)).const_smul c)
        filter_upwards [h1, h3] with t ht1 ht3
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at ht3 ⊢
        rw [ht1, ht3]
        have hsmul : (⟨waveGroup V t ((c • U : waveDomain V) : StateSpace V),
            (isClassicalSolution_waveGroup V (c • U)).1 t⟩ : waveDomain V) =
            c • ⟨waveGroup V t (U : StateSpace V), (isClassicalSolution_waveGroup V U).1 t⟩ := by
          ext1; exact map_smul (waveGroup V t) c _
        rw [hsmul, domainTraceLeft_smul] }
    C
    (fun U₀ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hac_pos : 0 < W.a D.c := W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne
      have h1c_pos : 0 < 1 - D.c := sub_pos.2 D.hc_lt_one
      have hd_pos : 0 < 2 * (1 - D.c) * W.a D.c := by positivity
      have hC_pos : 0 ≤ C := Real.sqrt_nonneg _
      have hsq : ‖(memLp_domainTraceLeft_Ioo V (T := T) U₀).toLp _‖ ^ 2 ≤ (C * ‖U₀‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow]
        have hC2 : C ^ 2 = hiddenRegularityFactor D W T / (2 * (1 - D.c) * W.a D.c) :=
          Real.sq_sqrt (div_nonneg (hiddenRegularityFactor_pos hT.le).le hd_pos.le)
        rw [hC2]
        have hae : (fun t ↦ ‖((memLp_domainTraceLeft_Ioo V (T := T) U₀).toLp _ : ℝ → ℝ) t‖ ^ 2) =ᵐ[
            volume.restrict (Ioo 0 T)] fun t ↦
            (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V),
              (isClassicalSolution_waveGroup V U₀).1 t⟩) ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp (memLp_domainTraceLeft_Ioo V (T := T) U₀)] with t ht
          rw [ht, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae hae]
        have hhr := hidden_regularity_classical V hT.le U₀
        dsimp only at hhr
        have hnonneg_R : 0 ≤ (D.d - 1) * W.a D.d *
            (∫ t in Ioo 0 T, (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V),
              (isClassicalSolution_waveGroup V U₀).1 t⟩) ^ 2) :=
          mul_nonneg (mul_nonneg (sub_pos.2 D.one_lt_hd).le
            (W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne').le)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
        rw [waveEnergy_eq_half_norm_sq] at hhr
        have h1 : (1 - D.c) * W.a D.c *
            (∫ t in Ioo 0 T, (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V),
              (isClassicalSolution_waveGroup V U₀).1 t⟩) ^ 2) ≤
            (hiddenRegularityFactor D W T / 2) * ‖(U₀ : StateSpace V)‖ ^ 2 := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
        have hcoe : ‖U₀‖ = ‖(U₀ : StateSpace V)‖ := rfl
        rw [hcoe]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_pos (norm_nonneg _)) hsq)

/-- Continuous linear map on `D(\mathcal{A})` (with the ambient `StateSpace V` norm) sending `U₀`
to `y_x(·, d) ∈ L²(0, T)`. -/
def traceRightDomCLM {T : ℝ} (hT : 0 < T) :
    waveDomain V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  let C : ℝ := Real.sqrt (hiddenRegularityFactor D W T / (2 * (D.d - 1) * W.a D.d))
  LinearMap.mkContinuous
    { toFun := fun U₀ ↦ (memLp_domainTraceRight_Ioo V (T := T) U₀).toLp _
      map_add' := fun U Z ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_domainTraceRight_Ioo V (T := T) (U + Z))
        have h3 := (Lp.coeFn_add ((memLp_domainTraceRight_Ioo V (T := T) U).toLp _)
          ((memLp_domainTraceRight_Ioo V (T := T) Z).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_domainTraceRight_Ioo V (T := T) U)).add
            (MemLp.coeFn_toLp (memLp_domainTraceRight_Ioo V (T := T) Z)))
        filter_upwards [h1, h3] with t ht1 ht3
        dsimp only [Pi.add_apply] at ht3 ⊢
        rw [ht1, ht3]
        have hsum : (⟨waveGroup V t ((U + Z : waveDomain V) : StateSpace V),
            (isClassicalSolution_waveGroup V (U + Z)).1 t⟩ : waveDomain V) =
            ⟨waveGroup V t (U : StateSpace V), (isClassicalSolution_waveGroup V U).1 t⟩ +
              ⟨waveGroup V t (Z : StateSpace V), (isClassicalSolution_waveGroup V Z).1 t⟩ := by
          ext1; exact map_add (waveGroup V t) _ _
        rw [hsum, domainTraceRight_add]
      map_smul' := fun c U ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_domainTraceRight_Ioo V (T := T) (c • U))
        have h3 := (Lp.coeFn_smul c ((memLp_domainTraceRight_Ioo V (T := T) U).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_domainTraceRight_Ioo V (T := T) U)).const_smul c)
        filter_upwards [h1, h3] with t ht1 ht3
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at ht3 ⊢
        rw [ht1, ht3]
        have hsmul : (⟨waveGroup V t ((c • U : waveDomain V) : StateSpace V),
            (isClassicalSolution_waveGroup V (c • U)).1 t⟩ : waveDomain V) =
            c • ⟨waveGroup V t (U : StateSpace V), (isClassicalSolution_waveGroup V U).1 t⟩ := by
          ext1; exact map_smul (waveGroup V t) c _
        rw [hsmul, domainTraceRight_smul] }
    C
    (fun U₀ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have had_pos : 0 < W.a D.d := W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne'
      have hd1_pos : 0 < D.d - 1 := sub_pos.2 D.one_lt_hd
      have hd_pos : 0 < 2 * (D.d - 1) * W.a D.d := by positivity
      have hC_pos : 0 ≤ C := Real.sqrt_nonneg _
      have hsq : ‖(memLp_domainTraceRight_Ioo V (T := T) U₀).toLp _‖ ^ 2 ≤ (C * ‖U₀‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow]
        have hC2 : C ^ 2 = hiddenRegularityFactor D W T / (2 * (D.d - 1) * W.a D.d) :=
          Real.sq_sqrt (div_nonneg (hiddenRegularityFactor_pos hT.le).le hd_pos.le)
        rw [hC2]
        have hae : (fun t ↦ ‖((memLp_domainTraceRight_Ioo V (T := T) U₀).toLp _ : ℝ → ℝ) t‖ ^ 2) =ᵐ[
            volume.restrict (Ioo 0 T)] fun t ↦
            (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V),
              (isClassicalSolution_waveGroup V U₀).1 t⟩) ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp (memLp_domainTraceRight_Ioo V (T := T) U₀)] with t ht
          rw [ht, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae hae]
        have hhr := hidden_regularity_classical V hT.le U₀
        dsimp only at hhr
        have hnonneg_L : 0 ≤ (1 - D.c) * W.a D.c *
            (∫ t in Ioo 0 T, (domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V),
              (isClassicalSolution_waveGroup V U₀).1 t⟩) ^ 2) :=
          mul_nonneg (mul_nonneg (sub_pos.2 D.hc_lt_one).le
            (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne).le)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
        rw [waveEnergy_eq_half_norm_sq] at hhr
        have h1 : (D.d - 1) * W.a D.d *
            (∫ t in Ioo 0 T, (domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V),
              (isClassicalSolution_waveGroup V U₀).1 t⟩) ^ 2) ≤
            (hiddenRegularityFactor D W T / 2) * ‖(U₀ : StateSpace V)‖ ^ 2 := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
        have hcoe : ‖U₀‖ = ‖(U₀ : StateSpace V)‖ := rfl
        rw [hcoe]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_pos (norm_nonneg _)) hsq)

/-- Unique continuous linear hidden-regularity trace operator `U₀ ↦ y_x(·, c) ∈ L²(0, T)` on all
`V¹_a`-mild initial states `U₀ ∈ \mathcal{H}_a` (`Lemma 3.1`, `main.tex:873`). -/
def normalTraceLeftCLM {T : ℝ} (hT : 0 < T) :
    StateSpace V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (traceLeftDomCLM V hT).extend (Submodule.subtypeL (waveDomain V))

/-- Unique continuous linear hidden-regularity trace operator `U₀ ↦ y_x(·, d) ∈ L²(0, T)` on all
`V¹_a`-mild initial states `U₀ ∈ \mathcal{H}_a` (`Lemma 3.1`, `main.tex:873`). -/
def normalTraceRightCLM {T : ℝ} (hT : 0 < T) :
    StateSpace V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (traceRightDomCLM V hT).extend (Submodule.subtypeL (waveDomain V))

@[simp]
lemma normalTraceLeftCLM_coe_domain {T : ℝ} (hT : 0 < T) (U₀ : waveDomain V) :
    normalTraceLeftCLM V hT (U₀ : StateSpace V) = traceLeftDomCLM V hT U₀ :=
  ContinuousLinearMap.extend_eq _ (dense_waveDomain V).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing U₀

@[simp]
lemma normalTraceRightCLM_coe_domain {T : ℝ} (hT : 0 < T) (U₀ : waveDomain V) :
    normalTraceRightCLM V hT (U₀ : StateSpace V) = traceRightDomCLM V hT U₀ :=
  ContinuousLinearMap.extend_eq _ (dense_waveDomain V).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing U₀

lemma normalTraceLeftCLM_ae_of_domain {T : ℝ} (hT : 0 < T) (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    (normalTraceLeftCLM V hT (U₀ : StateSpace V) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩ := by
  dsimp only
  rw [normalTraceLeftCLM_coe_domain V hT U₀]
  exact MemLp.coeFn_toLp (memLp_domainTraceLeft_Ioo V U₀)

lemma normalTraceRightCLM_ae_of_domain {T : ℝ} (hT : 0 < T) (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    (normalTraceRightCLM V hT (U₀ : StateSpace V) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩ := by
  dsimp only
  rw [normalTraceRightCLM_coe_domain V hT U₀]
  exact MemLp.coeFn_toLp (memLp_domainTraceRight_Ioo V U₀)

private lemma continuous_bochner_orbit_integral {T : ℝ} {f : StateSpace V → ℝ}
    (hf_cont : Continuous f) {C : ℝ} (hf_bd : ∀ U : StateSpace V, |f U| ≤ C * ‖U‖ ^ 2) :
    Continuous (fun U₀ : StateSpace V ↦ ∫ t in (0 : ℝ)..T, f (waveGroup V t U₀)) := by
  rw [continuous_iff_seqContinuous]
  intro u U₀ hu
  have hconv : Filter.Tendsto (fun n ↦ ‖u n - U₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hu
  obtain ⟨B, hB⟩ := hconv.bddAbove_range
  let M : ℝ := |C| * (‖U₀‖ + max B 0) ^ 2
  have hnorm_u : ∀ n : ℕ, ‖u n‖ ≤ ‖U₀‖ + max B 0 := fun n ↦ by
    have h1 : ‖u n‖ ≤ ‖U₀‖ + ‖u n - U₀‖ := norm_le_insert' (u n) U₀
    have h2 : ‖u n - U₀‖ ≤ B := hB ⟨n, rfl⟩
    linarith [le_max_left B 0]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    (continuous_const.intervalIntegrable 0 T) ?_
  · refine Eventually.of_forall fun n ↦ ?_
    exact (hf_cont.comp ((waveGroup V).continuous_orbit (u n))).aestronglyMeasurable
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun t _ ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |f (waveGroup V t (u n))| ≤ C * ‖waveGroup V t (u n)‖ ^ 2 := hf_bd _
      _ = C * ‖u n‖ ^ 2 := by rw [norm_waveGroup_apply]
      _ ≤ |C| * ‖u n‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      _ ≤ |C| * (‖U₀‖ + max B 0) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm_u n) 2) (abs_nonneg _)
  · refine Eventually.of_forall fun t _ ↦ ?_
    exact (hf_cont.tendsto _).comp ((waveGroup V t).continuous.tendsto U₀ |>.comp hu)

/-- `Lemma 3.1` Rellich identity `(4.1.2)` (`main.tex:883-888`) for all `V¹_a`-mild solutions
(`U₀ ∈ \mathcal{H}_a`). -/
theorem rellich_identity_mild {T : ℝ} (hT : 0 < T) (U₀ : StateSpace V) :
    (1 - D.c) * W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) +
      (D.d - 1) * W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) =
      2 * (⟪rellichMulCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ -
          ⟪rellichMulCLM V U₀.disp, U₀.vel⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, (‖(waveGroup V t U₀).vel‖ ^ 2 +
          rellichWeightedQuad V (waveGroup V t U₀).disp) := by
  have hLHS_norm : ∀ U : StateSpace V,
      (1 - D.c) * W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U t) ^ 2) +
        (D.d - 1) * W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U t) ^ 2) =
      (1 - D.c) * W.a D.c * ‖normalTraceLeftCLM V hT U‖ ^ 2 +
        (D.d - 1) * W.a D.d * ‖normalTraceRightCLM V hT U‖ ^ 2 := fun U ↦ by
    have h1 : ∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U t) ^ 2 =
        ‖normalTraceLeftCLM V hT U‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    have h2 : ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U t) ^ 2 =
        ‖normalTraceRightCLM V hT U‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [h1, h2]
  rw [hLHS_norm]
  let lhs : StateSpace V → ℝ := fun U ↦
    (1 - D.c) * W.a D.c * ‖normalTraceLeftCLM V hT U‖ ^ 2 +
      (D.d - 1) * W.a D.d * ‖normalTraceRightCLM V hT U‖ ^ 2
  let rhs : StateSpace V → ℝ := fun U ↦
    2 * (⟪rellichMulCLM V (waveGroup V T U).disp, (waveGroup V T U).vel⟫_ℝ -
        ⟪rellichMulCLM V U.disp, U.vel⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, (‖(waveGroup V t U).vel‖ ^ 2 +
        rellichWeightedQuad V (waveGroup V t U).disp)
  change lhs U₀ = rhs U₀
  have hlhs_cont : Continuous lhs :=
    (continuous_const.mul (((normalTraceLeftCLM V hT).continuous.norm).pow 2)).add
      (continuous_const.mul (((normalTraceRightCLM V hT).continuous.norm).pow 2))
  have hrhs_cont : Continuous rhs := by
    have hc_end : Continuous (fun U : StateSpace V ↦
        2 * (⟪rellichMulCLM V (waveGroup V T U).disp, (waveGroup V T U).vel⟫_ℝ -
          ⟪rellichMulCLM V U.disp, U.vel⟫_ℝ)) := by
      have hf1 : Continuous (fun U : StateSpace V ↦ rellichMulCLM V (waveGroup V T U).disp) :=
        ((rellichMulCLM V).continuous.comp ((StateSpace.dispL V).continuous.comp
          (waveGroup V T).continuous)).congr fun U ↦ by simp [StateSpace.dispL_apply]
      have hg1 : Continuous (fun U : StateSpace V ↦ (waveGroup V T U).vel) :=
        ((StateSpace.velL V).continuous.comp (waveGroup V T).continuous).congr fun U ↦ by
          simp [StateSpace.velL_apply]
      have hf2 : Continuous (fun U : StateSpace V ↦ rellichMulCLM V U.disp) :=
        ((rellichMulCLM V).continuous.comp (StateSpace.dispL V).continuous).congr fun U ↦ by
          simp [StateSpace.dispL_apply]
      have hg2 : Continuous (fun U : StateSpace V ↦ U.vel) :=
        (StateSpace.velL V).continuous.congr fun U ↦ by simp [StateSpace.velL_apply]
      refine continuous_iff_continuousAt.2 fun U ↦ ?_
      exact continuousAt_const.mul
        (((hf1.tendsto U).inner (hg1.tendsto U)).sub ((hf2.tendsto U).inner (hg2.tendsto U)))
    let K : ℝ := 1 + max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)
    have hK_ge1 : 1 ≤ K := by
      dsimp only [K]
      linarith [mul_pos (zero_lt_one.trans_le W.one_le_kappa1) W.mu1_pos,
        le_max_left (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)]
    have hc_int : Continuous (fun U : StateSpace V ↦
        ∫ t in (0 : ℝ)..T, (‖(waveGroup V t U).vel‖ ^ 2 +
          rellichWeightedQuad V (waveGroup V t U).disp)) := by
      have hf_c : Continuous (fun U : StateSpace V ↦
          ‖U.vel‖ ^ 2 + rellichWeightedQuad V U.disp) :=
        ((((StateSpace.velL V).continuous.norm).pow 2).add
          ((continuous_rellichWeightedQuad V).comp (StateSpace.dispL V).continuous)).congr
          fun U ↦ by simp [StateSpace.velL_apply, StateSpace.dispL_apply]
      refine continuous_bochner_orbit_integral V hf_c (C := K) (fun U ↦ ?_)
      have hq : |rellichWeightedQuad V U.disp| ≤ K * ‖U.disp‖ ^ 2 := by
        rw [rellichWeightedQuad_eq_integral, V1a0Energy.norm_sq_eq_integral]
        have hint_w : IntegrableOn (fun x ↦ W.a x * (U.disp.jet.deriv x) ^ 2) D.omega := by
          rw [← integrable_weightedMeasure_iff]
          exact (Lp.memLp U.disp.jet.deriv).integrable_sq.congr
            (Eventually.of_forall fun _ ↦ by simp)
        calc
          |∫ x in D.omega, rellichWeightQ D W x * (W.a x * (U.disp.jet.deriv x) ^ 2)|
              ≤ ∫ x in D.omega, |rellichWeightQ D W x * (W.a x * (U.disp.jet.deriv x) ^ 2)| := by
                have hni := norm_integral_le_integral_norm
                  (μ := volume.restrict D.omega)
                  (fun x ↦ rellichWeightQ D W x * (W.a x * (U.disp.jet.deriv x) ^ 2))
                simpa only [Real.norm_eq_abs] using hni
          _ ≤ ∫ x in D.omega, K * (W.a x * (U.disp.jet.deriv x) ^ 2) := by
                refine integral_mono_ae ?_ (hint_w.const_mul K) ?_
                · exact integrableOn_abs_rellichWeightQ_mul_deriv_sq U.disp.jet
                · filter_upwards [ae_restrict_mem measurableSet_Ioo,
                    ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx hx1
                  have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
                  rw [abs_mul, abs_of_nonneg (mul_nonneg ha_nn (sq_nonneg _))]
                  exact mul_le_mul_of_nonneg_right (abs_rellichWeightQ_le (W := W) ⟨hx, hx1⟩)
                    (mul_nonneg ha_nn (sq_nonneg _))
          _ = K * ∫ x in D.omega, W.a x * (U.disp.jet.deriv x) ^ 2 := integral_const_mul _ _
      have htri := abs_add_le (‖U.vel‖ ^ 2) (rellichWeightedQuad V U.disp)
      rw [abs_of_nonneg (sq_nonneg ‖U.vel‖)] at htri
      rw [StateSpace.norm_sq_eq]
      nlinarith [sq_nonneg ‖U.vel‖]
    exact hc_end.add hc_int
  have hclosed : IsClosed { U : StateSpace V | lhs U = rhs U } := isClosed_eq hlhs_cont hrhs_cont
  refine closure_minimal (fun U hU ↦ ?_) hclosed (dense_waveDomain V U₀)
  let Ud : (waveOperator V).domain := ⟨U, hU⟩
  have hcl := rellich_identity_classical V hT.le Ud
  dsimp only at hcl
  have haeL := normalTraceLeftCLM_ae_of_domain V hT Ud
  have haeR := normalTraceRightCLM_ae_of_domain V hT Ud
  dsimp only at haeL haeR
  have hintL : ∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U t) ^ 2 =
      ∫ t in Ioo 0 T, (domainTraceLeft V ⟨waveGroup V t U,
        (isClassicalSolution_waveGroup V Ud).1 t⟩) ^ 2 :=
    integral_congr_ae (haeL.mono fun _ ht ↦ congrArg (· ^ 2) ht)
  have hintR : ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U t) ^ 2 =
      ∫ t in Ioo 0 T, (domainTraceRight V ⟨waveGroup V t U,
        (isClassicalSolution_waveGroup V Ud).1 t⟩) ^ 2 :=
    integral_congr_ae (haeR.mono fun _ ht ↦ congrArg (· ^ 2) ht)
  change lhs U = rhs U
  dsimp only [lhs, rhs]
  rw [← hLHS_norm U, hintL, hintR]
  exact hcl

/-- `Lemma 3.1` repaired combined hidden-regularity bound (`main.tex:875-879`) for all
`V¹_a`-mild solutions (`U₀ ∈ \mathcal{H}_a`). -/
theorem hidden_regularity_combined {T : ℝ} (hT : 0 < T) (U₀ : StateSpace V) :
    (1 - D.c) * W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) +
      (D.d - 1) * W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) ≤
      hiddenRegularityFactor D W T * waveEnergy U₀ := by
  have hLHS_norm : ∀ U : StateSpace V,
      (1 - D.c) * W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U t) ^ 2) +
        (D.d - 1) * W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U t) ^ 2) =
      (1 - D.c) * W.a D.c * ‖normalTraceLeftCLM V hT U‖ ^ 2 +
        (D.d - 1) * W.a D.d * ‖normalTraceRightCLM V hT U‖ ^ 2 := fun U ↦ by
    have h1 : ∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U t) ^ 2 =
        ‖normalTraceLeftCLM V hT U‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    have h2 : ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U t) ^ 2 =
        ‖normalTraceRightCLM V hT U‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [h1, h2]
  rw [hLHS_norm]
  have hclosed : IsClosed { U : StateSpace V |
      (1 - D.c) * W.a D.c * ‖normalTraceLeftCLM V hT U‖ ^ 2 +
        (D.d - 1) * W.a D.d * ‖normalTraceRightCLM V hT U‖ ^ 2 ≤
      hiddenRegularityFactor D W T * ((1 / 2 : ℝ) * ‖U‖ ^ 2) } :=
    isClosed_le
      ((continuous_const.mul (((normalTraceLeftCLM V hT).continuous.norm).pow 2)).add
        (continuous_const.mul (((normalTraceRightCLM V hT).continuous.norm).pow 2)))
      (continuous_const.mul (continuous_const.mul (continuous_norm.pow 2)))
  rw [waveEnergy_eq_half_norm_sq]
  refine closure_minimal (fun U hU ↦ ?_) hclosed (dense_waveDomain V U₀)
  let Ud : (waveOperator V).domain := ⟨U, hU⟩
  have hcl := hidden_regularity_classical V hT.le Ud
  dsimp only at hcl
  rw [waveEnergy_eq_half_norm_sq] at hcl
  have haeL := normalTraceLeftCLM_ae_of_domain V hT Ud
  have haeR := normalTraceRightCLM_ae_of_domain V hT Ud
  dsimp only at haeL haeR
  rw [Set.mem_ofPred_eq, ← hLHS_norm U,
    integral_congr_ae (haeL.mono fun _ ht ↦ congrArg (· ^ 2) ht),
    integral_congr_ae (haeR.mono fun _ ht ↦ congrArg (· ^ 2) ht)]
  exact hcl

/-- `Lemma 3.1` repaired left trace estimate `(4.1.1)` (`main.tex:876`):
`a(c) ∫_0^T y_x(t, c)² dt ≤ (1 / (1 - c)) [max{4, C_a²} + 2T + 2T max{κ_i μ_i}] E_y(0)`. -/
theorem hidden_regularity_left {T : ℝ} (hT : 0 < T) (U₀ : StateSpace V) :
    W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) ≤
      (1 / (1 - D.c)) * hiddenRegularityFactor D W T * waveEnergy U₀ := by
  have hcomb := hidden_regularity_combined V hT U₀
  have hnonnegR : 0 ≤ (D.d - 1) * W.a D.d *
      (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) :=
    mul_nonneg (mul_nonneg (sub_pos.2 D.one_lt_hd).le
      (W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne').le)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have h1c : 0 < 1 - D.c := sub_pos.2 D.hc_lt_one
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ h1c]
  linarith

/-- `Lemma 3.1` repaired right trace estimate `(4.1.1a)` (`main.tex:878`):
`a(d) ∫_0^T y_x(t, d)² dt ≤ (1 / (d - 1)) [max{4, C_a²} + 2T + 2T max{κ_i μ_i}] E_y(0)`. -/
theorem hidden_regularity_right {T : ℝ} (hT : 0 < T) (U₀ : StateSpace V) :
    W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) ≤
      (1 / (D.d - 1)) * hiddenRegularityFactor D W T * waveEnergy U₀ := by
  have hcomb := hidden_regularity_combined V hT U₀
  have hnonnegL : 0 ≤ (1 - D.c) * W.a D.c *
      (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) :=
    mul_nonneg (mul_nonneg (sub_pos.2 D.hc_lt_one).le
      (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne).le)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have hd1 : 0 < D.d - 1 := sub_pos.2 D.one_lt_hd
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hd1]
  linarith

/-- Equipartition Lemma `(4.1.6)` (`main.tex:946-952`) for all `V¹_a`-mild solutions
(`U₀ ∈ \mathcal{H}_a`). -/
theorem equipartition_identity_mild (T : ℝ) (U₀ : StateSpace V) :
    (∫ t in (0 : ℝ)..T, (‖(waveGroup V t U₀).disp‖ ^ 2 - ‖(waveGroup V t U₀).vel‖ ^ 2)) +
      (⟪V1a0Energy.valueCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ -
        ⟪V1a0Energy.valueCLM V U₀.disp, U₀.vel⟫_ℝ) = 0 := by
  let lhs : StateSpace V → ℝ := fun U ↦
    (∫ t in (0 : ℝ)..T, (‖(waveGroup V t U).disp‖ ^ 2 - ‖(waveGroup V t U).vel‖ ^ 2)) +
      (⟪V1a0Energy.valueCLM V (waveGroup V T U).disp, (waveGroup V T U).vel⟫_ℝ -
        ⟪V1a0Energy.valueCLM V U.disp, U.vel⟫_ℝ)
  change lhs U₀ = 0
  have hlhs_cont : Continuous lhs := by
    have hc_int : Continuous (fun U : StateSpace V ↦
        ∫ t in (0 : ℝ)..T, (‖(waveGroup V t U).disp‖ ^ 2 - ‖(waveGroup V t U).vel‖ ^ 2)) := by
      have hf_c : Continuous (fun U : StateSpace V ↦ ‖U.disp‖ ^ 2 - ‖U.vel‖ ^ 2) :=
        ((((StateSpace.dispL V).continuous.norm).pow 2).sub
          (((StateSpace.velL V).continuous.norm).pow 2)).congr fun U ↦ by
          simp [StateSpace.dispL_apply, StateSpace.velL_apply]
      refine continuous_bochner_orbit_integral V hf_c (C := 1) (fun U ↦ ?_)
      rw [one_mul, StateSpace.norm_sq_eq, abs_le]
      exact ⟨by linarith [sq_nonneg ‖U.disp‖], by linarith [sq_nonneg ‖U.vel‖]⟩
    have hc_end : Continuous (fun U : StateSpace V ↦
        ⟪V1a0Energy.valueCLM V (waveGroup V T U).disp, (waveGroup V T U).vel⟫_ℝ -
          ⟪V1a0Energy.valueCLM V U.disp, U.vel⟫_ℝ) := by
      have hf1 : Continuous (fun U : StateSpace V ↦
          V1a0Energy.valueCLM V (waveGroup V T U).disp) :=
        ((V1a0Energy.valueCLM V).continuous.comp ((StateSpace.dispL V).continuous.comp
          (waveGroup V T).continuous)).congr fun U ↦ by simp [StateSpace.dispL_apply]
      have hg1 : Continuous (fun U : StateSpace V ↦ (waveGroup V T U).vel) :=
        ((StateSpace.velL V).continuous.comp (waveGroup V T).continuous).congr fun U ↦ by
          simp [StateSpace.velL_apply]
      have hf2 : Continuous (fun U : StateSpace V ↦ V1a0Energy.valueCLM V U.disp) :=
        ((V1a0Energy.valueCLM V).continuous.comp (StateSpace.dispL V).continuous).congr fun U ↦ by
          simp [StateSpace.dispL_apply]
      have hg2 : Continuous (fun U : StateSpace V ↦ U.vel) :=
        (StateSpace.velL V).continuous.congr fun U ↦ by simp [StateSpace.velL_apply]
      exact continuous_iff_continuousAt.2 fun U ↦
        ((hf1.tendsto U).inner (hg1.tendsto U)).sub ((hf2.tendsto U).inner (hg2.tendsto U))
    exact (hc_int.add hc_end).congr fun _ ↦ rfl
  have hclosed : IsClosed { U : StateSpace V | lhs U = 0 } := isClosed_eq hlhs_cont continuous_const
  refine closure_minimal (fun U hU ↦ ?_) hclosed (dense_waveDomain V U₀)
  let Ud : (waveOperator V).domain := ⟨U, hU⟩
  let hmem := (isClassicalSolution_waveGroup V Ud).1
  have hderiv_orb := (isClassicalSolution_waveGroup V Ud).2.1
  let φ : ℝ → ℝ := fun t ↦
    ⟪V1a0Energy.valueCLM V (waveGroup V t U).disp, (waveGroup V t U).vel⟫_ℝ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (‖(waveGroup V t U).vel‖ ^ 2 - ‖(waveGroup V t U).disp‖ ^ 2) t := fun t ↦ by
    let Ut : waveDomain V := ⟨waveGroup V t U, hmem t⟩
    have hd_disp :=
      (((V1a0Energy.valueCLM V).comp (StateSpace.dispL V)).hasFDerivAt).comp_hasDerivAt
        t (hderiv_orb t)
    have hd_vel := ((StateSpace.velL V).hasFDerivAt).comp_hasDerivAt t (hderiv_orb t)
    have hd_phi : HasDerivAt φ
        (⟪((V1a0Energy.valueCLM V).comp (StateSpace.dispL V)) (waveGroup V t U),
            (StateSpace.velL V) (waveOperator V ⟨waveGroup V t U, hmem t⟩)⟫_ℝ +
          ⟪((V1a0Energy.valueCLM V).comp (StateSpace.dispL V))
              (waveOperator V ⟨waveGroup V t U, hmem t⟩),
            (StateSpace.velL V) (waveGroup V t U)⟫_ℝ) t := by
      refine (hd_disp.inner ℝ hd_vel).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [φ, Ud, Function.comp_def, ContinuousLinearMap.comp_apply]
      rw [StateSpace.dispL_apply, StateSpace.velL_apply]
    refine hd_phi.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, StateSpace.dispL_apply, StateSpace.velL_apply,
      waveOperator_apply, StateSpace.disp_mk, StateSpace.vel_mk]
    have hv_eq : V1a0Energy.valueCLM V (velLift Ut) = Ut.1.vel := valueCLM_velLift Ut
    have hibp := integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary
      (φ := Ut.1.disp.jet) (y := Ut.1.disp.jet)
      ⟨Ut.1.disp.jet_mem_w1a, Ut.2.1⟩ Ut.1.disp.jet_mem_w1a
    dsimp only at hibp
    rw [← V1a0Energy.toW1a_def, V1a0Energy.traceRight_eq_zero, V1a0Energy.traceLeft_eq_zero,
      mul_zero, mul_zero, sub_self] at hibp
    have hin1 : ⟪V1a0Energy.valueCLM V Ut.1.disp, Ut.2.1.fluxDeriv⟫_ℝ =
        ∫ x in D.omega, Ut.2.1.fluxDeriv x * Ut.1.disp.jet.value x := by
      rw [L2.inner_def, V1a0Energy.valueCLM_apply]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial])
    have hin2 : ‖Ut.1.disp‖ ^ 2 = ∫ x in D.omega, W.a x * (Ut.1.disp.jet.deriv x) ^ 2 :=
      V1a0Energy.norm_sq_eq_integral Ut.1.disp
    have hsq_eq : ∫ x in D.omega, W.a x * (Ut.1.disp.jet.deriv x * Ut.1.disp.jet.deriv x) =
        ∫ x in D.omega, W.a x * (Ut.1.disp.jet.deriv x) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [← sq])
    rw [hsq_eq] at hibp
    have hterm2 : ⟪V1a0Energy.valueCLM V (velLift Ut), Ut.1.vel⟫_ℝ = ‖Ut.1.vel‖ ^ 2 := by
      rw [hv_eq, real_inner_self_eq_norm_sq]
    have hsum : ⟪V1a0Energy.valueCLM V Ut.1.disp, Ut.2.1.fluxDeriv⟫_ℝ +
        ⟪V1a0Energy.valueCLM V (velLift Ut), Ut.1.vel⟫_ℝ =
        ‖Ut.1.vel‖ ^ 2 - ‖Ut.1.disp‖ ^ 2 := by
      linarith [hin1, hin2, hibp, hterm2]
    exact hsum
  have hf_cont : Continuous (fun t : ℝ ↦
      ‖(waveGroup V t U).vel‖ ^ 2 - ‖(waveGroup V t U).disp‖ ^ 2) := by
    have hcont_U := (waveGroup V).continuous_orbit U
    exact (((((StateSpace.velL V).continuous.comp hcont_U).norm).pow 2).sub
      ((((StateSpace.dispL V).continuous.comp hcont_U).norm).pow 2)).congr fun t ↦ by
      simp [StateSpace.velL_apply, StateSpace.dispL_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ ↦ hφ_deriv t) (hf_cont.intervalIntegrable 0 T)
  have hneg : ∫ t in (0 : ℝ)..T, (‖(waveGroup V t U).disp‖ ^ 2 - ‖(waveGroup V t U).vel‖ ^ 2) =
      -∫ t in (0 : ℝ)..T, (‖(waveGroup V t U).vel‖ ^ 2 - ‖(waveGroup V t U).disp‖ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hφ0 : φ 0 = ⟪V1a0Energy.valueCLM V U.disp, U.vel⟫_ℝ := by
    dsimp only [φ]; rw [(waveGroup V).map_zero_apply]
  dsimp only [Set.mem_ofPred_eq, lhs]
  linarith

end Lemma31AndEquipartition

/-! ### Boundary observability `(3.1)`, `Theorem 4.1.1`, `C_T`, and critical time `T_a` `(4.17)` -/

section BoundaryObservability

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Predicate that `C : ℝ` is a `V¹_a`-observability constant in time `T > 0` (`(3.1)`,
`main.tex:864-867`). -/
@[expose] def IsObservabilityConstant {T : ℝ} (hT : 0 < T) (C : ℝ) : Prop :=
  ∀ U₀ : StateSpace V,
    C * waveEnergy U₀ ≤
      (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) +
        ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2

/-- Boundary `V¹_a`-observability of `(2.5.a)`–`(2.5.d)` in time `T > 0` (`main.tex:861-866`). -/
@[expose] def IsBoundaryObservable {T : ℝ} (hT : 0 < T) : Prop :=
  ∃ C > 0, IsObservabilityConstant V hT C

/-- Supremum `C_T` of all `V¹_a`-observability constants in time `T > 0` (`main.tex:868`). -/
def observabilityConstSup {T : ℝ} (hT : 0 < T) : ℝ :=
  sSup { C : ℝ | IsObservabilityConstant V hT C }

/-- Outer log-derivative monotonicity conditions `(4.0.1)` and `(4.0.2)` (`main.tex:977-980`):
`(d/dx) ln a(x) ≥ (d/dx) ln (1 - x)^(μ_{1,a}) = -μ_{1,a} / (1 - x)` on `[c, x₁*]` and
`(d/dx) ln a(x) ≤ (d/dx) ln (x - 1)^(μ_{2,a}) = μ_{2,a} / (x - 1)` on `[x₂*, d]`. -/
@[expose] def HasOuterLogDerivBounds (W : DegenerateWeight D) : Prop :=
  (∀ x ∈ Icc D.c W.x1Star, -W.mu1 / (1 - x) ≤ weightDeriv D W.a x / W.a x) ∧
    (∀ x ∈ Icc W.x2Star D.d, weightDeriv D W.a x / W.a x ≤ W.mu2 / (x - 1))

lemma neg_sub_one_mul_weightDeriv_ge_of_outerLogDeriv (hlog : HasOuterLogDerivBounds W)
    {x : ℝ} (hx : x ∈ D.omega0) :
    -max W.mu1 W.mu2 ≤ -(x - 1) * weightDeriv D W.a x / W.a x := by
  rcases lt_or_gt_of_ne hx.2 with hlt | hgt
  · rcases le_or_gt x W.x1Star with hx1 | hx1
    · have h1 := hlog.1 x ⟨hx.1.1.le, hx1⟩
      have h1x : 0 < 1 - x := sub_pos.2 hlt
      have hmul := mul_le_mul_of_nonneg_left h1 h1x.le
      have hsimpL : (1 - x) * (-W.mu1 / (1 - x)) = -W.mu1 := by field_simp [h1x.ne']
      have hsimpR : (1 - x) * (weightDeriv D W.a x / W.a x) =
          -(x - 1) * weightDeriv D W.a x / W.a x := by ring
      rw [hsimpL, hsimpR] at hmul
      linarith [le_max_left W.mu1 W.mu2]
    · have hrat := W.leftWeightRatio_le_mu1 ⟨hx1.le, hlt⟩
      rw [leftWeightRatio_def] at hrat
      have ha_pos : 0 < W.a x := W.a_pos_omega0 hx
      have h1x : 0 < 1 - x := sub_pos.2 hlt
      have hle_abs : -(1 - x) * |weightDeriv D W.a x| / W.a x ≤
          (1 - x) * weightDeriv D W.a x / W.a x := by
        refine div_le_div_of_nonneg_right ?_ ha_pos.le
        have := neg_abs_le (weightDeriv D W.a x)
        nlinarith
      have h1 : -W.mu1 ≤ (1 - x) * weightDeriv D W.a x / W.a x := by
        have hneg : -((1 - x) * |weightDeriv D W.a x| / W.a x) =
            -(1 - x) * |weightDeriv D W.a x| / W.a x := by ring
        linarith
      have heq : -(x - 1) * weightDeriv D W.a x / W.a x =
          (1 - x) * weightDeriv D W.a x / W.a x := by ring
      rw [heq]
      linarith [le_max_left W.mu1 W.mu2]
  · rcases lt_or_ge x W.x2Star with hx2 | hx2
    · have hrat := W.rightWeightRatio_le_mu2 ⟨hgt, hx2.le⟩
      have ha_pos : 0 < W.a x := W.a_pos_omega0 hx
      have hx1 : 0 < x - 1 := sub_pos.2 hgt
      have hle_abs : -(x - 1) * |weightDeriv D W.a x| / W.a x ≤
          -(x - 1) * weightDeriv D W.a x / W.a x := by
        refine div_le_div_of_nonneg_right ?_ ha_pos.le
        have := le_abs_self (weightDeriv D W.a x)
        nlinarith
      have hneg : -(rightWeightRatio D W.a x) = -(x - 1) * |weightDeriv D W.a x| / W.a x := by
        rw [rightWeightRatio_def]; ring
      linarith [le_max_right W.mu1 W.mu2]
    · have h2 := hlog.2 x ⟨hx2, hx.1.2.le⟩
      have hx1 : 0 < x - 1 := sub_pos.2 hgt
      have hmul := mul_le_mul_of_nonneg_left h2 hx1.le
      have hsimpR : (x - 1) * (W.mu2 / (x - 1)) = W.mu2 := by field_simp [hx1.ne']
      have hsimpL : (x - 1) * (weightDeriv D W.a x / W.a x) =
          (x - 1) * weightDeriv D W.a x / W.a x := (mul_div_assoc _ _ _).symm
      rw [hsimpL, hsimpR] at hmul
      have hneg : -((x - 1) * weightDeriv D W.a x / W.a x) =
          -(x - 1) * weightDeriv D W.a x / W.a x := by ring
      linarith [le_max_right W.mu1 W.mu2]

/-- `Theorem 4.1.1` (`(4.1.7)`, `main.tex:973-992`): under `(4.0.1)`–`(4.0.2)` and
`μ_{1,a}, μ_{2,a} < 2`, every `V¹_a`-mild solution satisfies the weighted boundary observability
inequality `(4.1.7)` for all `T > 0`. -/
theorem weighted_boundary_observability_estimate
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2) (hlog : HasOuterLogDerivBounds W)
    {T : ℝ} (hT : 0 < T) (U₀ : StateSpace V) :
    ((2 - max W.mu1 W.mu2) * T - max 4 W.friedrichsCSq -
        min W.friedrichsD W.friedrichsC * max W.mu1 W.mu2) * waveEnergy U₀ ≤
      (1 - D.c) * W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) +
        (D.d - 1) * W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) := by
  have hrel := rellich_identity_mild V hT U₀
  have heq := equipartition_identity_mild V T U₀
  let B_a : ℝ := (1 / 2 : ℝ) * max W.mu1 W.mu2
  have hB_pos : 0 < B_a := by
    dsimp only [B_a]
    exact mul_pos (by norm_num) (W.mu1_pos.trans_le (le_max_left _ _))
  -- Lower bound on `I₁` (`main.tex:1021`)
  have hI1 : -max 4 W.friedrichsCSq * waveEnergy U₀ ≤
      2 * (⟪rellichMulCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ -
        ⟪rellichMulCLM V U₀.disp, U₀.vel⟫_ℝ) := by
    have hT_bd := abs_inner_rellichMulCLM_vel_le (waveGroup V T U₀)
    rw [waveEnergy_waveGroup_eq V U₀ T] at hT_bd
    have h0_bd := abs_inner_rellichMulCLM_vel_le U₀
    have h1 := neg_le_abs ⟪rellichMulCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ
    have h2 := le_abs_self ⟪rellichMulCLM V U₀.disp, U₀.vel⟫_ℝ
    linarith
  -- Lower bound on `I₂` via Friedrichs's inequality `Th 2.0.1` (`main.tex:1024-1032`)
  let P_a : ℝ := min W.friedrichsD W.friedrichsC
  have hP_pos : 0 < P_a := lt_min (W.friedrichsD_pos hμ1)
    (by rw [W.friedrichsC_def]; exact Real.sqrt_pos.2 W.friedrichsCSq_pos)
  have hpoinc : ∀ U : StateSpace V,
      |⟪V1a0Energy.valueCLM V U.disp, U.vel⟫_ℝ| ≤ P_a * waveEnergy U := fun U ↦ by
    have hcs := abs_real_inner_le_norm (V1a0Energy.valueCLM V U.disp) U.vel
    have hfr := (norm_value_le_min_friedrichs V hμ1 hμ2 U.disp.jet_mem).1
    rw [← V1a0Energy.valueCLM_apply, ← V1a0Energy.norm_eq_norm_deriv] at hfr
    have hmul : ‖V1a0Energy.valueCLM V U.disp‖ * ‖U.vel‖ ≤ (P_a * ‖U.disp‖) * ‖U.vel‖ :=
      mul_le_mul_of_nonneg_right hfr (norm_nonneg _)
    have hamgm : (P_a * ‖U.disp‖) * ‖U.vel‖ ≤
        P_a * ((1 / 2 : ℝ) * (‖U.disp‖ ^ 2 + ‖U.vel‖ ^ 2)) := by
      have hsq : 0 ≤ P_a * (‖U.disp‖ - ‖U.vel‖) ^ 2 := mul_nonneg hP_pos.le (sq_nonneg _)
      nlinarith
    rw [waveEnergy_eq_half_norm_sq, StateSpace.norm_sq_eq]
    linarith
  have hI2 : -(P_a * max W.mu1 W.mu2) * waveEnergy U₀ ≤
      B_a * (⟪V1a0Energy.valueCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ -
        ⟪V1a0Energy.valueCLM V U₀.disp, U₀.vel⟫_ℝ) := by
    have hT_bd := hpoinc (waveGroup V T U₀)
    rw [waveEnergy_waveGroup_eq V U₀ T] at hT_bd
    have h0_bd := hpoinc U₀
    have h1 := neg_le_abs ⟪V1a0Energy.valueCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ
    have h2 := le_abs_self ⟪V1a0Energy.valueCLM V U₀.disp, U₀.vel⟫_ℝ
    have hdiff : -2 * (P_a * waveEnergy U₀) ≤
        ⟪V1a0Energy.valueCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ -
          ⟪V1a0Energy.valueCLM V U₀.disp, U₀.vel⟫_ℝ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hB_pos.le
    have hring : B_a * (-2 * (P_a * waveEnergy U₀)) =
        -(P_a * max W.mu1 W.mu2) * waveEnergy U₀ := by dsimp only [B_a]; ring
    rwa [hring] at hmul
  -- Pointwise lower bound on `I₃ + I₄` (`main.tex:1007-1017`)
  have hq_lower : ∀ u : V1a0Energy V,
      (1 + B_a - max W.mu1 W.mu2) * ‖u‖ ^ 2 ≤ B_a * ‖u‖ ^ 2 + rellichWeightedQuad V u := fun u ↦ by
    have hsub : (1 - max W.mu1 W.mu2) * ‖u‖ ^ 2 ≤ rellichWeightedQuad V u := by
      rw [rellichWeightedQuad_eq_integral, V1a0Energy.norm_sq_eq_integral, ← integral_const_mul]
      have hint_w : IntegrableOn (fun x ↦ W.a x * (u.jet.deriv x) ^ 2) D.omega := by
        rw [← integrable_weightedMeasure_iff]
        exact (Lp.memLp u.jet.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
      have hint_q : IntegrableOn (fun x ↦ rellichWeightQ D W x * (W.a x * (u.jet.deriv x) ^ 2))
          D.omega := integrableOn_rellichWeightQ_mul_deriv_sq u.jet
      refine integral_mono_ae (hint_w.const_mul _) hint_q ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx hx1
      have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
      have hge := neg_sub_one_mul_weightDeriv_ge_of_outerLogDeriv hlog ⟨hx, hx1⟩
      have hq_ge : 1 - max W.mu1 W.mu2 ≤ rellichWeightQ D W x := by
        rw [rellichWeightQ_def]
        have : -(x - 1) * weightDeriv D W.a x / W.a x =
            -((x - 1) * weightDeriv D W.a x / W.a x) := by ring
        linarith
      exact mul_le_mul_of_nonneg_right hq_ge (mul_nonneg ha_nn (sq_nonneg _))
    linarith
  have hI34 : ((2 - max W.mu1 W.mu2) * T) * waveEnergy U₀ ≤
      (∫ t in (0 : ℝ)..T, (‖(waveGroup V t U₀).vel‖ ^ 2 +
        rellichWeightedQuad V (waveGroup V t U₀).disp)) +
      B_a * ∫ t in (0 : ℝ)..T, (‖(waveGroup V t U₀).disp‖ ^ 2 - ‖(waveGroup V t U₀).vel‖ ^ 2) := by
    have hcont_U := (waveGroup V).continuous_orbit U₀
    have hc1 : Continuous (fun t : ℝ ↦ ‖(waveGroup V t U₀).vel‖ ^ 2 +
        rellichWeightedQuad V (waveGroup V t U₀).disp) :=
      (((((StateSpace.velL V).continuous.comp hcont_U).norm).pow 2).add
        ((continuous_rellichWeightedQuad V).comp
          ((StateSpace.dispL V).continuous.comp hcont_U))).congr fun t ↦ by
        simp [StateSpace.velL_apply, StateSpace.dispL_apply]
    have hc2 : Continuous (fun t : ℝ ↦ ‖(waveGroup V t U₀).disp‖ ^ 2 -
        ‖(waveGroup V t U₀).vel‖ ^ 2) :=
      (((((StateSpace.dispL V).continuous.comp hcont_U).norm).pow 2).sub
        ((((StateSpace.velL V).continuous.comp hcont_U).norm).pow 2)).congr fun t ↦ by
        simp [StateSpace.dispL_apply, StateSpace.velL_apply]
    have hc2B : Continuous (fun t : ℝ ↦ B_a * (‖(waveGroup V t U₀).disp‖ ^ 2 -
        ‖(waveGroup V t U₀).vel‖ ^ 2)) :=
      (continuous_const.mul hc2).congr fun _ ↦ rfl
    have hc12 : Continuous (fun t : ℝ ↦
        (‖(waveGroup V t U₀).vel‖ ^ 2 + rellichWeightedQuad V (waveGroup V t U₀).disp) +
          B_a * (‖(waveGroup V t U₀).disp‖ ^ 2 - ‖(waveGroup V t U₀).vel‖ ^ 2)) :=
      (hc1.add hc2B).congr fun _ ↦ rfl
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 T)
        (hc2B.intervalIntegrable 0 T)]
    have hpt : ∀ t : ℝ, (2 - max W.mu1 W.mu2) * waveEnergy U₀ ≤
        (‖(waveGroup V t U₀).vel‖ ^ 2 + rellichWeightedQuad V (waveGroup V t U₀).disp) +
          B_a * (‖(waveGroup V t U₀).disp‖ ^ 2 - ‖(waveGroup V t U₀).vel‖ ^ 2) := fun t ↦ by
      have hql := hq_lower (waveGroup V t U₀).disp
      have hen := waveEnergy_waveGroup_eq V U₀ t
      rw [waveEnergy_eq_half_norm_sq, StateSpace.norm_sq_eq] at hen
      have hcoef : 1 + B_a - max W.mu1 W.mu2 = 1 - B_a := by dsimp only [B_a]; ring
      rw [hcoef] at hql
      have htwo : 2 - max W.mu1 W.mu2 = 2 * (1 - B_a) := by dsimp only [B_a]; ring
      rw [htwo, ← hen]
      linarith
    have hmono := intervalIntegral.integral_mono_on hT.le
      (continuous_const.intervalIntegrable (μ := volume) 0 T)
      (hc12.intervalIntegrable 0 T) fun t _ ↦ hpt t
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  have heq_mul : B_a * ((∫ t in (0 : ℝ)..T,
        (‖(waveGroup V t U₀).disp‖ ^ 2 - ‖(waveGroup V t U₀).vel‖ ^ 2)) +
      (⟪V1a0Energy.valueCLM V (waveGroup V T U₀).disp, (waveGroup V T U₀).vel⟫_ℝ -
        ⟪V1a0Energy.valueCLM V U₀.disp, U₀.vel⟫_ℝ)) = 0 := by
    rw [heq, mul_zero]
  rw [hrel]
  dsimp only [P_a] at hI2
  linarith

/-- Explicit observability constant lower bound derived from `Theorem 4.1.1`
(`main.tex:1039-1043`). -/
def explicitObservabilityConst (W : DegenerateWeight D) (T : ℝ) : ℝ :=
  (1 / max ((1 - D.c) * W.a D.c) ((D.d - 1) * W.a D.d)) *
    ((2 - max W.mu1 W.mu2) * T - max 4 W.friedrichsCSq -
      min W.friedrichsD W.friedrichsC * max W.mu1 W.mu2)

lemma explicitObservabilityConst_def (W : DegenerateWeight D) (T : ℝ) :
    explicitObservabilityConst W T =
      (1 / max ((1 - D.c) * W.a D.c) ((D.d - 1) * W.a D.d)) *
        ((2 - max W.mu1 W.mu2) * T - max 4 W.friedrichsCSq -
          min W.friedrichsD W.friedrichsC * max W.mu1 W.mu2) := by rfl

/-- Critical observability time `T_a` (`(4.17)`, `main.tex:1048-1050`):
`T_a = (max{4, C_a²} + min{D_a, C_a} max{μ_{1,a}, μ_{2,a}}) / (2 - max{μ_{1,a}, μ_{2,a}})`. -/
def criticalObservabilityTime (W : DegenerateWeight D) : ℝ :=
  (max 4 W.friedrichsCSq + min W.friedrichsD W.friedrichsC * max W.mu1 W.mu2) /
    (2 - max W.mu1 W.mu2)

lemma criticalObservabilityTime_def (W : DegenerateWeight D) :
    criticalObservabilityTime W =
      (max 4 W.friedrichsCSq + min W.friedrichsD W.friedrichsC * max W.mu1 W.mu2) /
        (2 - max W.mu1 W.mu2) := by rfl

lemma criticalObservabilityTime_pos (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2) :
    0 < criticalObservabilityTime W := by
  dsimp only [criticalObservabilityTime]
  have hden : 0 < 2 - max W.mu1 W.mu2 := sub_pos.2 (max_lt hμ1 hμ2)
  have h4 : (4 : ℝ) ≤ max 4 W.friedrichsCSq := le_max_left _ _
  have hmin : 0 < min W.friedrichsD W.friedrichsC :=
    lt_min (W.friedrichsD_pos hμ1)
      (by rw [W.friedrichsC_def]; exact Real.sqrt_pos.2 W.friedrichsCSq_pos)
  have hmu : 0 < max W.mu1 W.mu2 := W.mu1_pos.trans_le (le_max_left _ _)
  exact div_pos (by nlinarith) hden

lemma explicitObservabilityConst_pos_of_gt (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2)
    {T : ℝ} (hT_gt : criticalObservabilityTime W < T) :
    0 < explicitObservabilityConst W T := by
  dsimp only [explicitObservabilityConst, criticalObservabilityTime] at *
  have hden : 0 < 2 - max W.mu1 W.mu2 := sub_pos.2 (max_lt hμ1 hμ2)
  rw [div_lt_iff₀ hden, mul_comm T] at hT_gt
  have hm_pos : 0 < max ((1 - D.c) * W.a D.c) ((D.d - 1) * W.a D.d) :=
    (mul_pos (sub_pos.2 D.hc_lt_one)
      (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne)).trans_le (le_max_left _ _)
  exact mul_pos (one_div_pos.2 hm_pos) (by linarith)

/-- `explicitObservabilityConst W T` satisfies the boundary observability inequality `(3.1)` for
every `T > 0` (`main.tex:1037-1044`). -/
theorem isObservabilityConstant_explicitObservabilityConst
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2) (hlog : HasOuterLogDerivBounds W)
    {T : ℝ} (hT : 0 < T) :
    IsObservabilityConstant V hT (explicitObservabilityConst W T) := by
  intro U₀
  have hw := weighted_boundary_observability_estimate V hμ1 hμ2 hlog hT U₀
  let M_bd : ℝ := max ((1 - D.c) * W.a D.c) ((D.d - 1) * W.a D.d)
  have hM_pos : 0 < M_bd :=
    (mul_pos (sub_pos.2 D.hc_lt_one)
      (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne)).trans_le (le_max_left _ _)
  have hupper : (1 - D.c) * W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) +
      (D.d - 1) * W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) ≤
      M_bd * ((∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) +
        ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  dsimp only [explicitObservabilityConst]
  change (1 / M_bd) * _ * waveEnergy U₀ ≤ _
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hM_pos, mul_comm _ M_bd]
  exact hw.trans hupper

/-- Whenever `T > T_a`, the degenerate wave system `(2.5.a)`–`(2.5.d)` is boundary
`V¹_a`-observable (`main.tex:1046-1050`), and `explicitObservabilityConst W T ≤ C_T`. -/
theorem isBoundaryObservable_of_gt_criticalTime
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2) (hlog : HasOuterLogDerivBounds W)
    {T : ℝ} (hT_gt : criticalObservabilityTime W < T) :
    let hT : 0 < T := (criticalObservabilityTime_pos hμ1 hμ2).trans hT_gt
    IsBoundaryObservable V hT ∧
      explicitObservabilityConst W T ≤ observabilityConstSup V hT := by
  dsimp only
  let hT : 0 < T := (criticalObservabilityTime_pos hμ1 hμ2).trans hT_gt
  have hpos := explicitObservabilityConst_pos_of_gt hμ1 hμ2 hT_gt
  have his := isObservabilityConstant_explicitObservabilityConst V hμ1 hμ2 hlog hT
  refine ⟨⟨explicitObservabilityConst W T, hpos, his⟩, ?_⟩
  -- Upper bound on `{ C | IsObservabilityConstant V hT C }` using a nonzero state `U₀ ≠ 0`
  obtain ⟨φ, hφ_ne⟩ : ∃ φ : 𝓓(D.omegaOpens, ℝ),
      WeightedH1Jet.ofW1pL D W (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ) ≠ 0 := by
    by_contra! hall
    have : IsFiniteMeasure (volume.restrict (D.omegaOpens : Set ℝ)) :=
      isFiniteMeasure_restrict_omega D
    have hd := W1p0.denseRange_valueL_two (mu := volume) (Omega := D.omegaOpens)
    have hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (D.omegaOpens : Set ℝ)) :=
      MemLp.of_bound aestronglyMeasurable_const 1 (Eventually.of_forall fun _ ↦ by simp)
    let one_lp : Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ)) := hmem_one.toLp _
    have hnorm_one : 0 < ‖one_lp‖ := by
      have hsq : ‖one_lp‖ ^ 2 = D.d - D.c := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hae : (fun x ↦ ‖(one_lp : ℝ → ℝ) x‖ ^ 2) =ᵐ[volume.restrict D.omega] fun _ ↦ (1 : ℝ) :=
          hmem_one.coeFn_toLp.mono fun _ hx ↦ by dsimp only [one_lp]; rw [hx]; norm_num
        change ∫ x in D.omega, _ = _
        rw [integral_congr_ae hae, setIntegral_const, SpatialDomain.omega_def,
          Real.volume_real_Ioo_of_le D.c_le_d, smul_eq_mul, mul_one]
      nlinarith [norm_nonneg one_lp, D.c_lt_d]
    have hsub0 : ∀ u0 : W1p0 volume D.omegaOpens 2, W1p0.valueL u0 = 0 := by
      intro u0
      have hclosed : IsClosed { w : W1p volume D.omegaOpens 2 | W1p.value w = 0 } :=
        isClosed_eq
          ((W1p.valueL (mu := volume) (Omega := D.omegaOpens) (p := 2)).continuous.congr
            fun w ↦ W1p.valueL_apply w)
          continuous_const
      have hmem0 := w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ by
        have h := congrArg WeightedH1Jet.value (hall ψ)
        have h0v : (0 : WeightedH1Jet D W).value = 0 :=
          (WeightedH1Jet.valueL_apply _).symm.trans (map_zero _)
        rw [WeightedH1Jet.ofW1pL_value, h0v] at h
        exact h) u0.2
      rw [W1p0.valueL_apply]
      exact hmem0
    obtain ⟨f, ⟨u0, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 (hd one_lp) (‖one_lp‖ / 2)
      (half_pos hnorm_one)
    rw [hsub0 u0, dist_zero_right] at hdist
    linarith
  let jφ := WeightedH1Jet.ofW1pL D W (W1p.ofTestFunctionₗ volume D.omegaOpens 2 φ)
  have hjφ_mem : jφ ∈ V.submodule := by
    dsimp only [jφ]
    rw [← ofTestFunctionL_eq_ofW1pL]
    exact V.h1a0_le (ofTestFunctionL_mem_h1a0Submodule φ)
  let uφ : V1a0Energy V := ⟨⟨jφ, hjφ_mem⟩⟩
  have huφ_ne : uφ ≠ 0 := fun h0 ↦ by
    have hj := congrArg V1a0Energy.jet h0
    rw [V1a0Energy.jet_zero, V1a0Energy.jet_def] at hj
    dsimp only [uφ, jφ] at hj
    exact hφ_ne hj
  let U_nz : StateSpace V := StateSpace.mk uφ 0
  have hE_pos : 0 < waveEnergy U_nz := by
    rw [waveEnergy_eq_half_norm_sq, StateSpace.norm_sq_eq, StateSpace.disp_mk, StateSpace.vel_mk,
      norm_zero]
    have hpos : 0 < ‖uφ‖ := norm_pos_iff.2 huφ_ne
    nlinarith
  have hbdd : BddAbove { C : ℝ | IsObservabilityConstant V hT C } := by
    refine ⟨((∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U_nz t) ^ 2) +
        ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U_nz t) ^ 2) / waveEnergy U_nz, ?_⟩
    intro C hC
    exact (le_div_iff₀ hE_pos).2 (hC U_nz)
  exact le_csSup hbdd his

end BoundaryObservability

end Papers.arxiv_2103_08260
