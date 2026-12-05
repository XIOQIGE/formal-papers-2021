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

public import Papers.arxiv_2103_08260.ObservabilityExamples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharpness of `Lemma 3.1` and Disproof of Literal `max{1, C_a²}` (`(4.1.1)` and `(4.1.1a)`)

This module constructs an explicit closed-form Darboux–Liouville reflected wave pulse for
`a(x) = 4 |x - 1|^(4/3)` on `Ω = (0, 2)` (`C_a² = 1`, `max{1, C_a²} = 1`), refuting the literal
`max{1, C_a²}` factor in both `(4.1.1)` (`main.tex:876`) and `(4.1.1a)` (`main.tex:878`) for every
intermediate space `V¹_{a,0}(Ω)` and confirming that the repaired factor `max{4, C_a²}` proved in
`Observability.lean` (matching `(4.1.5.1)` and `Theorem 4.1.1`) is sharp.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Counterexample to literal `max{1, C_a²}` in `Lemma 3.1` (`(4.1.1)` and `(4.1.1a)`) -/

section Lemma31Counterexample

private lemma ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by simp [hc]

private lemma ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := by simp [hc]

private lemma dite_pos {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α}
    (hc : c) : (if h : c then a h else b h) = a hc := by simp [hc]

/-- Generic classical-wave evaluator: any `C¹`-in-space wave field `(u, v)` on `(c, d)` with
vanishing endpoint values, flux `flux(t, x) = a(x) u_x(t, x)` satisfying `(flux_x)(t, x) = w(t, x)`,
and uniform quadratic time-Taylor remainders on an open interval `J ⊇ [0, T]` coincides with
`waveGroup V t (U 0)` on `[0, T]` and has explicit boundary traces and initial energy. -/
private lemma classicalWave_traces_and_energy
    {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)
    {t₁ t₂ T : ℝ} (ht₁ : t₁ < 0) (hT : 0 < T) (ht₂ : T < t₂)
    (u u_x v v_x w flux : ℝ → ℝ → ℝ) {K : ℝ} (_hK : 0 ≤ K)
    (hu_bd : ∀ t ∈ Ioo t₁ t₂, u t D.c = 0 ∧ u t D.d = 0)
    (hv_bd : ∀ t ∈ Ioo t₁ t₂, v t D.c = 0 ∧ v t D.d = 0)
    (hu_der : ∀ t ∈ Ioo t₁ t₂, ∀ x : ℝ, HasDerivAt (u t) (u_x t x) x)
    (hux_cont : ∀ t ∈ Ioo t₁ t₂, Continuous (u_x t))
    (hv_der : ∀ t ∈ Ioo t₁ t₂, ∀ x : ℝ, HasDerivAt (v t) (v_x t x) x)
    (hvx_cont : ∀ t ∈ Ioo t₁ t₂, Continuous (v_x t))
    (hw_cont : ∀ t ∈ Ioo t₁ t₂, Continuous (w t))
    (hflux_eq : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ D.omega, flux t x = W.a x * u_x t x)
    (hflux_der : ∀ t ∈ Ioo t₁ t₂, ∀ x : ℝ, HasDerivAt (flux t) (w t x) x)
    (htaylor_ux : ∀ t ∈ Ioo t₁ t₂, ∀ h : ℝ, t + h ∈ Ioo t₁ t₂ → ∀ x ∈ D.omega,
      |u_x (t + h) x - u_x t x - h * v_x t x| ≤ K * h ^ 2)
    (htaylor_v : ∀ t ∈ Ioo t₁ t₂, ∀ h : ℝ, t + h ∈ Ioo t₁ t₂ → ∀ x ∈ D.omega,
      |v (t + h) x - v t x - h * w t x| ≤ K * h ^ 2) :
    ∃ U₀ : StateSpace V,
      waveEnergy U₀ = (1 / 2 : ℝ) * ((∫ x in D.omega, (v 0 x) ^ 2) +
        ∫ x in D.omega, W.a x * (u_x 0 x) ^ 2) ∧
      (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) =
        (∫ t in Ioo 0 T, (flux t D.c / W.a D.c) ^ 2) ∧
      (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) =
        (∫ t in Ioo 0 T, (flux t D.d / W.a D.d) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  -- Helper packaging any `C¹` function `f` on `ℝ` with `f c = 0, f d = 0` into `V1a0Energy V`
  have mkEnergy : ∀ (f f' : ℝ → ℝ), f D.c = 0 → f D.d = 0 →
      (∀ x : ℝ, HasDerivAt f (f' x) x) → Continuous f' →
      ∃ e : V1a0Energy V,
        (e.jet.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] f ∧
        (e.jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] f' := by
    intro f f' hfc hfd hf_der hf'_cont
    have hf_ac : AbsolutelyContinuousOnInterval f D.c D.d := by
      have hac := ((hf'_cont.intervalIntegrable D.c D.d)
        |>.absolutelyContinuousOnInterval_intervalIntegral'
          (by rw [uIcc_of_le D.c_le_d]; exact left_mem_Icc.2 D.c_le_d)).add
        ((LipschitzWith.const (f D.c)).lipschitzOnWith.absolutelyContinuousOnInterval)
      refine hac.congr fun x _ ↦ ?_
      dsimp only [Pi.add_apply]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := D.c) (b := x)
        (fun s _ ↦ hf_der s) (hf'_cont.intervalIntegrable D.c x)
      linarith
    have hder_eq : deriv f = f' := funext fun x ↦ (hf_der x).deriv
    have hf'_lp : MemLp (deriv f) 2 (volume.restrict (Ioo D.c D.d)) := by
      rw [hder_eq]
      obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨D.c, left_mem_Icc.2 D.c_le_d⟩
        hf'_cont.norm.continuousOn
      exact MemLp.of_bound hf'_cont.aestronglyMeasurable ‖f' x₀‖
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hmax (Ioo_subset_Icc_self hx))
    obtain ⟨fw0, hfv, hfg⟩ := hf_ac.exists_w1p_value_gradient_ae_eq hf'_lp
    let fw : W1p volume D.omegaOpens 2 := fw0
    have hrep_eq : ∀ x : Icc D.c D.d, W1p.intervalRepresentativeL D.c_lt_d fw0 x = f x := by
      have hae_cc : (fun x ↦ W1p.intervalRepresentativeL D.c_lt_d fw0
          (projIcc D.c D.d D.c_le_d x)) =ᵐ[volume.restrict (Icc D.c D.d)] f := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact (W1p.value_ae_eq_intervalRepresentativeL D.c_lt_d fw0).symm.trans hfv
      have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_der x).continuousAt
      have heqOn := Measure.eqOn_Icc_of_ae_eq volume D.c_lt_d.ne hae_cc
        ((W1p.intervalRepresentativeL D.c_lt_d fw0).continuous.comp continuous_projIcc).continuousOn
        hf_cont.continuousOn
      intro x
      simpa only [Function.comp_apply, projIcc_val D.c_le_d x] using heqOn x.2
    have hfw_mem0 : fw ∈ w1p0Submodule volume D.omegaOpens 2 := by
      change fw0 ∈ w1p0Submodule volume ⟨Ioo D.c D.d, isOpen_Ioo⟩ 2
      rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) (by simp) D.c_lt_d]
      rw [W1p.intervalTraceL_apply]
      refine Prod.ext ?_ ?_
      · rw [hrep_eq ⟨D.c, left_mem_Icc.2 D.c_le_d⟩, hfc]; rfl
      · rw [hrep_eq ⟨D.d, right_mem_Icc.2 D.c_le_d⟩, hfd]; rfl
    let jet := WeightedH1Jet.ofW1pL D W fw
    have hjet_mem : jet ∈ V.submodule := V.h1a0_le (ofW1p0L_mem_h1a0Submodule hfw_mem0)
    refine ⟨⟨⟨jet, hjet_mem⟩⟩, ?_, ?_⟩
    · rw [V1a0Energy.jet_def]
      have h1 : jet.value = W1p.value fw := WeightedH1Jet.ofW1pL_value fw
      rw [h1]
      exact hfv
    · rw [V1a0Energy.jet_def]
      refine EventuallyEq.trans
        ((restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
          (WeightedH1Jet.ofW1pL_deriv_ae (D := D) (W := W) fw)) ?_
      exact hfg.trans (Eventually.of_forall fun x ↦ by rw [hder_eq])
  -- Helper packaging a continuous function on `ℝ` into `Lp ℝ 2 (volume.restrict D.omega)`
  have mkLp2 : ∀ g : ℝ → ℝ, Continuous g →
      ∃ g_lp : Lp ℝ 2 (volume.restrict D.omega),
        (g_lp : ℝ → ℝ) =ᵐ[volume.restrict D.omega] g := fun g hg ↦ by
    obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨D.c, left_mem_Icc.2 D.c_le_d⟩
      hg.norm.continuousOn
    have hmem : MemLp g 2 (volume.restrict D.omega) :=
      MemLp.of_bound hg.aestronglyMeasurable ‖g x₀‖
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hmax (Ioo_subset_Icc_self hx))
    exact ⟨hmem.toLp g, hmem.coeFn_toLp⟩
  -- Build state curve `U : ℝ → StateSpace V` on `Ioo t₁ t₂` (`0` outside)
  let h0_mem : (0 : ℝ) ∈ Ioo t₁ t₂ := ⟨ht₁, hT.trans ht₂⟩
  classical
  let uEn : ℝ → V1a0Energy V := fun t ↦
    if ht : t ∈ Ioo t₁ t₂ then
      (mkEnergy (u t) (u_x t) (hu_bd t ht).1 (hu_bd t ht).2 (hu_der t ht) (hux_cont t ht)).choose
    else 0
  let vEn : ℝ → V1a0Energy V := fun t ↦
    if ht : t ∈ Ioo t₁ t₂ then
      (mkEnergy (v t) (v_x t) (hv_bd t ht).1 (hv_bd t ht).2 (hv_der t ht) (hvx_cont t ht)).choose
    else 0
  let wLp : ℝ → Lp ℝ 2 (volume.restrict D.omega) := fun t ↦
    if ht : t ∈ Ioo t₁ t₂ then (mkLp2 (w t) (hw_cont t ht)).choose else 0
  let U : ℝ → StateSpace V := fun t ↦ StateSpace.mk (uEn t) (V1a0Energy.valueCLM V (vEn t))
  have huEn_ae : ∀ t (ht : t ∈ Ioo t₁ t₂),
      ((uEn t).jet.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] u t ∧
      ((uEn t).jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] u_x t := fun t ht ↦ by
    dsimp only [uEn]; rw [dite_pos ht]
    exact (mkEnergy (u t) (u_x t) (hu_bd t ht).1 (hu_bd t ht).2 (hu_der t ht)
      (hux_cont t ht)).choose_spec
  have hvEn_ae : ∀ t (ht : t ∈ Ioo t₁ t₂),
      ((vEn t).jet.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] v t ∧
      ((vEn t).jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] v_x t := fun t ht ↦ by
    dsimp only [vEn]; rw [dite_pos ht]
    exact (mkEnergy (v t) (v_x t) (hv_bd t ht).1 (hv_bd t ht).2 (hv_der t ht)
      (hvx_cont t ht)).choose_spec
  have hwLp_ae : ∀ t (ht : t ∈ Ioo t₁ t₂),
      (wLp t : ℝ → ℝ) =ᵐ[volume.restrict D.omega] w t := fun t ht ↦ by
    dsimp only [wLp]; rw [dite_pos ht]; exact (mkLp2 (w t) (hw_cont t ht)).choose_spec
  -- Flux membership and `waveOperator` formula on `Ioo t₁ t₂`
  have hflux_dom : ∀ t (ht : t ∈ Ioo t₁ t₂),
      ∃ hu_f : HasW12Flux D W (uEn t).jet,
        hu_f.fluxDeriv = wLp t ∧ hu_f.fluxCont D.c = flux t D.c ∧
          hu_f.fluxCont D.d = flux t D.d := fun t ht ↦ by
    have hf_ac : AbsolutelyContinuousOnInterval (flux t) D.c D.d := by
      have hac := (((hw_cont t ht).intervalIntegrable D.c D.d)
        |>.absolutelyContinuousOnInterval_intervalIntegral'
          (by rw [uIcc_of_le D.c_le_d]; exact left_mem_Icc.2 D.c_le_d)).add
        ((LipschitzWith.const (flux t D.c)).lipschitzOnWith.absolutelyContinuousOnInterval)
      refine hac.congr fun x _ ↦ ?_
      dsimp only [Pi.add_apply]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := D.c) (b := x)
        (fun s _ ↦ hflux_der t ht s) ((hw_cont t ht).intervalIntegrable D.c x)
      linarith
    have hder_f : deriv (flux t) = w t := funext fun x ↦ (hflux_der t ht x).deriv
    have hw_mem : MemLp (deriv (flux t)) 2 (volume.restrict (Ioo D.c D.d)) := by
      rw [hder_f]
      obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨D.c, left_mem_Icc.2 D.c_le_d⟩
        (hw_cont t ht).norm.continuousOn
      exact MemLp.of_bound (hw_cont t ht).aestronglyMeasurable ‖w t x₀‖
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hmax (Ioo_subset_Icc_self hx))
    obtain ⟨Fw0, hFv, hFg⟩ := hf_ac.exists_w1p_value_gradient_ae_eq hw_mem
    let Fw : W1p volume D.omegaOpens 2 := Fw0
    have hFw_val : (W1p.value Fw : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
        fun x ↦ W.a x * (uEn t).jet.deriv x := by
      refine hFv.trans ?_
      filter_upwards [(huEn_ae t ht).2, ae_restrict_mem measurableSet_Ioo] with x hux hx
      rw [hux, hflux_eq t ht x hx]
    have hu_f : HasW12Flux D W (uEn t).jet := (hasW12Flux_iff _).2 ⟨Fw, hFw_val⟩
    have hFw_eq : Fw = hu_f.fluxW1p := hu_f.fluxW1p_unique hFw_val
    have hfd_eq : hu_f.fluxDeriv = wLp t := by
      rw [HasW12Flux.fluxDeriv_def, ← hFw_eq]
      apply Lp.ext_iff.2
      filter_upwards [hFg, hwLp_ae t ht] with x hx1 hx2
      change (W1p.gradient Fw0 : ℝ → ℝ) x = (wLp t : ℝ → ℝ) x
      rw [hx1, congrFun hder_f x, hx2]
    have hfc_rep : ∀ x ∈ Icc D.c D.d, hu_f.fluxCont x = flux t x := by
      have hae_cc : hu_f.fluxCont =ᵐ[volume.restrict (Icc D.c D.d)] flux t := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        refine hu_f.fluxCont_ae_eq.trans ?_
        filter_upwards [(huEn_ae t ht).2, ae_restrict_mem measurableSet_Ioo] with s hus hs
        rw [hus, hflux_eq t ht s hs]
      have hf_cont : Continuous (flux t) :=
        continuous_iff_continuousAt.2 fun s ↦ (hflux_der t ht s).continuousAt
      exact Measure.eqOn_Icc_of_ae_eq volume D.c_lt_d.ne hae_cc
        hu_f.continuous_fluxCont.continuousOn hf_cont.continuousOn
    exact ⟨hu_f, hfd_eq, hfc_rep D.c (left_mem_Icc.2 D.c_le_d),
      hfc_rep D.d (right_mem_Icc.2 D.c_le_d)⟩
  have hU_dom : ∀ t ∈ Ioo t₁ t₂, U t ∈ (waveOperator V).domain := fun t ht ↦ by
    rw [waveOperator_domain]
    refine ⟨?_, vEn t, by dsimp only [U]; exact (StateSpace.vel_mk _ _).symm⟩
    dsimp only [U]; rw [StateSpace.disp_mk]
    exact (hflux_dom t ht).choose
  have hwOp_eq : ∀ t (ht : t ∈ Ioo t₁ t₂),
      waveOperator V ⟨U t, hU_dom t ht⟩ = StateSpace.mk (vEn t) (wLp t) := fun t ht ↦ by
    have hvl : velLift ⟨U t, hU_dom t ht⟩ = vEn t :=
      velLift_eq_of_eq ⟨U t, hU_dom t ht⟩ (by dsimp only [U]; rw [StateSpace.vel_mk])
    obtain ⟨hfd, -, -⟩ := (hflux_dom t ht).choose_spec
    have hcongr : (⟨U t, hU_dom t ht⟩ : (waveOperator V).domain).2.1.fluxDeriv = wLp t :=
      (HasW12Flux.fluxDeriv_congr _ (hflux_dom t ht).choose
        (by dsimp only [U]; rw [StateSpace.disp_mk])).trans hfd
    exact (waveOperator_apply V ⟨U t, hU_dom t ht⟩).trans (congrArg₂ StateSpace.mk hvl hcongr)
  -- Time derivative `HasDerivAt U (waveOperator V ⟨U t, hU_dom t ht⟩) t` on `Ioo t₁ t₂`
  obtain ⟨M_a, hMa_pos, hMa_le⟩ := W.exists_upper_bound
  have hU_deriv : ∀ t (ht : t ∈ Ioo t₁ t₂),
      HasDerivAt U (waveOperator V ⟨U t, hU_dom t ht⟩) t := fun t ht ↦ by
    rw [hwOp_eq t ht, hasDerivAt_iff_isLittleO_nhds_zero]
    let C_sq : ℝ := (D.d - D.c) * (M_a + 1) * K ^ 2
    let C : ℝ := Real.sqrt C_sq
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ ↦ h ^ 2) ?_
      (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
    refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
    have hnhds : { h : ℝ | t + h ∈ Ioo t₁ t₂ } ∈ 𝓝 (0 : ℝ) := by
      have hcont_add : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
      rw [ContinuousAt, add_zero] at hcont_add
      exact hcont_add (Ioo_mem_nhds ht.1 ht.2)
    filter_upwards [hnhds] with h hth
    have hsq : ‖U (t + h) - U t - h • StateSpace.mk (vEn t) (wLp t)‖ ^ 2 ≤
        (C * ‖h ^ 2‖) ^ 2 := by
      rw [StateSpace.norm_sq_eq]
      have hd_disp : (U (t + h) - U t - h • StateSpace.mk (vEn t) (wLp t)).disp =
          uEn (t + h) - uEn t - h • vEn t := by
        simp [U]
      have hd_vel : (U (t + h) - U t - h • StateSpace.mk (vEn t) (wLp t)).vel =
          V1a0Energy.valueCLM V (vEn (t + h)) - V1a0Energy.valueCLM V (vEn t) - h • wLp t := by
        simp [U]
      rw [hd_disp, hd_vel, V1a0Energy.norm_sq_eq_integral,
        ← Lp.integral_norm_sq_eq_norm_sq]
      have hae_d : (fun x ↦ ((uEn (t + h) - uEn t - h • vEn t).jet.deriv : ℝ → ℝ) x) =ᵐ[
          volume.restrict D.omega] fun x ↦ u_x (t + h) x - u_x t x - h * v_x t x := by
        have h1 : ((uEn (t + h) - uEn t - h • vEn t).jet.deriv : ℝ → ℝ) =ᵐ[
            volume.restrict D.omega] fun x ↦
            (uEn (t + h)).jet.deriv x - (uEn t).jet.deriv x - h * (vEn t).jet.deriv x := by
          rw [V1a0Energy.jet_sub, V1a0Energy.jet_sub, V1a0Energy.jet_smul,
            WeightedH1Jet.deriv_sub, WeightedH1Jet.deriv_sub, WeightedH1Jet.deriv_smul]
          have hsub1 := (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (Lp.coeFn_sub ((uEn (t + h)).jet.deriv - (uEn t).jet.deriv) (h • (vEn t).jet.deriv))
          have hsub2 := (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (Lp.coeFn_sub (uEn (t + h)).jet.deriv (uEn t).jet.deriv)
          have hsm := (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (Lp.coeFn_smul h (vEn t).jet.deriv)
          filter_upwards [hsub1, hsub2, hsm] with x hx1 hx2 hx3
          dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 ⊢
          rw [hx1, hx2, hx3]
        filter_upwards [h1, (huEn_ae (t + h) hth).2, (huEn_ae t ht).2, (hvEn_ae t ht).2]
          with x hx1 h2 h3 h4
        rw [hx1, h2, h3, h4]
      have hae_v : (fun x ↦ ((V1a0Energy.valueCLM V (vEn (t + h)) -
          V1a0Energy.valueCLM V (vEn t) - h • wLp t : Lp ℝ 2 _) : ℝ → ℝ) x) =ᵐ[
          volume.restrict D.omega] fun x ↦ v (t + h) x - v t x - h * w t x := by
        have h1 := Lp.coeFn_sub (V1a0Energy.valueCLM V (vEn (t + h)) -
          V1a0Energy.valueCLM V (vEn t)) (h • wLp t)
        have h2 := Lp.coeFn_sub (V1a0Energy.valueCLM V (vEn (t + h)))
          (V1a0Energy.valueCLM V (vEn t))
        have h3 := Lp.coeFn_smul h (wLp t)
        filter_upwards [h1, h2, h3, (hvEn_ae (t + h) hth).1, (hvEn_ae t ht).1, hwLp_ae t ht]
          with x hx1 hx2 hx3 hv1 hv2 hw1
        dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 ⊢
        rw [hx1, hx2, hx3, V1a0Energy.valueCLM_apply, V1a0Energy.valueCLM_apply, hv1, hv2, hw1]
      have hint1_le : ∫ x in D.omega,
          W.a x * ((uEn (t + h) - uEn t - h • vEn t).jet.deriv x) ^ 2 ≤
          (D.d - D.c) * M_a * K ^ 2 * h ^ 4 := by
        have hint_lhs : IntegrableOn (fun x ↦
            W.a x * ((uEn (t + h) - uEn t - h • vEn t).jet.deriv x) ^ 2) D.omega := by
          rw [← integrable_weightedMeasure_iff]
          exact (Lp.memLp ((uEn (t + h) - uEn t - h • vEn t).jet.deriv)).integrable_sq.congr
            (Eventually.of_forall fun _ ↦ by simp)
        calc
          ∫ x in D.omega, W.a x * ((uEn (t + h) - uEn t - h • vEn t).jet.deriv x) ^ 2
              ≤ ∫ _ in D.omega, (M_a * K ^ 2 * h ^ 4) := by
                refine integral_mono_ae hint_lhs
                  (integrableOn_const (by
                    rw [SpatialDomain.omega_def, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
                filter_upwards [hae_d, ae_restrict_mem measurableSet_Ioo] with x hxd hx
                have ha_nn := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
                have ha_bd := hMa_le x (Ioo_subset_Icc_self hx)
                have htb := htaylor_ux t ht h hth x hx
                have hsq_t : (u_x (t + h) x - u_x t x - h * v_x t x) ^ 2 ≤ (K * h ^ 2) ^ 2 := by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) htb 2
                rw [hxd]
                calc
                  W.a x * (u_x (t + h) x - u_x t x - h * v_x t x) ^ 2
                      ≤ M_a * (K * h ^ 2) ^ 2 :=
                        mul_le_mul ha_bd hsq_t (sq_nonneg _) hMa_pos.le
                  _ = M_a * K ^ 2 * h ^ 4 := by ring
          _ = (D.d - D.c) * M_a * K ^ 2 * h ^ 4 := by
                rw [setIntegral_const, SpatialDomain.omega_def,
                  Real.volume_real_Ioo_of_le D.c_le_d, smul_eq_mul]
                ring
      have hint2_le : ∫ x in D.omega,
          ‖(V1a0Energy.valueCLM V (vEn (t + h)) - V1a0Energy.valueCLM V (vEn t) -
            h • wLp t : Lp ℝ 2 _) x‖ ^ 2 ≤
          (D.d - D.c) * K ^ 2 * h ^ 4 := by
        calc
          ∫ x in D.omega, ‖(V1a0Energy.valueCLM V (vEn (t + h)) -
              V1a0Energy.valueCLM V (vEn t) - h • wLp t : Lp ℝ 2 _) x‖ ^ 2
              ≤ ∫ _ in D.omega, (K ^ 2 * h ^ 4) := by
                refine integral_mono_ae
                  (Lp.memLp (V1a0Energy.valueCLM V (vEn (t + h)) -
                    V1a0Energy.valueCLM V (vEn t) - h • wLp t)).norm.integrable_sq
                  (integrableOn_const (by
                    rw [SpatialDomain.omega_def, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
                filter_upwards [hae_v, ae_restrict_mem measurableSet_Ioo] with x hxv hx
                have htb := htaylor_v t ht h hth x hx
                have hsq_t : (v (t + h) x - v t x - h * w t x) ^ 2 ≤ (K * h ^ 2) ^ 2 := by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) htb 2
                rw [hxv, Real.norm_eq_abs, sq_abs]
                linarith [show (K * h ^ 2) ^ 2 = K ^ 2 * h ^ 4 by ring]
          _ = (D.d - D.c) * K ^ 2 * h ^ 4 := by
                rw [setIntegral_const, SpatialDomain.omega_def,
                  Real.volume_real_Ioo_of_le D.c_le_d, smul_eq_mul]
                ring
      have hC_sq : (C * ‖h ^ 2‖) ^ 2 = (D.d - D.c) * (M_a + 1) * K ^ 2 * h ^ 4 := by
        dsimp only [C, C_sq]
        have hnn : 0 ≤ (D.d - D.c) * (M_a + 1) * K ^ 2 :=
          mul_nonneg (mul_nonneg (sub_nonneg.2 D.c_le_d) (by linarith)) (sq_nonneg K)
        rw [mul_pow, Real.sq_sqrt hnn, Real.norm_eq_abs, sq_abs]
        ring
      rw [hC_sq]
      linarith
    have hC_nn : 0 ≤ C * ‖h ^ 2‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero hC_nn hsq
  -- Uniqueness on `[0, T]` via skew-symmetry `⟪A Δ, Δ⟫ = 0`
  let U₀ : StateSpace V := U 0
  let U₀_dom : (waveOperator V).domain := ⟨U₀, hU_dom 0 h0_mem⟩
  have hU_eq_group : ∀ t ∈ Icc 0 T, waveGroup V t U₀ = U t := fun t ht ↦ by
    let φ : ℝ → ℝ := fun s ↦ ‖U s - waveGroup V s U₀‖ ^ 2
    have hφ_eq : ∀ s : ℝ, φ s = ⟪U s - waveGroup V s U₀, U s - waveGroup V s U₀⟫_ℝ :=
      fun s ↦ (real_inner_self_eq_norm_sq _).symm
    have hφ_der : ∀ s ∈ Icc 0 t, HasDerivAt φ 0 s := fun s hs ↦ by
      have hs_oo : s ∈ Ioo t₁ t₂ := ⟨ht₁.trans_le hs.1, (hs.2.trans ht.2).trans_lt ht₂⟩
      have hd1 := hU_deriv s hs_oo
      have hd2 := (isClassicalSolution_waveGroup V U₀_dom).2.1 s
      have hd_sub := hd1.sub hd2
      have h_in : HasDerivAt φ
          (⟪U s - waveGroup V s U₀,
              waveOperator V ⟨U s, hU_dom s hs_oo⟩ -
                waveOperator V ⟨waveGroup V s U₀, waveGroup_mem_waveDomain V U₀_dom s⟩⟫_ℝ +
            ⟪waveOperator V ⟨U s, hU_dom s hs_oo⟩ -
                waveOperator V ⟨waveGroup V s U₀, waveGroup_mem_waveDomain V U₀_dom s⟩,
              U s - waveGroup V s U₀⟫_ℝ) s :=
        (hd_sub.inner ℝ hd_sub).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp only [Pi.sub_apply]; exact hφ_eq r)
      refine h_in.congr_deriv ?_
      let D_dom : (waveOperator V).domain :=
        ⟨U s, hU_dom s hs_oo⟩ - ⟨waveGroup V s U₀, waveGroup_mem_waveDomain V U₀_dom s⟩
      have hmap : waveOperator V ⟨U s, hU_dom s hs_oo⟩ -
          waveOperator V ⟨waveGroup V s U₀, waveGroup_mem_waveDomain V U₀_dom s⟩ =
          waveOperator V D_dom := (LinearPMap.map_sub _ _ _).symm
      have hcoe : (D_dom : StateSpace V) = U s - waveGroup V s U₀ := rfl
      rw [real_inner_comm (U s - waveGroup V s U₀), ← two_mul, hmap, ← hcoe,
        real_inner_comm (waveOperator V D_dom : StateSpace V) (D_dom : StateSpace V),
        inner_waveOperator_self V D_dom, mul_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hφ_der s (by rwa [uIcc_of_le ht.1] at hs))
      (continuous_const.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_zero] at hftc
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ, U₀]
      rw [(waveGroup V).map_zero_apply, sub_self, norm_zero, zero_pow two_ne_zero]
    have hφt : ‖U t - waveGroup V t U₀‖ ^ 2 = 0 := by linarith
    have hn0 : ‖U t - waveGroup V t U₀‖ = 0 := eq_zero_of_pow_eq_zero hφt
    exact (sub_eq_zero.1 (norm_eq_zero.1 hn0)).symm
  refine ⟨U₀, ?_, ?_, ?_⟩
  · -- Energy formula at `t = 0`
    dsimp only [U₀, U]
    rw [waveEnergy_def, StateSpace.vel_mk, StateSpace.disp_mk, V1a0Energy.valueCLM_apply]
    have hv0 : ∫ x in D.omega, (((vEn 0).jet.value : ℝ → ℝ) x) ^ 2 =
        ∫ x in D.omega, (v 0 x) ^ 2 :=
      integral_congr_ae ((hvEn_ae 0 h0_mem).1.mono fun _ hx ↦ congrArg (· ^ 2) hx)
    have hu0 : ∫ x in D.omega, W.a x * (((uEn 0).jet.deriv : ℝ → ℝ) x) ^ 2 =
        ∫ x in D.omega, W.a x * (u_x 0 x) ^ 2 :=
      integral_congr_ae ((huEn_ae 0 h0_mem).2.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [hv0, hu0]
  · -- Left trace integral
    have haeL := normalTraceLeftCLM_ae_of_domain V hT U₀_dom
    dsimp only at haeL
    refine integral_congr_ae ((haeL.and (ae_restrict_mem measurableSet_Ioo)).mono ?_)
    rintro t ⟨ht_ae, ht_oo⟩
    have ht_J : t ∈ Ioo t₁ t₂ := ⟨ht₁.trans ht_oo.1, ht_oo.2.trans ht₂⟩
    dsimp only at ht_ae ⊢
    rw [ht_ae, domainTraceLeft_def]
    have hcongr := HasW12Flux.fluxCont_congr
      ((isClassicalSolution_waveGroup V U₀_dom).1 t).1
      (hflux_dom t ht_J).choose
      (by rw [hU_eq_group t (Ioo_subset_Icc_self ht_oo)]; dsimp only [U]; rw [StateSpace.disp_mk])
      D.c
    rw [hcongr, (hflux_dom t ht_J).choose_spec.2.1]
  · -- Right trace integral
    have haeR := normalTraceRightCLM_ae_of_domain V hT U₀_dom
    dsimp only at haeR
    refine integral_congr_ae ((haeR.and (ae_restrict_mem measurableSet_Ioo)).mono ?_)
    rintro t ⟨ht_ae, ht_oo⟩
    have ht_J : t ∈ Ioo t₁ t₂ := ⟨ht₁.trans ht_oo.1, ht_oo.2.trans ht₂⟩
    dsimp only at ht_ae ⊢
    rw [ht_ae, domainTraceRight_def]
    have hcongr := HasW12Flux.fluxCont_congr
      ((isClassicalSolution_waveGroup V U₀_dom).1 t).1
      (hflux_dom t ht_J).choose
      (by rw [hU_eq_group t (Ioo_subset_Icc_self ht_oo)]; dsimp only [U]; rw [StateSpace.disp_mk])
      D.d
    rw [hcongr, (hflux_dom t ht_J).choose_spec.2.2]

-- Polynomial C³ bump `F(s) = s^4 (1/10 - s)^4` on `(0, 1/10)` (`0` outside)
private def bumpQ (s : ℝ) : ℝ := s * (1 / 10 - s)
private def bumpQ1 (s : ℝ) : ℝ := 1 / 10 - 2 * s

private def pulseF (s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) (1 / 10) then (bumpQ s) ^ 4 else 0

private def pulseF1 (s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) (1 / 10) then 4 * (bumpQ s) ^ 3 * bumpQ1 s else 0

private def pulseF2 (s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) (1 / 10) then 12 * (bumpQ s) ^ 2 * (bumpQ1 s) ^ 2 - 8 * (bumpQ s) ^ 3 else 0

private def pulseF3 (s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) (1 / 10) then
    24 * bumpQ s * (bumpQ1 s) ^ 3 - 72 * (bumpQ s) ^ 2 * bumpQ1 s
  else 0

private lemma hasDerivAt_c1_piecewise {P P' : ℝ → ℝ} {a b : ℝ}
    (hP_der : ∀ s : ℝ, HasDerivAt P (P' s) s)
    (hbig_a : ∃ C : ℝ, ∀ h : ℝ, a + h ∈ Ioo a b → |P (a + h)| ≤ C * h ^ 2)
    (hbig_b : ∃ C : ℝ, ∀ h : ℝ, b + h ∈ Ioo a b → |P (b + h)| ≤ C * h ^ 2) (s : ℝ) :
    HasDerivAt (fun r ↦ if r ∈ Ioo a b then P r else 0)
      (if s ∈ Ioo a b then P' s else 0) s := by
  by_cases hs : s ∈ Ioo a b
  · simp only [hs, ↓reduceIte]
    refine (hP_der s).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    simp only [hr, ↓reduceIte]
  · simp only [hs, ↓reduceIte]
    rcases lt_trichotomy s a with hsa | heqa | has
    · refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hsa] with r hr
      have hnot : r ∉ Ioo a b := fun h ↦ not_lt.2 hr.le h.1
      simp only [hnot, ↓reduceIte]
    · subst heqa
      obtain ⟨Ca, hCa⟩ := hbig_a
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ ↦ h ^ 2) ?_
        (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
      refine Asymptotics.isBigO_iff.2 ⟨max |Ca| 1, Eventually.of_forall fun h ↦ ?_⟩
      simp only [hs, ↓reduceIte, sub_zero, smul_zero]
      split_ifs with hh
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
        exact (hCa h hh).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self Ca).trans (le_max_left _ (1 : ℝ))) (sq_nonneg h))
      · rw [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
    · rcases lt_trichotomy s b with hsb | heqb | hbs
      · exact False.elim (hs ⟨has, hsb⟩)
      · subst heqb
        obtain ⟨Cb, hCb⟩ := hbig_b
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ ↦ h ^ 2) ?_
          (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
        refine Asymptotics.isBigO_iff.2 ⟨max |Cb| 1, Eventually.of_forall fun h ↦ ?_⟩
        simp only [hs, ↓reduceIte, sub_zero, smul_zero]
        split_ifs with hh
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
          exact (hCb h hh).trans (mul_le_mul_of_nonneg_right
            ((le_abs_self Cb).trans (le_max_left _ (1 : ℝ))) (sq_nonneg h))
        · rw [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
      · refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hbs] with r hr
        have hnot : r ∉ Ioo a b := fun h ↦ not_lt.2 hr.le h.2
        simp only [hnot, ↓reduceIte]

private lemma hasDerivAt_bumpQ (s : ℝ) : HasDerivAt bumpQ (bumpQ1 s) s := by
  unfold bumpQ bumpQ1
  exact (((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub (1 / 10))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [id_eq]; ring)

private lemma hasDerivAt_bumpQ1 (s : ℝ) : HasDerivAt bumpQ1 (-2) s := by
  unfold bumpQ1
  exact (((hasDerivAt_const s (1 / 10 : ℝ)).sub
    ((hasDerivAt_id s).const_mul 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma bumpQ_bounds_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 10)) :
    0 < bumpQ s ∧ bumpQ s ≤ 1 / 400 ∧ |bumpQ1 s| ≤ 1 / 10 ∧
      bumpQ s ≤ s ∧ bumpQ s ≤ 1 / 10 - s := by
  dsimp only [bumpQ, bumpQ1]
  refine ⟨mul_pos hs.1 (sub_pos.2 hs.2), ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (s - 1 / 20)]
  · rw [abs_le]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · nlinarith [hs.1, hs.2]
  · nlinarith [hs.1, hs.2]

private lemma hasDerivAt_pulseF (s : ℝ) : HasDerivAt pulseF (pulseF1 s) s := by
  refine hasDerivAt_c1_piecewise (P := fun r ↦ (bumpQ r) ^ 4)
    (P' := fun r ↦ 4 * (bumpQ r) ^ 3 * bumpQ1 r) (a := 0) (b := 1 / 10)
    (fun r ↦ (((hasDerivAt_bumpQ r).pow 4).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num))
    ⟨1, fun h hh ↦ ?_⟩ ⟨1, fun h hh ↦ ?_⟩ s
  · obtain ⟨hq_pos, hq_bd, -, hq_s, -⟩ := bumpQ_bounds_Ioo hh
    rw [zero_add] at hq_pos hq_bd hq_s ⊢
    rw [abs_of_pos (pow_pos hq_pos 4), one_mul]
    have hq2 : (bumpQ h) ^ 2 ≤ h ^ 2 := by nlinarith
    have hq2_1 : (bumpQ h) ^ 2 ≤ 1 := by nlinarith
    have h4 := mul_le_mul hq2_1 hq2 (sq_nonneg _) zero_le_one
    linarith [show (bumpQ h) ^ 4 = (bumpQ h) ^ 2 * (bumpQ h) ^ 2 by ring]
  · obtain ⟨hq_pos, hq_bd, -, -, hq_s⟩ := bumpQ_bounds_Ioo hh
    have hsub : 1 / 10 - (1 / 10 + h) = -h := by ring
    rw [hsub] at hq_s
    rw [abs_of_pos (pow_pos hq_pos 4), one_mul]
    have hq2 : (bumpQ (1 / 10 + h)) ^ 2 ≤ h ^ 2 := by nlinarith
    have hq2_1 : (bumpQ (1 / 10 + h)) ^ 2 ≤ 1 := by nlinarith
    have h4 := mul_le_mul hq2_1 hq2 (sq_nonneg _) zero_le_one
    linarith [show (bumpQ (1 / 10 + h)) ^ 4 = (bumpQ (1 / 10 + h)) ^ 2 *
      (bumpQ (1 / 10 + h)) ^ 2 by ring]

private lemma hasDerivAt_pulseF1 (s : ℝ) : HasDerivAt pulseF1 (pulseF2 s) s := by
  refine hasDerivAt_c1_piecewise (P := fun r ↦ 4 * (bumpQ r) ^ 3 * bumpQ1 r)
    (P' := fun r ↦ 12 * (bumpQ r) ^ 2 * (bumpQ1 r) ^ 2 - 8 * (bumpQ r) ^ 3)
    (a := 0) (b := 1 / 10)
    (fun r ↦ ((((((hasDerivAt_bumpQ r).pow 3).const_mul 4).mul
      (hasDerivAt_bumpQ1 r)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num; ring)))
    ⟨4, fun h hh ↦ ?_⟩ ⟨4, fun h hh ↦ ?_⟩ s
  · obtain ⟨hq_pos, hq_bd, hq1_bd, hq_s, -⟩ := bumpQ_bounds_Ioo hh
    rw [zero_add] at hq_pos hq_bd hq1_bd hq_s ⊢
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (pow_pos hq_pos 3)]
    have h1 : (bumpQ h) ^ 3 ≤ h ^ 2 := by nlinarith [sq_nonneg (bumpQ h)]
    nlinarith [abs_nonneg (bumpQ1 h)]
  · obtain ⟨hq_pos, hq_bd, hq1_bd, -, hq_s⟩ := bumpQ_bounds_Ioo hh
    have hsub : 1 / 10 - (1 / 10 + h) = -h := by ring
    rw [hsub] at hq_s
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (pow_pos hq_pos 3)]
    have h1 : (bumpQ (1 / 10 + h)) ^ 3 ≤ h ^ 2 := by nlinarith [sq_nonneg (bumpQ (1 / 10 + h))]
    nlinarith [abs_nonneg (bumpQ1 (1 / 10 + h))]

private lemma hasDerivAt_pulseF2 (s : ℝ) : HasDerivAt pulseF2 (pulseF3 s) s := by
  refine hasDerivAt_c1_piecewise
    (P := fun r ↦ 12 * (bumpQ r) ^ 2 * (bumpQ1 r) ^ 2 - 8 * (bumpQ r) ^ 3)
    (P' := fun r ↦ 24 * bumpQ r * (bumpQ1 r) ^ 3 - 72 * (bumpQ r) ^ 2 * bumpQ1 r)
    (a := 0) (b := 1 / 10)
    (fun r ↦ ((((((hasDerivAt_bumpQ r).pow 2).const_mul 12).mul
        ((hasDerivAt_bumpQ1 r).pow 2)).sub
      (((hasDerivAt_bumpQ r).pow 3).const_mul 8)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num; ring))
    ⟨20, fun h hh ↦ ?_⟩ ⟨20, fun h hh ↦ ?_⟩ s
  · obtain ⟨hq_pos, hq_bd, hq1_bd, hq_s, -⟩ := bumpQ_bounds_Ioo hh
    rw [zero_add] at hq_pos hq_bd hq1_bd hq_s ⊢
    have hq2 : (bumpQ h) ^ 2 ≤ h ^ 2 := by nlinarith
    have hq1_2 : (bumpQ1 h) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hq1_bd 2
      rw [sq_abs] at this; linarith
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (bumpQ1 h)], by nlinarith [sq_nonneg (bumpQ1 h)]⟩
  · obtain ⟨hq_pos, hq_bd, hq1_bd, -, hq_s⟩ := bumpQ_bounds_Ioo hh
    have hsub : 1 / 10 - (1 / 10 + h) = -h := by ring
    rw [hsub] at hq_s
    have hq2 : (bumpQ (1 / 10 + h)) ^ 2 ≤ h ^ 2 := by nlinarith
    have hq1_2 : (bumpQ1 (1 / 10 + h)) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hq1_bd 2
      rw [sq_abs] at this; linarith
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (bumpQ1 (1 / 10 + h))],
      by nlinarith [sq_nonneg (bumpQ1 (1 / 10 + h))]⟩

private lemma abs_pulseF2_le_one (s : ℝ) : |pulseF2 s| ≤ 1 := by
  dsimp only [pulseF2]
  split_ifs with hs
  · obtain ⟨hq_pos, hq_bd, hq1_bd, -, -⟩ := bumpQ_bounds_Ioo hs
    have hq1_2 : (bumpQ1 s) ^ 2 ≤ 1 / 100 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hq1_bd 2
      rwa [sq_abs, show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num] at this
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (bumpQ s), sq_nonneg (bumpQ1 s)],
      by nlinarith [sq_nonneg (bumpQ s), sq_nonneg (bumpQ1 s)]⟩
  · simp

private lemma abs_pulseF3_le_one (s : ℝ) : |pulseF3 s| ≤ 1 := by
  dsimp only [pulseF3]
  split_ifs with hs
  · obtain ⟨hq_pos, hq_bd, hq1_bd, -, -⟩ := bumpQ_bounds_Ioo hs
    have hq1_3 : |(bumpQ1 s) ^ 3| ≤ 1 / 1000 := by
      rw [abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg _) hq1_bd 3
      linarith [show (1 / 10 : ℝ) ^ 3 = 1 / 1000 by norm_num]
    have h1 : |24 * bumpQ s * (bumpQ1 s) ^ 3| ≤ 24 * (1 / 400) * (1 / 1000) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos hq_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq_bd (by norm_num)) hq1_3
        (abs_nonneg _) (by norm_num)
    have h2 : |72 * (bumpQ s) ^ 2 * bumpQ1 s| ≤ 72 * (1 / 400) ^ 2 * (1 / 10) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 72), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_bd 2)
        (by norm_num)) hq1_bd (abs_nonneg _) (by norm_num)
    have htri := abs_sub (24 * bumpQ s * (bumpQ1 s) ^ 3) (72 * (bumpQ s) ^ 2 * bumpQ1 s)
    linarith
  · simp

private lemma abs_sub_linear_le_sq {g g' g'' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s)
    (hg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s)
    (hbd : ∀ s : ℝ, |g'' s| ≤ 1) (s h : ℝ) :
    |g (s + h) - g s - h * g' s| ≤ h ^ 2 := by
  have hlip_g' : ∀ r : ℝ, |g' (s + r) - g' s| ≤ |r| := fun r ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g') (f' := g'') (s := univ) (C := 1)
      (fun u _ ↦ (hg' u).hasDerivWithinAt)
      (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hbd u)
      convex_univ (mem_univ s) (mem_univ (s + r))
    simpa only [Real.norm_eq_abs, one_mul, add_sub_cancel_left] using hmvt
  let φ : ℝ → ℝ := fun τ ↦ g (s + τ) - τ * g' s
  have hφ_der : ∀ τ : ℝ, HasDerivAt φ (g' (s + τ) - g' s) τ := fun τ ↦ by
    have hadd : HasDerivAt (fun r : ℝ ↦ s + r) 1 τ :=
      ((hasDerivAt_id τ).const_add s).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h1 : HasDerivAt (fun r : ℝ ↦ g (s + r)) (g' (s + τ)) τ :=
      (((hg (s + τ)).comp τ hadd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    exact ((h1.sub (((hasDerivAt_id τ).mul_const (g' s)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun τ ↦ g' (s + τ) - g' s) (s := uIcc 0 h) (C := |h|)
    (fun τ _ ↦ (hφ_der τ).hasDerivWithinAt)
    (fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      have hτ_le : |τ| ≤ |h| := by
        rcases le_total 0 h with hh | hh
        · rw [uIcc_of_le hh] at hτ
          rw [abs_of_nonneg hτ.1, abs_of_nonneg hh]; exact hτ.2
        · rw [uIcc_of_ge hh] at hτ
          rw [abs_of_nonpos hτ.2, abs_of_nonpos hh]; linarith [hτ.1]
      exact (hlip_g' τ).trans hτ_le)
    (convex_uIcc 0 h) left_mem_uIcc right_mem_uIcc
  dsimp only [φ] at hmvt
  rw [add_zero, zero_mul, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    ← sq, sq_abs] at hmvt
  have hrew : g (s + h) - h * g' s - g s = g (s + h) - g s - h * g' s := by ring
  rwa [hrew] at hmvt

private lemma pulseF_zero_of_not_mem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) (1 / 10)) :
    pulseF s = 0 ∧ pulseF1 s = 0 ∧ pulseF2 s = 0 :=
  ⟨ite_neg hs, ite_neg hs, ite_neg hs⟩

private lemma pulseF1_sq_integral_pos :
    0 < ∫ s in (0 : ℝ)..(1 / 10), (pulseF1 s) ^ 2 := by
  have hcont : Continuous pulseF1 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_pulseF1 s).continuousAt
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  let a₁ : ℝ := 1 / 50
  let b₁ : ℝ := 1 / 30
  have hsub : Icc a₁ b₁ ⊆ Ioo (0 : ℝ) (1 / 10) := fun s hs ↦
    ⟨by dsimp [a₁] at hs; linarith [hs.1], by dsimp [b₁] at hs; linarith [hs.2]⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
    (s := Icc a₁ b₁) ⟨1 / 40, by dsimp [a₁, b₁]; constructor <;> norm_num⟩
    (hcont.pow 2).continuousOn
  have hs₀_oo := hsub hs₀_mem
  have hs₀_pos : 0 < (pulseF1 s₀) ^ 2 := by
    apply sq_pos_of_ne_zero
    dsimp only [pulseF1, bumpQ, bumpQ1]
    rw [ite_pos hs₀_oo]
    have hq_pos : 0 < s₀ * (1 / 10 - s₀) := mul_pos hs₀_oo.1 (sub_pos.2 hs₀_oo.2)
    have hq1_pos : 0 < 1 / 10 - 2 * s₀ := by
      have h2 := hs₀_mem.2; dsimp [b₁] at h2; linarith
    positivity
  have hlow : (b₁ - a₁) * (pulseF1 s₀) ^ 2 ≤ ∫ s in Ioo (0 : ℝ) (1 / 10), (pulseF1 s) ^ 2 := by
    calc
      (b₁ - a₁) * (pulseF1 s₀) ^ 2 = ∫ _ in Icc a₁ b₁, (pulseF1 s₀) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by dsimp [a₁, b₁]; norm_num),
          smul_eq_mul]
      _ ≤ ∫ s in Icc a₁ b₁, (pulseF1 s) ^ 2 :=
        setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          ((hcont.pow 2).integrableOn_Icc) measurableSet_Icc fun s hs ↦ hs₀_min hs
      _ ≤ ∫ s in Ioo (0 : ℝ) (1 / 10), (pulseF1 s) ^ 2 :=
        setIntegral_mono_set
          (((hcont.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub)
  have hlen : 0 < b₁ - a₁ := by dsimp [a₁, b₁]; norm_num
  exact lt_of_lt_of_le (mul_pos hlen hs₀_pos) hlow

-- Spatial Darboux–Liouville coordinate `radR x = (1 - x)^(1/3)` and `zCoord x = (3/2)(1 - radR x)`
private def radR (x : ℝ) : ℝ := (1 - x) ^ (1 / 3 : ℝ)
private def zCoord (x : ℝ) : ℝ := (3 / 2 : ℝ) * (1 - radR x)

private lemma radR_pos {x : ℝ} (hx : x < 1) : 0 < radR x :=
  Real.rpow_pos_of_pos (sub_pos.2 hx) _

private lemma radR_zero : radR 0 = 1 := by simp [radR]
private lemma zCoord_zero : zCoord 0 = 0 := by simp [zCoord, radR_zero]

private lemma radR_pow_three {x : ℝ} (hx : x ≤ 1) : (radR x) ^ 3 = 1 - x := by
  dsimp only [radR]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.2 hx)]
  norm_num

private lemma radR_pow_four {x : ℝ} (hx : x ≤ 1) : (radR x) ^ 4 = (1 - x) ^ (4 / 3 : ℝ) := by
  dsimp only [radR]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.2 hx)]
  norm_num

private lemma hasDerivAt_radR {x : ℝ} (hx : x < 1) :
    HasDerivAt radR (-1 / (3 * (radR x) ^ 2)) x := by
  have hpos : 0 < 1 - x := sub_pos.2 hx
  have hd := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hpos.ne')).comp
    x ((hasDerivAt_id x).const_sub 1)
  refine hd.congr_deriv ?_
  have hr_ne : radR x ≠ 0 := (radR_pos hx).ne'
  have hr2 : (radR x) ^ 2 = (1 - x) ^ (2 / 3 : ℝ) := by
    dsimp only [radR]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have hmul : (1 - x) ^ (1 / 3 - 1 : ℝ) * (radR x) ^ 2 = 1 := by
    rw [hr2, ← Real.rpow_add hpos]
    norm_num
  field_simp [hr_ne]
  linarith

private lemma hasDerivAt_zCoord {x : ℝ} (hx : x < 1) :
    HasDerivAt zCoord (1 / (2 * (radR x) ^ 2)) x := by
  unfold zCoord
  have hr_ne : radR x ≠ 0 := (radR_pos hx).ne'
  exact ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_radR hx)).const_mul (3 / 2))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by field_simp [hr_ne]; ring)

private lemma zCoord_gt_three_tenths {x : ℝ} (hx5 : 5 / 8 ≤ x) (hx1 : x ≤ 1) :
    3 / 10 < zCoord x := by
  have hr_lt : radR x < 4 / 5 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 3
    rw [radR_pow_three hx1] at hpow
    linarith
  dsimp only [zCoord]
  linarith

private lemma radR_ge_half {x : ℝ} (hx : x ≤ 3 / 4) : 1 / 2 ≤ radR x := by
  by_contra! hlt
  have hnn : 0 ≤ radR x := (radR_pos (by linarith)).le
  have hpow : (radR x) ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hnn three_ne_zero
  rw [radR_pow_three (by linarith)] at hpow
  linarith

-- Left-localized Darboux–Liouville wave fields (`0` for `x ≥ 3/4`)
private def dlU (t x : ℝ) : ℝ :=
  if x < 3 / 4 then (pulseF (t + zCoord x) - pulseF (t - zCoord x)) / radR x else 0

private def dlUx (t x : ℝ) : ℝ :=
  if x < 3 / 4 then
    (pulseF (t + zCoord x) - pulseF (t - zCoord x)) / (3 * (radR x) ^ 4) +
      (pulseF1 (t + zCoord x) + pulseF1 (t - zCoord x)) / (2 * (radR x) ^ 3)
  else 0

private def dlV (t x : ℝ) : ℝ :=
  if x < 3 / 4 then (pulseF1 (t + zCoord x) - pulseF1 (t - zCoord x)) / radR x else 0

private def dlVx (t x : ℝ) : ℝ :=
  if x < 3 / 4 then
    (pulseF1 (t + zCoord x) - pulseF1 (t - zCoord x)) / (3 * (radR x) ^ 4) +
      (pulseF2 (t + zCoord x) + pulseF2 (t - zCoord x)) / (2 * (radR x) ^ 3)
  else 0

private def dlW (t x : ℝ) : ℝ :=
  if x < 3 / 4 then (pulseF2 (t + zCoord x) - pulseF2 (t - zCoord x)) / radR x else 0

private def dlFlux (t x : ℝ) : ℝ :=
  if x < 3 / 4 then
    (4 / 3 : ℝ) * (pulseF (t + zCoord x) - pulseF (t - zCoord x)) +
      2 * radR x * (pulseF1 (t + zCoord x) + pulseF1 (t - zCoord x))
  else 0

private lemma dl_vanish_overlap {t x : ℝ} (ht : t ∈ Ioo (-1 / 20 : ℝ) (3 / 20))
    (hx5 : 5 / 8 ≤ x) (hx7 : x < 7 / 8) :
    pulseF (t + zCoord x) = 0 ∧ pulseF (t - zCoord x) = 0 ∧
      pulseF1 (t + zCoord x) = 0 ∧ pulseF1 (t - zCoord x) = 0 ∧
      pulseF2 (t + zCoord x) = 0 ∧ pulseF2 (t - zCoord x) = 0 := by
  have hz := zCoord_gt_three_tenths hx5 (by linarith)
  have h1 : t + zCoord x ∉ Ioo (0 : ℝ) (1 / 10) := fun h ↦ by linarith [ht.1, h.2]
  have h2 : t - zCoord x ∉ Ioo (0 : ℝ) (1 / 10) := fun h ↦ by linarith [ht.2, h.1]
  obtain ⟨f1, f1', f1''⟩ := pulseF_zero_of_not_mem h1
  obtain ⟨f2, f2', f2''⟩ := pulseF_zero_of_not_mem h2
  exact ⟨f1, f2, f1', f2', f1'', f2''⟩

private lemma hasDerivAt_cutoff_three_fourths {G G' : ℝ → ℝ}
    (hG : ∀ x < (7 / 8 : ℝ), HasDerivAt G (G' x) x)
    (hzero : ∀ x ∈ Ioo (5 / 8 : ℝ) (7 / 8), G x = 0 ∧ G' x = 0) (x : ℝ) :
    HasDerivAt (fun y ↦ if y < 3 / 4 then G y else 0)
      (if x < 3 / 4 then G' x else 0) x := by
  by_cases hx : x < 3 / 4
  · simp only [hx, ↓reduceIte]
    refine (hG x (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_pos hy
  · simp only [hx, ↓reduceIte]
    by_cases hx7 : x < 7 / 8
    · have hx_oo : x ∈ Ioo (5 / 8 : ℝ) (7 / 8) := ⟨by linarith, hx7⟩
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx_oo.1 hx_oo.2] with y hy
      split_ifs with hy3
      · exact (hzero y hy).1
      · rfl
    · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < x by linarith)] with y hy
      have hnot : ¬ y < 3 / 4 := not_lt.2 hy.le
      simp only [hnot, ↓reduceIte]

/-- Counterexample weight `a(x) = 4 |x - 1|^(4/3)` on `Ω = (0, 2)` (`C_a² = 1`). -/
def counterexampleLemma31Weight : DegenerateWeight SpatialDomain.unitSymm :=
  (symmPowerWeight SpatialDomain.unitSymm (4 / 3) (by norm_num) (by norm_num)).smul 4 (by norm_num)

lemma counterexampleLemma31Weight_props :
    let W := counterexampleLemma31Weight
    W.a 0 = 4 ∧ W.a 2 = 4 ∧ W.mu1 = 4 / 3 ∧ W.mu2 = 4 / 3 ∧
      W.kappa1 = 1 ∧ W.kappa2 = 1 ∧ W.friedrichsCSq = 1 ∧ max 1 W.friedrichsCSq = 1 := by
  dsimp only [counterexampleLemma31Weight]
  let W_base := symmPowerWeight SpatialDomain.unitSymm (4 / 3) (by norm_num) (by norm_num)
  let W := W_base.smul 4 (by norm_num)
  have ha0 : W.a 0 = 4 := by simp [W, W_base, symmPowerWeight_a]
  have ha2 : W.a 2 = 4 := by
    simp only [W, W_base, DegenerateWeight.smul_a, symmPowerWeight_a]
    norm_num
  have hmu1 : W.mu1 = 4 / 3 := by simp [W, W_base]
  have hmu2 : W.mu2 = 4 / 3 := by simp [W, W_base]
  have hk1 : W.kappa1 = 1 := by simp [W, W_base]
  have hk2 : W.kappa2 = 1 := by simp [W, W_base]
  have hCSq : W.friedrichsCSq = 1 := by
    rw [W.friedrichsCSq_eq_of_star_eq_endpoints (by simp [W, W_base]) (by simp [W, W_base])]
    simp only [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d, hmu1, hmu2, ha0, ha2]
    norm_num
  exact ⟨ha0, ha2, hmu1, hmu2, hk1, hk2, hCSq, by rw [hCSq, max_self]⟩

/-- Full Darboux–Liouville evaluation on `Ω = (0, 2)` with `a(x) = 4 |x - 1|^(4/3)` and `T = 1/10`:
constructs both a left-reflected wave `U_L` and a right-reflected wave `U_R` in `StateSpace V`
(for *every* intermediate space `V : V1a0Space SpatialDomain.unitSymm counterexampleLemma31Weight`)
whose boundary normal trace integrals equal `2 E(0)`, strictly exceeding the literal `Lemma 3.1`
factor `(22/15) E(0)` (`max{1, C_a²} + 2T + 2T max{κ_i μ_i}`). -/
theorem exists_counterexample_lemma_3_1_max_one
    (V : V1a0Space SpatialDomain.unitSymm counterexampleLemma31Weight) :
    let D := SpatialDomain.unitSymm
    let W := counterexampleLemma31Weight
    let T : ℝ := 1 / 10
    let hT : (0 : ℝ) < T := by norm_num
    let litFactor : ℝ :=
      max 1 W.friedrichsCSq + 2 * T + 2 * T * max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)
    (∃ U_L : StateSpace V, 0 < waveEnergy U_L ∧
      (1 / (1 - D.c)) * litFactor * waveEnergy U_L <
        W.a D.c * ∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U_L t) ^ 2) ∧
    (∃ U_R : StateSpace V, 0 < waveEnergy U_R ∧
      (1 / (D.d - 1)) * litFactor * waveEnergy U_R <
        W.a D.d * ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U_R t) ^ 2) := by
  dsimp only
  let D := SpatialDomain.unitSymm
  let W := counterexampleLemma31Weight
  let T : ℝ := 1 / 10
  have hT : (0 : ℝ) < T := by norm_num
  obtain ⟨ha0, ha2, hmu1, hmu2, hk1, hk2, hCSq, hmax1⟩ := counterexampleLemma31Weight_props
  have hlit_val : max 1 W.friedrichsCSq + 2 * T +
      2 * T * max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2) = 22 / 15 := by
    rw [hmax1, hk1, hk2, hmu1, hmu2]
    dsimp only [T]
    norm_num
  -- Verify PDE & regularity hypotheses for `(dlU, dlUx, dlV, dlVx, dlW, dlFlux)`
  let J : Set ℝ := Ioo (-1 / 20 : ℝ) (3 / 20)
  have hu_bd : ∀ t ∈ J, dlU t D.c = 0 ∧ dlU t D.d = 0 := fun t _ ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [D, SpatialDomain.unitSymm_c, dlU]
      rw [ite_pos (by norm_num), zCoord_zero, add_zero, sub_zero, sub_self, zero_div]
    · dsimp only [D, SpatialDomain.unitSymm_d, dlU]
      rw [ite_neg (by norm_num)]
  have hv_bd : ∀ t ∈ J, dlV t D.c = 0 ∧ dlV t D.d = 0 := fun t _ ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [D, SpatialDomain.unitSymm_c, dlV]
      rw [ite_pos (by norm_num), zCoord_zero, add_zero, sub_zero, sub_self, zero_div]
    · dsimp only [D, SpatialDomain.unitSymm_d, dlV]
      rw [ite_neg (by norm_num)]
  have hd_shift : ∀ {g g' : ℝ → ℝ} (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (t y : ℝ),
      y < 1 →
      HasDerivAt (fun r ↦ g (t + zCoord r)) (g' (t + zCoord y) * (1 / (2 * (radR y) ^ 2))) y ∧
      HasDerivAt (fun r ↦ g (t - zCoord r)) (g' (t - zCoord y) * (-(1 / (2 * (radR y) ^ 2)))) y :=
    fun hg t y hy1 ↦ by
      have hz_p : HasDerivAt (fun r ↦ t + zCoord r) (1 / (2 * (radR y) ^ 2)) y :=
        ((hasDerivAt_zCoord hy1).const_add t).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hz_m : HasDerivAt (fun r ↦ t - zCoord r) (-(1 / (2 * (radR y) ^ 2))) y :=
        (((hasDerivAt_const y t).sub (hasDerivAt_zCoord hy1)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact ⟨((hg (t + zCoord y)).comp y hz_p).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl),
        ((hg (t - zCoord y)).comp y hz_m).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)⟩
  have hu_der : ∀ t ∈ J, ∀ x : ℝ, HasDerivAt (dlU t) (dlUx t x) x := fun t ht x ↦ by
    refine hasDerivAt_cutoff_three_fourths
      (G := fun y ↦ (pulseF (t + zCoord y) - pulseF (t - zCoord y)) / radR y)
      (G' := fun y ↦ (pulseF (t + zCoord y) - pulseF (t - zCoord y)) / (3 * (radR y) ^ 4) +
        (pulseF1 (t + zCoord y) + pulseF1 (t - zCoord y)) / (2 * (radR y) ^ 3))
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
    · have hy1 : y < 1 := by linarith
      have hr_ne : radR y ≠ 0 := (radR_pos hy1).ne'
      obtain ⟨hd_p, hd_m⟩ := hd_shift hasDerivAt_pulseF t y hy1
      exact ((((hd_p.sub hd_m).div (hasDerivAt_radR hy1) hr_ne).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))).congr_deriv
        (by dsimp only [Pi.sub_apply]; field_simp [hr_ne]; ring)
    · obtain ⟨f1, f2, f1', f2', -, -⟩ := dl_vanish_overlap ht hy.1.le hy.2
      simp [f1, f2, f1', f2']
  have hv_der : ∀ t ∈ J, ∀ x : ℝ, HasDerivAt (dlV t) (dlVx t x) x := fun t ht x ↦ by
    refine hasDerivAt_cutoff_three_fourths
      (G := fun y ↦ (pulseF1 (t + zCoord y) - pulseF1 (t - zCoord y)) / radR y)
      (G' := fun y ↦ (pulseF1 (t + zCoord y) - pulseF1 (t - zCoord y)) / (3 * (radR y) ^ 4) +
        (pulseF2 (t + zCoord y) + pulseF2 (t - zCoord y)) / (2 * (radR y) ^ 3))
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
    · have hy1 : y < 1 := by linarith
      have hr_ne : radR y ≠ 0 := (radR_pos hy1).ne'
      obtain ⟨hd_p, hd_m⟩ := hd_shift hasDerivAt_pulseF1 t y hy1
      exact ((((hd_p.sub hd_m).div (hasDerivAt_radR hy1) hr_ne).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))).congr_deriv
        (by dsimp only [Pi.sub_apply]; field_simp [hr_ne]; ring)
    · obtain ⟨-, -, f1', f2', f1'', f2''⟩ := dl_vanish_overlap ht hy.1.le hy.2
      simp [f1', f2', f1'', f2'']
  have hflux_der : ∀ t ∈ J, ∀ x : ℝ, HasDerivAt (dlFlux t) (dlW t x) x := fun t ht x ↦ by
    refine hasDerivAt_cutoff_three_fourths
      (G := fun y ↦ (4 / 3 : ℝ) * (pulseF (t + zCoord y) - pulseF (t - zCoord y)) +
        2 * radR y * (pulseF1 (t + zCoord y) + pulseF1 (t - zCoord y)))
      (G' := fun y ↦ (pulseF2 (t + zCoord y) - pulseF2 (t - zCoord y)) / radR y)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
    · have hy1 : y < 1 := by linarith
      have hr_ne : radR y ≠ 0 := (radR_pos hy1).ne'
      obtain ⟨hd_Fp, hd_Fm⟩ := hd_shift hasDerivAt_pulseF t y hy1
      obtain ⟨hd_F1p, hd_F1m⟩ := hd_shift hasDerivAt_pulseF1 t y hy1
      have hd_all := (((hd_Fp.sub hd_Fm).const_mul (4 / 3 : ℝ)).add
        (((hasDerivAt_radR hy1).const_mul 2).mul (hd_F1p.add hd_F1m)))
      exact (hd_all.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.add_apply]; field_simp [hr_ne]; ring)
    · obtain ⟨f1, f2, f1', f2', f1'', f2''⟩ := dl_vanish_overlap ht hy.1.le hy.2
      simp [f1, f2, f1', f2', f1'', f2'']
  -- Continuity of `dlUx t`, `dlVx t`, `dlW t` via overlap vanishing on `(5/8, 7/8)`
  have cont_cutoff : ∀ {G : ℝ → ℝ}, ContinuousOn G (Iio (7 / 8 : ℝ)) →
      (∀ x ∈ Ioo (5 / 8 : ℝ) (7 / 8), G x = 0) →
      Continuous (fun x ↦ if x < 3 / 4 then G x else 0) := fun {G} hGc hG0 ↦ by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x < 3 / 4
    · have hc : ContinuousAt G x := hGc.continuousAt (Iio_mem_nhds (by linarith))
      exact hc.congr (by filter_upwards [Iio_mem_nhds hx] with y hy; exact (ite_pos hy).symm)
    · by_cases hx7 : x < 7 / 8
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Ioo_mem_nhds (show (5 / 8 : ℝ) < x by linarith) hx7] with y hy
        split_ifs with hy3
        · exact (hG0 y hy).symm
        · rfl
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < x by linarith)] with y hy
        simp [not_lt.2 hy.le]
  have hc_F : Continuous pulseF :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_pulseF s).continuousAt
  have hc_F1 : Continuous pulseF1 :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_pulseF1 s).continuousAt
  have hc_F2 : Continuous pulseF2 :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_pulseF2 s).continuousAt
  have hc_rad : ContinuousOn radR (Iio (7 / 8 : ℝ)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
      Or.inl (sub_pos.2 (hx.trans (by norm_num))).ne'
  have hc_z : ContinuousOn zCoord (Iio (7 / 8 : ℝ)) :=
    continuousOn_const.mul (continuousOn_const.sub hc_rad)
  have hux_cont : ∀ t ∈ J, Continuous (dlUx t) := fun t ht ↦ by
    refine cont_cutoff ?_ fun x hx ↦ ?_
    · refine (((hc_F.comp_continuousOn (continuousOn_const.add hc_z)).sub
        (hc_F.comp_continuousOn (continuousOn_const.sub hc_z))).div
        (continuousOn_const.mul (hc_rad.pow 4)) fun x hx ↦
          mul_ne_zero three_ne_zero (pow_ne_zero 4 (radR_pos (hx.trans (by norm_num))).ne')).add
        (((hc_F1.comp_continuousOn (continuousOn_const.add hc_z)).add
          (hc_F1.comp_continuousOn (continuousOn_const.sub hc_z))).div
          (continuousOn_const.mul (hc_rad.pow 3)) fun x hx ↦
            mul_ne_zero two_ne_zero (pow_ne_zero 3 (radR_pos (hx.trans (by norm_num))).ne'))
    · obtain ⟨f1, f2, f1', f2', -, -⟩ := dl_vanish_overlap ht hx.1.le hx.2
      simp [f1, f2, f1', f2']
  have hvx_cont : ∀ t ∈ J, Continuous (dlVx t) := fun t ht ↦ by
    refine cont_cutoff ?_ fun x hx ↦ ?_
    · refine (((hc_F1.comp_continuousOn (continuousOn_const.add hc_z)).sub
        (hc_F1.comp_continuousOn (continuousOn_const.sub hc_z))).div
        (continuousOn_const.mul (hc_rad.pow 4)) fun x hx ↦
          mul_ne_zero three_ne_zero (pow_ne_zero 4 (radR_pos (hx.trans (by norm_num))).ne')).add
        (((hc_F2.comp_continuousOn (continuousOn_const.add hc_z)).add
          (hc_F2.comp_continuousOn (continuousOn_const.sub hc_z))).div
          (continuousOn_const.mul (hc_rad.pow 3)) fun x hx ↦
            mul_ne_zero two_ne_zero (pow_ne_zero 3 (radR_pos (hx.trans (by norm_num))).ne'))
    · obtain ⟨-, -, f1', f2', f1'', f2''⟩ := dl_vanish_overlap ht hx.1.le hx.2
      simp [f1', f2', f1'', f2'']
  have hw_cont : ∀ t ∈ J, Continuous (dlW t) := fun t ht ↦ by
    refine cont_cutoff ?_ fun x hx ↦ ?_
    · exact ((hc_F2.comp_continuousOn (continuousOn_const.add hc_z)).sub
        (hc_F2.comp_continuousOn (continuousOn_const.sub hc_z))).div hc_rad fun x hx ↦
          (radR_pos (hx.trans (by norm_num))).ne'
    · obtain ⟨-, -, -, -, f1'', f2''⟩ := dl_vanish_overlap ht hx.1.le hx.2
      simp [f1'', f2'']
  have hflux_eq : ∀ t ∈ J, ∀ x ∈ D.omega, dlFlux t x = W.a x * dlUx t x := fun t _ x _ ↦ by
    dsimp only [dlFlux, dlUx]
    split_ifs with hx3
    · have hx1 : x ≤ 1 := by linarith
      have hr_ne : radR x ≠ 0 := (radR_pos (by linarith)).ne'
      have ha_eq : W.a x = 4 * (radR x) ^ 4 := by
        dsimp only [W, counterexampleLemma31Weight]
        rw [DegenerateWeight.smul_a, symmPowerWeight_a, abs_of_nonpos (sub_nonpos.2 hx1),
          neg_sub, radR_pow_four hx1]
      rw [ha_eq]
      field_simp [hr_ne]
      ring
    · simp
  have htaylor_F : ∀ s h : ℝ, |pulseF (s + h) - pulseF s - h * pulseF1 s| ≤ h ^ 2 :=
    abs_sub_linear_le_sq hasDerivAt_pulseF hasDerivAt_pulseF1 abs_pulseF2_le_one
  have htaylor_F1 : ∀ s h : ℝ, |pulseF1 (s + h) - pulseF1 s - h * pulseF2 s| ≤ h ^ 2 :=
    abs_sub_linear_le_sq hasDerivAt_pulseF1 hasDerivAt_pulseF2 abs_pulseF3_le_one
  have htaylor_ux : ∀ t ∈ J, ∀ h : ℝ, t + h ∈ J → ∀ x ∈ D.omega,
      |dlUx (t + h) x - dlUx t x - h * dlVx t x| ≤ 20 * h ^ 2 := fun t _ h _ x _ ↦ by
    dsimp only [dlUx, dlVx]
    split_ifs with hx3
    · have hr_ge : 1 / 2 ≤ radR x := radR_ge_half hx3.le
      have hr_pos : 0 < radR x := by linarith
      have hr4 : (1 / 16 : ℝ) ≤ (radR x) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hr_ge 4
        linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
      have hr3 : (1 / 8 : ℝ) ≤ (radR x) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hr_ge 3
        linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      let ΔF_p := pulseF (t + h + zCoord x) - pulseF (t + zCoord x) - h * pulseF1 (t + zCoord x)
      let ΔF_m := pulseF (t + h - zCoord x) - pulseF (t - zCoord x) - h * pulseF1 (t - zCoord x)
      let ΔF1_p := pulseF1 (t + h + zCoord x) - pulseF1 (t + zCoord x) -
        h * pulseF2 (t + zCoord x)
      let ΔF1_m := pulseF1 (t + h - zCoord x) - pulseF1 (t - zCoord x) -
        h * pulseF2 (t - zCoord x)
      have hb1 : |ΔF_p| ≤ h ^ 2 := by
        simpa only [ΔF_p, add_right_comm t h (zCoord x)] using htaylor_F (t + zCoord x) h
      have hb2 : |ΔF_m| ≤ h ^ 2 := by
        simpa only [ΔF_m, sub_right_comm (t + h), add_sub_right_comm] using
          htaylor_F (t - zCoord x) h
      have hb3 : |ΔF1_p| ≤ h ^ 2 := by
        simpa only [ΔF1_p, add_right_comm t h (zCoord x)] using htaylor_F1 (t + zCoord x) h
      have hb4 : |ΔF1_m| ≤ h ^ 2 := by
        simpa only [ΔF1_m, sub_right_comm (t + h), add_sub_right_comm] using
          htaylor_F1 (t - zCoord x) h
      have halg : (pulseF (t + h + zCoord x) - pulseF (t + h - zCoord x)) / (3 * (radR x) ^ 4) +
            (pulseF1 (t + h + zCoord x) + pulseF1 (t + h - zCoord x)) / (2 * (radR x) ^ 3) -
          ((pulseF (t + zCoord x) - pulseF (t - zCoord x)) / (3 * (radR x) ^ 4) +
            (pulseF1 (t + zCoord x) + pulseF1 (t - zCoord x)) / (2 * (radR x) ^ 3)) -
          h * ((pulseF1 (t + zCoord x) - pulseF1 (t - zCoord x)) / (3 * (radR x) ^ 4) +
            (pulseF2 (t + zCoord x) + pulseF2 (t - zCoord x)) / (2 * (radR x) ^ 3)) =
          (ΔF_p - ΔF_m) / (3 * (radR x) ^ 4) + (ΔF1_p + ΔF1_m) / (2 * (radR x) ^ 3) := by
        dsimp only [ΔF_p, ΔF_m, ΔF1_p, ΔF1_m]; ring
      rw [halg]
      have hd4 : 0 < 3 * (radR x) ^ 4 := by linarith [hr4]
      have hd3 : 0 < 2 * (radR x) ^ 3 := by linarith [hr3]
      have ht1 : |(ΔF_p - ΔF_m) / (3 * (radR x) ^ 4)| ≤ (32 / 3 : ℝ) * h ^ 2 := by
        rw [abs_div, abs_of_pos hd4, div_le_iff₀ hd4]
        have htri := abs_sub ΔF_p ΔF_m
        nlinarith [sq_nonneg h, hr4]
      have ht2 : |(ΔF1_p + ΔF1_m) / (2 * (radR x) ^ 3)| ≤ 8 * h ^ 2 := by
        rw [abs_div, abs_of_pos hd3, div_le_iff₀ hd3]
        have htri := abs_add_le ΔF1_p ΔF1_m
        nlinarith [sq_nonneg h, hr3]
      have htri := abs_add_le ((ΔF_p - ΔF_m) / (3 * (radR x) ^ 4))
        ((ΔF1_p + ΔF1_m) / (2 * (radR x) ^ 3))
      linarith [sq_nonneg h]
    · simp [sq_nonneg h]
  have htaylor_v : ∀ t ∈ J, ∀ h : ℝ, t + h ∈ J → ∀ x ∈ D.omega,
      |dlV (t + h) x - dlV t x - h * dlW t x| ≤ 20 * h ^ 2 := fun t _ h _ x _ ↦ by
    dsimp only [dlV, dlW]
    split_ifs with hx3
    · have hr_ge : 1 / 2 ≤ radR x := radR_ge_half hx3.le
      have hr_pos : 0 < radR x := by linarith
      let ΔF1_p := pulseF1 (t + h + zCoord x) - pulseF1 (t + zCoord x) -
        h * pulseF2 (t + zCoord x)
      let ΔF1_m := pulseF1 (t + h - zCoord x) - pulseF1 (t - zCoord x) -
        h * pulseF2 (t - zCoord x)
      have hb3 : |ΔF1_p| ≤ h ^ 2 := by
        simpa only [ΔF1_p, add_right_comm t h (zCoord x)] using htaylor_F1 (t + zCoord x) h
      have hb4 : |ΔF1_m| ≤ h ^ 2 := by
        simpa only [ΔF1_m, sub_right_comm (t + h), add_sub_right_comm] using
          htaylor_F1 (t - zCoord x) h
      have halg : (pulseF1 (t + h + zCoord x) - pulseF1 (t + h - zCoord x)) / radR x -
          (pulseF1 (t + zCoord x) - pulseF1 (t - zCoord x)) / radR x -
          h * ((pulseF2 (t + zCoord x) - pulseF2 (t - zCoord x)) / radR x) =
          (ΔF1_p - ΔF1_m) / radR x := by
        dsimp only [ΔF1_p, ΔF1_m]; ring
      rw [halg, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
      have htri := abs_sub ΔF1_p ΔF1_m
      nlinarith [sq_nonneg h]
    · simp [sq_nonneg h]
  -- Evaluate initial kinetic + potential energy and boundary flux integral in terms of `I_F1`
  let I_F1 : ℝ := ∫ s in (0 : ℝ)..(1 / 10), (pulseF1 s) ^ 2
  have hI_pos : 0 < I_F1 := pulseF1_sq_integral_pos
  have h_kin : ∫ x in D.omega, (dlV 0 x) ^ 2 = 2 * I_F1 := by
    have hsplit : ∫ x in D.omega, (dlV 0 x) ^ 2 = ∫ x in (0 : ℝ)..(3 / 4), (dlV 0 x) ^ 2 := by
      have h1 : D.omega = Ioo 0 2 := rfl
      rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hcont_v0 : Continuous (fun x ↦ (dlV 0 x) ^ 2) := by
        have hv0 := continuous_iff_continuousAt.2 fun x ↦
          (hv_der 0 ⟨by norm_num, by norm_num⟩ x).continuousAt
        exact (hv0.pow 2).congr fun _ ↦ rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_v0.intervalIntegrable 0 (3 / 4)) (hcont_v0.intervalIntegrable (3 / 4) 2)]
      have hzero2 : ∫ x in (3 / 4 : ℝ)..2, (dlV 0 x) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        dsimp only [dlV]
        rw [ite_neg (not_lt.2 hx.1.le), zero_pow two_ne_zero]
      rw [hzero2, add_zero]
    rw [hsplit]
    have hg_cont : Continuous (fun s ↦ (pulseF1 s) ^ 2) := (hc_F1.pow 2).congr fun _ ↦ rfl
    let H : ℝ → ℝ := fun x ↦ 2 * ∫ s in (0 : ℝ)..zCoord x, (pulseF1 s) ^ 2
    have hH_der : ∀ x ∈ Icc (0 : ℝ) (3 / 4),
        HasDerivAt H (2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2))) x := fun x hx ↦ by
      have hx1 : x < 1 := by linarith [hx.2]
      have hd_int := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 (zCoord x))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (zCoord x))) hg_cont.continuousAt
      exact (((hd_int.comp x (hasDerivAt_zCoord hx1)).const_mul 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hf_eq : ∀ x ∈ Ioo (0 : ℝ) (3 / 4),
        (dlV 0 x) ^ 2 = 2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2)) := fun x hx ↦ by
      dsimp only [dlV]
      rw [ite_pos hx.2, zero_add, zero_sub]
      have hz_nn : 0 ≤ zCoord x := by
        dsimp only [zCoord]
        have hr_le1 : radR x ≤ 1 := by
          dsimp only [radR]
          exact Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num)
        linarith
      have hneg0 : pulseF1 (-zCoord x) = 0 :=
        (pulseF_zero_of_not_mem (fun h ↦ by linarith [h.1])).2.1
      rw [hneg0, sub_zero]
      have hr_ne : radR x ≠ 0 := (radR_pos (by linarith [hx.2])).ne'
      field_simp [hr_ne]
    have hcont_rhs : ContinuousOn
        (fun x ↦ 2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2))) (Icc 0 (3 / 4)) := by
      have hsub : Icc (0 : ℝ) (3 / 4) ⊆ Iio (7 / 8) := fun _ hx ↦ by rw [mem_Iio]; linarith [hx.2]
      exact (continuousOn_const.mul ((hc_F1.pow 2).comp_continuousOn (hc_z.mono hsub))).mul
        (continuousOn_const.div (continuousOn_const.mul ((hc_rad.mono hsub).pow 2)) fun x hx ↦
          mul_ne_zero two_ne_zero (pow_ne_zero 2 (radR_pos (by linarith [hx.2])).ne'))
    have hcongr : ∫ x in (0 : ℝ)..(3 / 4), (dlV 0 x) ^ 2 =
        ∫ x in (0 : ℝ)..(3 / 4), 2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2)) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hf_eq
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (continuousOn_of_forall_continuousAt fun x hx ↦ (hH_der x hx).continuousAt)
      (fun x hx ↦ hH_der x (Ioo_subset_Icc_self hx))
      (hcont_rhs.intervalIntegrable_of_Icc (by norm_num))]
    have hH0 : H 0 = 0 := by
      dsimp only [H]; rw [zCoord_zero, intervalIntegral.integral_same, mul_zero]
    have hH34 : H (3 / 4) = 2 * I_F1 := by
      dsimp only [H, I_F1]
      congr 1
      have hz34 : 1 / 10 < zCoord (3 / 4) :=
        (by norm_num : (1 / 10 : ℝ) < 3 / 10).trans
          (zCoord_gt_three_tenths (by norm_num) (by norm_num))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (1 / 10))
        (hg_cont.intervalIntegrable (1 / 10) (zCoord (3 / 4)))]
      have htail : ∫ s in (1 / 10 : ℝ)..zCoord (3 / 4), (pulseF1 s) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le hz34.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        rw [(pulseF_zero_of_not_mem (fun h ↦ hs.1.not_gt h.2)).2.1, zero_pow two_ne_zero]
      rw [htail, add_zero]
    linarith
  have h_pot : ∫ x in D.omega, W.a x * (dlUx 0 x) ^ 2 = 2 * I_F1 := by
    have hsplit : ∫ x in D.omega, W.a x * (dlUx 0 x) ^ 2 =
        ∫ x in (0 : ℝ)..(3 / 4), W.a x * (dlUx 0 x) ^ 2 := by
      have h1 : D.omega = Ioo 0 2 := by
        rw [SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
      have h1_cl : D.omegaClosure = Icc 0 2 := by
        rw [SpatialDomain.omegaClosure_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
      rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hcont_p : ContinuousOn (fun x ↦ W.a x * (dlUx 0 x) ^ 2) (Icc 0 2) := by
        have ha_c : ContinuousOn W.a (Icc 0 2) := h1_cl ▸ W.a_continuousOn
        have hux_c : Continuous (fun x ↦ (dlUx 0 x) ^ 2) :=
          ((hux_cont 0 ⟨by norm_num, by norm_num⟩).pow 2).congr fun _ ↦ rfl
        exact (ha_c.mul hux_c.continuousOn).congr fun _ _ ↦ rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_p.mono (Icc_subset_Icc_right (by norm_num : (3 / 4 : ℝ) ≤ 2)))
          |>.intervalIntegrable_of_Icc (by norm_num))
        ((hcont_p.mono (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 3 / 4)))
          |>.intervalIntegrable_of_Icc (by norm_num))]
      have hzero2 : ∫ x in (3 / 4 : ℝ)..2, W.a x * (dlUx 0 x) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        dsimp only [dlUx]
        rw [ite_neg (not_lt.2 hx.1.le), zero_pow two_ne_zero, mul_zero]
      rw [hzero2, add_zero]
    rw [hsplit]
    have hg_cont : Continuous (fun s ↦ (pulseF1 s) ^ 2) := (hc_F1.pow 2).congr fun _ ↦ rfl
    let H : ℝ → ℝ := fun x ↦
      (4 / 3 : ℝ) * (pulseF (zCoord x)) ^ 2 / radR x +
        2 * ∫ s in (0 : ℝ)..zCoord x, (pulseF1 s) ^ 2
    have hH_der : ∀ x ∈ Icc (0 : ℝ) (3 / 4),
        HasDerivAt H
          ((4 * (pulseF (zCoord x)) ^ 2) / (9 * (radR x) ^ 4) +
            (4 * pulseF (zCoord x) * pulseF1 (zCoord x)) / (3 * (radR x) ^ 3) +
            2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2))) x := fun x hx ↦ by
      have hx1 : x < 1 := by linarith [hx.2]
      have hr_ne : radR x ≠ 0 := (radR_pos hx1).ne'
      have hd_F : HasDerivAt (fun y ↦ pulseF (zCoord y))
          (pulseF1 (zCoord x) * (1 / (2 * (radR x) ^ 2))) x :=
        ((hasDerivAt_pulseF (zCoord x)).comp x (hasDerivAt_zCoord hx1)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd_Fsq : HasDerivAt (fun y ↦ (pulseF (zCoord y)) ^ 2)
          (2 * pulseF (zCoord x) * (pulseF1 (zCoord x) * (1 / (2 * (radR x) ^ 2)))) x :=
        (((hd_F.mul hd_F).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by
            dsimp only [Pi.mul_apply]; exact sq (pulseF (zCoord y))))).congr_deriv (by ring)
      have hd_term1 := ((hd_Fsq.const_mul (4 / 3 : ℝ)).div (hasDerivAt_radR hx1) hr_ne)
      have hd_int := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 (zCoord x))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (zCoord x))) hg_cont.continuousAt
      have hd_term2 := (hd_int.comp x (hasDerivAt_zCoord hx1)).const_mul 2
      exact ((hd_term1.add hd_term2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by field_simp [hr_ne]; ring)
    have hf_eq : ∀ x ∈ Ioo (0 : ℝ) (3 / 4),
        W.a x * (dlUx 0 x) ^ 2 =
          (4 * (pulseF (zCoord x)) ^ 2) / (9 * (radR x) ^ 4) +
            (4 * pulseF (zCoord x) * pulseF1 (zCoord x)) / (3 * (radR x) ^ 3) +
            2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2)) := fun x hx ↦ by
      have hx1 : x ≤ 1 := by linarith [hx.2]
      have ha_eq : W.a x = 4 * (radR x) ^ 4 := by
        dsimp only [W, counterexampleLemma31Weight]
        rw [DegenerateWeight.smul_a, symmPowerWeight_a, abs_of_nonpos (sub_nonpos.2 hx1),
          neg_sub, radR_pow_four hx1]
      dsimp only [dlUx]
      rw [ite_pos hx.2, zero_add, zero_sub, ha_eq]
      have hz_nn : 0 ≤ zCoord x := by
        dsimp only [zCoord]
        have hr_le1 : radR x ≤ 1 :=
          Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num)
        linarith
      obtain ⟨hF0, hF10, -⟩ := pulseF_zero_of_not_mem (s := -zCoord x) (fun h ↦ by linarith [h.1])
      rw [hF0, hF10, sub_zero, add_zero]
      have hr_ne : radR x ≠ 0 := (radR_pos (by linarith [hx.2])).ne'
      field_simp [hr_ne]
      ring
    have hcont_rhs : ContinuousOn
        (fun x ↦ (4 * (pulseF (zCoord x)) ^ 2) / (9 * (radR x) ^ 4) +
          (4 * pulseF (zCoord x) * pulseF1 (zCoord x)) / (3 * (radR x) ^ 3) +
          2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2))) (Icc 0 (3 / 4)) := by
      have hsub : Icc (0 : ℝ) (3 / 4) ⊆ Iio (7 / 8) := fun _ hx ↦ by rw [mem_Iio]; linarith [hx.2]
      have hc1 : ContinuousOn (fun x ↦ (4 * (pulseF (zCoord x)) ^ 2) / (9 * (radR x) ^ 4))
          (Icc 0 (3 / 4)) :=
        (continuousOn_const.mul ((hc_F.pow 2).comp_continuousOn (hc_z.mono hsub))).div
          (continuousOn_const.mul ((hc_rad.mono hsub).pow 4)) fun x hx ↦
            mul_ne_zero (by norm_num) (pow_ne_zero 4 (radR_pos (by linarith [hx.2])).ne')
      have hc2 : ContinuousOn
          (fun x ↦ (4 * pulseF (zCoord x) * pulseF1 (zCoord x)) / (3 * (radR x) ^ 3))
          (Icc 0 (3 / 4)) :=
        ((continuousOn_const.mul (hc_F.comp_continuousOn (hc_z.mono hsub))).mul
          (hc_F1.comp_continuousOn (hc_z.mono hsub))).div
          (continuousOn_const.mul ((hc_rad.mono hsub).pow 3)) fun x hx ↦
            mul_ne_zero three_ne_zero (pow_ne_zero 3 (radR_pos (by linarith [hx.2])).ne')
      have hc3 : ContinuousOn
          (fun x ↦ 2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2))) (Icc 0 (3 / 4)) :=
        (continuousOn_const.mul ((hc_F1.pow 2).comp_continuousOn (hc_z.mono hsub))).mul
          (continuousOn_const.div (continuousOn_const.mul ((hc_rad.mono hsub).pow 2)) fun x hx ↦
            mul_ne_zero two_ne_zero (pow_ne_zero 2 (radR_pos (by linarith [hx.2])).ne'))
      exact (hc1.add hc2).add hc3
    have hcongr : ∫ x in (0 : ℝ)..(3 / 4), W.a x * (dlUx 0 x) ^ 2 =
        ∫ x in (0 : ℝ)..(3 / 4),
          ((4 * (pulseF (zCoord x)) ^ 2) / (9 * (radR x) ^ 4) +
            (4 * pulseF (zCoord x) * pulseF1 (zCoord x)) / (3 * (radR x) ^ 3) +
            2 * (pulseF1 (zCoord x)) ^ 2 * (1 / (2 * (radR x) ^ 2))) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hf_eq
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (continuousOn_of_forall_continuousAt fun x hx ↦ (hH_der x hx).continuousAt)
      (fun x hx ↦ hH_der x (Ioo_subset_Icc_self hx))
      (hcont_rhs.intervalIntegrable_of_Icc (by norm_num))]
    have hF_z0 : pulseF (zCoord 0) = 0 := by
      rw [zCoord_zero]; exact (pulseF_zero_of_not_mem (fun h ↦ h.1.false)).1
    have hz34 : 1 / 10 < zCoord (3 / 4) :=
      (by norm_num : (1 / 10 : ℝ) < 3 / 10).trans
        (zCoord_gt_three_tenths (by norm_num) (by norm_num))
    have hF_z34 : pulseF (zCoord (3 / 4)) = 0 :=
      (pulseF_zero_of_not_mem (fun h ↦ hz34.not_gt h.2)).1
    have hH0 : H 0 = 0 := by
      dsimp only [H]
      rw [hF_z0, zCoord_zero, intervalIntegral.integral_same]; norm_num
    have hH34 : H (3 / 4) = 2 * I_F1 := by
      dsimp only [H, I_F1]
      rw [hF_z34, zero_pow two_ne_zero, mul_zero, zero_div, zero_add]
      congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (1 / 10))
        (hg_cont.intervalIntegrable (1 / 10) (zCoord (3 / 4)))]
      have htail : ∫ s in (1 / 10 : ℝ)..zCoord (3 / 4), (pulseF1 s) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le hz34.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        rw [(pulseF_zero_of_not_mem (fun h ↦ hs.1.not_gt h.2)).2.1, zero_pow two_ne_zero]
      rw [htail, add_zero]
    linarith
  have hflux_0 : ∀ t : ℝ, dlFlux t 0 = 4 * pulseF1 t := fun t ↦ by
    dsimp only [dlFlux]
    rw [ite_pos (by norm_num), zCoord_zero, radR_zero, add_zero, sub_zero]
    ring
  -- Part 1: Left-reflected pulse refuting `(4.1.1)` with `max 1 C_a²`
  obtain ⟨U_L, hEL, htrL, -⟩ := classicalWave_traces_and_energy V
    (t₁ := -1 / 20) (t₂ := 3 / 20) (T := T) (by norm_num) hT (by dsimp [T]; norm_num)
    dlU dlUx dlV dlVx dlW dlFlux (K := 20) (by norm_num)
    hu_bd hv_bd hu_der hux_cont hv_der hvx_cont hw_cont hflux_eq hflux_der htaylor_ux htaylor_v
  have hEL_eq : waveEnergy U_L = 2 * I_F1 := by rw [hEL, h_kin, h_pot]; ring
  have htrL_eq : W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U_L t) ^ 2) = 4 * I_F1 := by
    rw [htrL]
    have hDc : D.c = 0 := rfl
    rw [hDc, ha0]
    have hcongr : ∫ t in Ioo 0 T, (dlFlux t 0 / 4) ^ 2 = I_F1 := by
      dsimp only [I_F1, T]
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [hflux_0 t]; ring
    rw [hcongr]
  -- Part 2: Reflected pulse `x ↦ 2 - x` refuting `(4.1.1a)` with `max 1 C_a²`
  let rU : ℝ → ℝ → ℝ := fun t x ↦ dlU t (2 - x)
  let rUx : ℝ → ℝ → ℝ := fun t x ↦ -dlUx t (2 - x)
  let rV : ℝ → ℝ → ℝ := fun t x ↦ dlV t (2 - x)
  let rVx : ℝ → ℝ → ℝ := fun t x ↦ -dlVx t (2 - x)
  let rW : ℝ → ℝ → ℝ := fun t x ↦ dlW t (2 - x)
  let rFlux : ℝ → ℝ → ℝ := fun t x ↦ -dlFlux t (2 - x)
  have ha_symm : ∀ x : ℝ, W.a (2 - x) = W.a x := fun x ↦ by
    dsimp only [W, counterexampleLemma31Weight]
    rw [DegenerateWeight.smul_a, DegenerateWeight.smul_a, symmPowerWeight_a, symmPowerWeight_a]
    have : |2 - x - 1| = |x - 1| := by rw [show 2 - x - 1 = -(x - 1) by ring, abs_neg]
    rw [this]
  obtain ⟨U_R, hER, -, htrR⟩ := classicalWave_traces_and_energy V
    (t₁ := -1 / 20) (t₂ := 3 / 20) (T := T) (by norm_num) hT (by dsimp [T]; norm_num)
    rU rUx rV rVx rW rFlux (K := 20) (by norm_num)
    (fun t ht ↦ by
      dsimp only [D, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d, rU]
      rw [sub_zero, sub_self]; exact ⟨(hu_bd t ht).2, (hu_bd t ht).1⟩)
    (fun t ht ↦ by
      dsimp only [D, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d, rV]
      rw [sub_zero, sub_self]; exact ⟨(hv_bd t ht).2, (hv_bd t ht).1⟩)
    (fun t ht x ↦ ((((hu_der t ht (2 - x)).comp x
      (((hasDerivAt_id x).const_sub 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [rUx]; ring)))
    (fun t ht ↦ (((hux_cont t ht).comp (continuous_const.sub continuous_id)).neg).congr
      fun _ ↦ rfl)
    (fun t ht x ↦ ((((hv_der t ht (2 - x)).comp x
      (((hasDerivAt_id x).const_sub 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [rVx]; ring)))
    (fun t ht ↦ (((hvx_cont t ht).comp (continuous_const.sub continuous_id)).neg).congr
      fun _ ↦ rfl)
    (fun t ht ↦ ((hw_cont t ht).comp (continuous_const.sub continuous_id)).congr fun _ ↦ rfl)
    (fun t ht x hx ↦ by
      have hx' : 2 - x ∈ D.omega := by
        simp only [D, SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d,
          mem_Ioo] at hx ⊢
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      dsimp only [rFlux, rUx]
      rw [hflux_eq t ht (2 - x) hx', ha_symm x]; ring)
    (fun t ht x ↦ (((((hflux_der t ht (2 - x)).comp x
      (((hasDerivAt_id x).const_sub 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [rW]; ring)))
    (fun t ht h hth x hx ↦ by
      have hx' : 2 - x ∈ D.omega := by
        simp only [D, SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d,
          mem_Ioo] at hx ⊢
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      dsimp only [rUx, rVx]
      have hrew : -dlUx (t + h) (2 - x) - -dlUx t (2 - x) - h * -dlVx t (2 - x) =
          -(dlUx (t + h) (2 - x) - dlUx t (2 - x) - h * dlVx t (2 - x)) := by ring
      rw [hrew, abs_neg]
      exact htaylor_ux t ht h hth (2 - x) hx')
    (fun t ht h hth x hx ↦ by
      have hx' : 2 - x ∈ D.omega := by
        simp only [D, SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d,
          mem_Ioo] at hx ⊢
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact htaylor_v t ht h hth (2 - x) hx')
  have hER_eq : waveEnergy U_R = 2 * I_F1 := by
    rw [hER]
    have hom : D.omega = Ioo 0 2 := by
      rw [SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
    have h1 : ∫ x in D.omega, (rV 0 x) ^ 2 = ∫ x in D.omega, (dlV 0 x) ^ 2 := by
      rw [hom, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num),
        ← intervalIntegral.integral_of_le (by norm_num)]
      dsimp only [rV]
      simpa only [sub_zero, sub_self] using
        intervalIntegral.integral_comp_sub_left (fun y ↦ (dlV 0 y) ^ 2) (2 : ℝ) (a := 0) (b := 2)
    have h2 : ∫ x in D.omega, W.a x * (rUx 0 x) ^ 2 =
        ∫ x in D.omega, W.a x * (dlUx 0 x) ^ 2 := by
      rw [hom, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num),
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hcongr : ∫ x in (0 : ℝ)..2, W.a x * (rUx 0 x) ^ 2 =
          ∫ x in (0 : ℝ)..2, W.a (2 - x) * (dlUx 0 (2 - x)) ^ 2 :=
        intervalIntegral.integral_congr fun x _ ↦ by dsimp only [rUx]; rw [ha_symm x]; ring
      rw [hcongr]
      simpa only [sub_zero, sub_self] using
        intervalIntegral.integral_comp_sub_left (fun y ↦ W.a y * (dlUx 0 y) ^ 2) (2 : ℝ)
          (a := 0) (b := 2)
    rw [h1, h2, h_kin, h_pot]; ring
  have htrR_eq : W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U_R t) ^ 2) = 4 * I_F1 := by
    rw [htrR]
    have hDd : D.d = 2 := by simp [D]
    rw [hDd, ha2]
    have hcongr : ∫ t in Ioo 0 T, (rFlux t 2 / 4) ^ 2 = I_F1 := by
      dsimp only [I_F1, T, rFlux]
      rw [sub_self, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [hflux_0 t]; ring
    rw [hcongr]
  refine ⟨⟨U_L, by linarith, ?_⟩, ⟨U_R, by linarith, ?_⟩⟩
  · change (1 / (1 - D.c)) *
        (max 1 W.friedrichsCSq + 2 * T + 2 * T * max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)) *
        waveEnergy U_L <
      W.a D.c * ∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U_L t) ^ 2
    rw [htrL_eq, hlit_val, hEL_eq, show D.c = 0 by simp [D]]
    linarith
  · change (1 / (D.d - 1)) *
        (max 1 W.friedrichsCSq + 2 * T + 2 * T * max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)) *
        waveEnergy U_R <
      W.a D.d * ∫ t in Ioo 0 T, (normalTraceRightCLM V hT U_R t) ^ 2
    rw [htrR_eq, hlit_val, hER_eq, show D.d = 2 by simp [D]]
    linarith

/-- Universal refutation of the literal `max 1 C_a²` bound in `Lemma 3.1` `(4.1.1)`
(`main.tex:876`). -/
theorem not_forall_lemma_3_1_left_max_one :
    ¬ ∀ (D : SpatialDomain) (W : DegenerateWeight D) (V : V1a0Space D W)
        (T : ℝ) (hT : 0 < T) (U₀ : StateSpace V),
      W.a D.c * (∫ t in Ioo 0 T, (normalTraceLeftCLM V hT U₀ t) ^ 2) ≤
        (1 / (1 - D.c)) * (max 1 W.friedrichsCSq + 2 * T +
          2 * T * max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)) * waveEnergy U₀ := by
  intro hall
  let V := V1a0Space.ofH1a0 SpatialDomain.unitSymm counterexampleLemma31Weight
  obtain ⟨⟨U_L, -, hlt⟩, -⟩ := exists_counterexample_lemma_3_1_max_one V
  exact not_le.2 hlt (hall _ _ V (1 / 10) (by norm_num) U_L)

/-- Universal refutation of the literal `max 1 C_a²` bound in `Lemma 3.1` `(4.1.1a)`
(`main.tex:878`). -/
theorem not_forall_lemma_3_1_right_max_one :
    ¬ ∀ (D : SpatialDomain) (W : DegenerateWeight D) (V : V1a0Space D W)
        (T : ℝ) (hT : 0 < T) (U₀ : StateSpace V),
      W.a D.d * (∫ t in Ioo 0 T, (normalTraceRightCLM V hT U₀ t) ^ 2) ≤
        (1 / (D.d - 1)) * (max 1 W.friedrichsCSq + 2 * T +
          2 * T * max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)) * waveEnergy U₀ := by
  intro hall
  let V := V1a0Space.ofH1a0 SpatialDomain.unitSymm counterexampleLemma31Weight
  obtain ⟨-, ⟨U_R, -, hlt⟩⟩ := exists_counterexample_lemma_3_1_max_one V
  exact not_le.2 hlt (hall _ _ V (1 / 10) (by norm_num) U_R)

end Lemma31Counterexample

end Papers.arxiv_2103_08260
