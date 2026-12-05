module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2103_07989.Preisach.Envelopes

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibrium Classification and Continuum of Endemic Equilibria (Proposition 2)

This submodule builds on `Preisach.Envelopes` to formalize §3.3 and Appendix 6.2 of Dmitrii
Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`), under standard Lean axioms:

- `preisachOp_le_upperEnvelopeR0`, `upperEnvelopeState`, `preisachOp_eq_upperEnvelopeR0_iff`:
  the general output sandwich `R̂¹(I(t)) ≤ R₀(t) ≤ R̂⁰(I(t))` and `L¹(Π)` equality characterization
  `R₀(t) = R̂⁰(I(t))` (`\label{bl}`).
- `isPreisachEquilibrium_infectionFree_unique`: uniqueness in `U` of the infection-free equilibrium
  `E_* = (0, 1, 0)` with `R₀ = R₀^{nat}`.
- `endemicBalanceFn`, `endemicContinuumI`, `endemicContinuumR0`, `endemicContinuumEq`:
  the endemic equilibrium family `E_θ = (I^*_θ, S^*_θ)` (`θ ∈ [0, 1]`), with continuity and strict
  monotonicity in `θ`.
- `exists_compatibleInit_preisachOp_eq_thetaEnvelopeR0`, `exists_isPreisachEquilibrium_endemic_iff`,
  `proposition_two`: exact lift realization of every `E_θ` in `U`, and Proposition 2 proving that
  the endemic equilibria form a non-degenerate closed line segment `segment ℝ E₀ E₁` strictly
  contained in `openSegment ℝ E_{int} E_{nat}`.

## Source correspondence

- Source file: `Paper_copy.tex` (`arXiv:2103.07989v1`).
- Section 3.3 (`\label{preR0}`, `\label{endemic}`, `\label{p1}`):
  `isPreisachEquilibrium_infectionFree_unique`, `endemicContinuumEq`,
  `exists_isPreisachEquilibrium_endemic_iff`, and `proposition_two`.
- Appendix 6.2 & 6.4 (`\label{nonl}`, `\label{nonls}`, `\label{f}`, `\label{bl}`):
  `endemicBalanceFn`, `endemicContinuumI`, `preisachOp_le_upperEnvelopeR0`, and
  `preisachOp_eq_upperEnvelopeR0_iff`.

## Formalization notes

None in this submodule.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_07989

/-! ### 1. General Preisach Output Sandwich and Upper-Envelope Equality (`\label{bl}`) -/

private lemma integrableOn_q_mul_compat {q r : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {i₀ : ℝ}
    (hr : IsCompatibleInit i₀ r) :
    IntegrableOn (fun α ↦ q α * r α) preisachTriangle volume := by
  have := isFiniteMeasure_restrict_preisachTriangle
  refine MeasureTheory.Integrable.of_bound (hq.1.mul hr.1).aestronglyMeasurable (preisachSup q) ?_
  filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α hα
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq.2.1 α hα)]
  rcases (hr.2 α hα).1 with h0 | h1
  · simp [h0, hq.preisachSup_nonneg]
  · simp [h1, hq.le_preisachSup hα]

private lemma integral_q_mul_compat_bounds {q r : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {i₀ : ℝ}
    (hr : IsCompatibleInit i₀ r) :
    (∫ α in preisachUpperSubtriangle i₀, q α) ≤ ∫ α in preisachTriangle, q α * r α ∧
    ∫ α in preisachTriangle, q α * r α ≤
      (∫ α in preisachUpperSubtriangle i₀, q α) + ∫ α in preisachMiddleRect i₀, q α := by
  have hiu := hq.integrableOn.mono_set (preisachUpperSubtriangle_subset i₀)
  have him := hq.integrableOn.mono_set (preisachMiddleRect_subset i₀)
  have hqr := integrableOn_q_mul_compat hq hr
  refine ⟨?_, ?_⟩
  · have h1 : ∫ α in preisachUpperSubtriangle i₀, q α =
        ∫ α in preisachUpperSubtriangle i₀, q α * r α :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_preisachUpperSubtriangle i₀)
        fun α hα ↦ by rw [(hr.2 α hα.1).2.2 hα.2, mul_one]
    rw [h1]
    exact MeasureTheory.setIntegral_mono_set hqr
      ((ae_restrict_mem measurableSet_preisachTriangle).mono fun α hα ↦ by
        rcases (hr.2 α hα).1 with h0 | h1
        · simp [h0]
        · simp [h1, (hq.2.1 α hα).le])
      (Eventually.of_forall (preisachUpperSubtriangle_subset i₀))
  · rw [← MeasureTheory.setIntegral_union (disjoint_preisachUpper_middle i₀)
      (measurableSet_preisachMiddleRect i₀) hiu him, preisachTriangle_eq_union_partition i₀,
      MeasureTheory.setIntegral_union
        ((disjoint_preisachUpper_lower i₀).union_left (disjoint_preisachMiddle_lower i₀))
        (measurableSet_preisachLowerSubtriangle i₀)
        (hqr.mono_set fun _ h ↦ h.elim (fun hx ↦ preisachUpperSubtriangle_subset i₀ hx)
          (fun hx ↦ preisachMiddleRect_subset i₀ hx))
        (hqr.mono_set (preisachLowerSubtriangle_subset i₀))]
    have hlow : ∫ α in preisachLowerSubtriangle i₀, q α * r α = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ by
        rw [(hr.2 α hα.1).2.1 hα.2, mul_zero]
    rw [hlow, add_zero]
    refine MeasureTheory.setIntegral_mono_on
      (hqr.mono_set fun _ h ↦ h.elim (fun hx ↦ preisachUpperSubtriangle_subset i₀ hx)
        (fun hx ↦ preisachMiddleRect_subset i₀ hx))
      (hiu.union him)
      ((measurableSet_preisachUpperSubtriangle i₀).union (measurableSet_preisachMiddleRect i₀))
      fun α hα ↦ ?_
    have hαT : α ∈ preisachTriangle :=
      hα.elim (fun hx ↦ preisachUpperSubtriangle_subset i₀ hx)
        (fun hx ↦ preisachMiddleRect_subset i₀ hx)
    rcases (hr.2 α hαT).1 with h0 | h1
    · simp [h0, (hq.2.1 α hαT).le]
    · simp [h1]

/-- At `t = 0`, any compatible relay state `r₀` produces a reproduction number between
`R̂¹(I(0))` and `R̂⁰(I(0))`. -/
theorem preisachOp_zero_mem_envelopes {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀) :
    lowerEnvelopeR0 Rnat Rint q (I 0) ≤ preisachOp Rnat Rint q r₀ I 0 ∧
    preisachOp Rnat Rint q r₀ I 0 ≤ upperEnvelopeR0 Rnat Rint q (I 0) := by
  have h0 : preisachOp Rnat Rint q r₀ I 0 =
      Rnat - (Rnat - Rint) * ∫ α in preisachTriangle, q α * r₀ α := by
    rw [preisachOp_def]; congr 2
    exact MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle
      fun α hα ↦ by rw [preisachState_zero hα hr₀]
  have hb := integral_q_mul_compat_bounds hq hr₀
  have hdiff := upperEnvelopeR0_sub_lowerEnvelopeR0 Rnat Rint hq (I 0)
  rw [h0]
  refine ⟨?_, ?_⟩
  · rw [upperEnvelopeR0_def] at hdiff; nlinarith [hb.2]
  · rw [upperEnvelopeR0_def]; nlinarith [hb.1]

/-- For all `t ≥ 0` and any continuous input `I` with compatible initial state `r₀`,
`R̂¹(I(t)) ≤ R₀(t) ≤ R̂⁰(I(t))`. -/
theorem preisachOp_le_upperEnvelopeR0 {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    lowerEnvelopeR0 Rnat Rint q (I t) ≤ preisachOp Rnat Rint q r₀ I t ∧
    preisachOp Rnat Rint q r₀ I t ≤ upperEnvelopeR0 Rnat Rint q (I t) := by
  have hcompat_t := isCompatibleInit_preisachState ht hI hr₀
  have hb := integral_q_mul_compat_bounds hq hcompat_t
  have hdiff := upperEnvelopeR0_sub_lowerEnvelopeR0 Rnat Rint hq (I t)
  rw [preisachOp_def]
  refine ⟨?_, ?_⟩
  · rw [upperEnvelopeR0_def] at hdiff; nlinarith [hb.2]
  · rw [upperEnvelopeR0_def]; nlinarith [hb.1]

/-- Canonical upper-envelope relay state `r_α = 1` if `α₂ ≤ i₀`, else `0`. -/
noncomputable def upperEnvelopeState (i₀ : ℝ) (α : ℝ × ℝ) : ℝ := by
  classical
  exact if α.2 ≤ i₀ then 1 else 0

theorem upperEnvelopeState_def (i₀ : ℝ) (α : ℝ × ℝ) :
    upperEnvelopeState i₀ α = by classical exact if α.2 ≤ i₀ then 1 else 0 := by
  rfl

theorem isCompatibleInit_upperEnvelopeState (i₀ : ℝ) :
    IsCompatibleInit i₀ (upperEnvelopeState i₀) := by
  classical
  refine ⟨Measurable.ite (measurableSet_le measurable_snd measurable_const)
    measurable_const measurable_const, fun α hα ↦ ⟨?_, ?_, ?_⟩⟩
  · dsimp [upperEnvelopeState]; split_ifs <;> simp
  · intro hle
    have hnot : ¬ α.2 ≤ i₀ := not_le_of_gt (lt_of_le_of_lt hle hα.2.1)
    simp [upperEnvelopeState, hnot]
  · intro hge
    simp [upperEnvelopeState, hge]

/-- Characterization of equality `R₀(t) = R̂⁰(I(t))` (`\label{bl}`): equality holds iff the relay
state at time `t` agrees with `upperEnvelopeState (I t)` in `L¹(Π)`. -/
theorem preisachOp_eq_upperEnvelopeR0_iff {Rnat Rint : ℝ} (hR : Rint < Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    preisachOp Rnat Rint q r₀ I t = upperEnvelopeR0 Rnat Rint q (I t) ↔
      ∫ α in preisachTriangle, |preisachState r₀ I t α - upperEnvelopeState (I t) α| = 0 := by
  classical
  have hct := isCompatibleInit_preisachState ht hI hr₀
  have hcu := isCompatibleInit_upperEnvelopeState (I t)
  have hqr := integrableOn_q_mul_compat hq hct
  have hqu : IntegrableOn (fun α ↦ q α * upperEnvelopeState (I t) α) preisachTriangle volume :=
    integrableOn_q_mul_compat hq hcu
  have hu_eq : ∫ α in preisachUpperSubtriangle (I t), q α =
      ∫ α in preisachTriangle, q α * upperEnvelopeState (I t) α := by
    rw [← MeasureTheory.integral_indicator (measurableSet_preisachUpperSubtriangle (I t)),
      ← MeasureTheory.integral_indicator measurableSet_preisachTriangle]
    congr 1; ext α
    by_cases hα : α ∈ preisachTriangle
    · by_cases h2 : α.2 ≤ I t
      · have hm : α ∈ preisachUpperSubtriangle (I t) := ⟨hα, h2⟩
        simp [hm, hα, upperEnvelopeState, h2]
      · have hnm : α ∉ preisachUpperSubtriangle (I t) := fun hm ↦ h2 hm.2
        simp [hnm, hα, upperEnvelopeState, h2]
    · have hnm : α ∉ preisachUpperSubtriangle (I t) := fun hm ↦ hα hm.1
      simp [hnm, hα]
  have hpt : ∀ α ∈ preisachTriangle,
      0 ≤ preisachState r₀ I t α - upperEnvelopeState (I t) α := fun α hα ↦ by
    dsimp [upperEnvelopeState]
    split_ifs with h2
    · rw [(hct.2 α hα).2.2 h2, sub_self]
    · rw [sub_zero]; rcases (hct.2 α hα).1 with h0 | h1 <;> linarith
  have hint_diff : IntegrableOn
      (fun α ↦ q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α))
      preisachTriangle volume :=
    (hqr.sub hqu).congr_fun (fun α _ ↦ (mul_sub _ _ _).symm) measurableSet_preisachTriangle
  have hint_abs : IntegrableOn
      (fun α ↦ |preisachState r₀ I t α - upperEnvelopeState (I t) α|)
      preisachTriangle volume :=
    ((integrableOn_of_isCompatibleInit hct).sub (integrableOn_of_isCompatibleInit hcu)).norm
  have hsub_op : upperEnvelopeR0 Rnat Rint q (I t) - preisachOp Rnat Rint q r₀ I t =
      (Rnat - Rint) * ∫ α in preisachTriangle,
        q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α) := by
    rw [upperEnvelopeR0_def, hu_eq, preisachOp_def]
    have h : ∫ α in preisachTriangle,
        q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α) =
        (∫ α in preisachTriangle, q α * preisachState r₀ I t α) -
          ∫ α in preisachTriangle, q α * upperEnvelopeState (I t) α := by
      rw [← MeasureTheory.integral_sub hqr hqu]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle
        fun α _ ↦ mul_sub _ _ _
    rw [h]; ring
  have hnn_q : 0 ≤ᵐ[volume.restrict preisachTriangle]
      fun α ↦ q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α) :=
    (ae_restrict_mem measurableSet_preisachTriangle).mono
      fun α hα ↦ mul_nonneg (hq.2.1 α hα).le (hpt α hα)
  have hnn_a : 0 ≤ᵐ[volume.restrict preisachTriangle]
      fun α ↦ |preisachState r₀ I t α - upperEnvelopeState (I t) α| :=
    Eventually.of_forall fun _ ↦ abs_nonneg _
  constructor
  · intro heq
    have hz : ∫ α in preisachTriangle,
        q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α) = 0 := by
      have h0 : upperEnvelopeR0 Rnat Rint q (I t) - preisachOp Rnat Rint q r₀ I t = 0 := by
        linarith
      rw [hsub_op] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_pos.mpr hR).ne'
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_q hint_diff).mp hz
    refine (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_a hint_abs).mpr ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_preisachTriangle] with α hαz hα
    have hd0 : preisachState r₀ I t α - upperEnvelopeState (I t) α = 0 :=
      (mul_eq_zero.mp hαz).resolve_left (hq.2.1 α hα).ne'
    simp [hd0]
  · intro hz
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_a hint_abs).mp hz
    have hq0 : ∫ α in preisachTriangle,
        q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α) = 0 := by
      refine (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_q hint_diff).mpr ?_
      filter_upwards [hae] with α hαa
      simp [abs_eq_zero.mp hαa]
    rw [hq0, mul_zero] at hsub_op
    linarith

/-! ### 2. Uniqueness of the Infection-Free Equilibrium in `U` -/

/-- Uniqueness of the infection-free equilibrium in `U`: any `u ∈ U` with `u.I₀ = 0` is an
equilibrium iff `u.S₀ = 1`, in which case `u.r₀ = 0` pointwise on `Π`, `dist u E_* = 0`, and
`R₀ = R₀^{nat}`. -/
theorem isPreisachEquilibrium_infectionFree_unique {Rnat Rint ρ : ℝ} (hρ : 0 < ρ)
    (q : ℝ × ℝ → ℝ) (u : PreisachPhasePoint) (hI : u.I₀ = 0) :
    IsPreisachEquilibrium Rnat Rint ρ q u ↔
      u.S₀ = 1 ∧ (∀ α ∈ preisachTriangle, u.r₀ α = 0) ∧
        dist u infectionFreeEquilibrium = 0 ∧
        preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0 = Rnat := by
  rw [isPreisachEquilibrium_iff_infectionFree_of_I_zero hρ q u hI]
  have hr0 : ∀ α ∈ preisachTriangle, u.r₀ α = 0 := fun α hα ↦
    (u.compat.2 α hα).2.1 (hI ▸ hα.1)
  have hR0 : preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0 = Rnat := by
    rw [preisachOp_def]
    have hz : ∫ α in preisachTriangle, q α * preisachState u.r₀ (fun _ ↦ u.I₀) 0 α = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ by
        rw [preisachState_zero hα u.compat, hr0 α hα, mul_zero]
    rw [hz, mul_zero, sub_zero]
  refine ⟨fun hS ↦ ⟨hS, hr0, ?_, hR0⟩, fun h ↦ h.1⟩
  rw [phaseDist_eq, hI, hS]
  have hint : ∫ α in preisachTriangle, |u.r₀ α - infectionFreeEquilibrium.r₀ α| = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ by
      rw [infectionFreeEquilibrium_r₀, hr0 α hα]; simp
  rw [hint, infectionFreeEquilibrium_I₀, infectionFreeEquilibrium_S₀]; simp

/-! ### 3. Continuum of Endemic Equilibria and Proposition 2 (`\label{p1}`) -/

/-- Scalar endemic balance function `f_θ(I) = I - (1 - 1 / R̂^θ(I)) * ρ` (`\label{f}`). -/
noncomputable def endemicBalanceFn (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (θ I : ℝ) : ℝ :=
  I - (1 - 1 / thetaEnvelopeR0 Rnat Rint q θ I) * ρ

theorem endemicBalanceFn_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (θ I : ℝ) :
    endemicBalanceFn Rnat Rint ρ q θ I = I - (1 - 1 / thetaEnvelopeR0 Rnat Rint q θ I) * ρ := by
  rfl

theorem strictMonoOn_endemicBalanceFn_I {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 ≤ ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    StrictMonoOn (endemicBalanceFn Rnat Rint ρ q θ) (Set.Icc 0 1) := by
  intro I₁ h₁ I₂ h₂ hlt
  have hanti := strictAntiOn_thetaEnvelopeR0_I hR hq hθ h₁ h₂ hlt
  have hb₁ := (thetaEnvelopeR0_bounds hR.le hq hθ I₁).1
  have hb₂ := (thetaEnvelopeR0_bounds hR.le hq hθ I₂).1
  have hinv : 1 / thetaEnvelopeR0 Rnat Rint q θ I₁ < 1 / thetaEnvelopeR0 Rnat Rint q θ I₂ :=
    one_div_lt_one_div_of_lt (by linarith) hanti
  rw [endemicBalanceFn_def, endemicBalanceFn_def]
  nlinarith

theorem strictMonoOn_endemicBalanceFn_theta {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {I : ℝ} (hI : I ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun θ ↦ endemicBalanceFn Rnat Rint ρ q θ I) (Set.Icc 0 1) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  have hanti := strictAntiOn_thetaEnvelopeR0_theta hR hq hI trivial trivial hlt
  have hb₂ := (thetaEnvelopeR0_bounds hR.le hq h₂ I).1
  have hinv : 1 / thetaEnvelopeR0 Rnat Rint q θ₁ I < 1 / thetaEnvelopeR0 Rnat Rint q θ₂ I :=
    one_div_lt_one_div_of_lt (by linarith) hanti
  dsimp only
  rw [endemicBalanceFn_def, endemicBalanceFn_def]
  nlinarith

/-- Unique root existence `∃! I ∈ [0, 1], f_θ(I) = 0` for each `θ ∈ [0, 1]`. -/
theorem existsUnique_endemicBalanceFn_eq_zero {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ∃! I : ℝ, I ∈ Set.Icc 0 1 ∧ endemicBalanceFn Rnat Rint ρ q θ I = 0 := by
  have hRnat : 1 < Rnat := hRint.trans hR
  have hcont : ContinuousOn (endemicBalanceFn Rnat Rint ρ q θ) (Set.Icc 0 1) := by
    intro I _
    have hθ_cont : Continuous (thetaEnvelopeR0 Rnat Rint q θ) :=
      (continuous_thetaEnvelopeR0 Rnat Rint hq).comp (continuous_const.prodMk continuous_id)
    have hne : thetaEnvelopeR0 Rnat Rint q θ I ≠ 0 := by
      linarith [(thetaEnvelopeR0_bounds hR.le hq hθ I).1]
    exact (continuousAt_id.sub ((continuousAt_const.sub
      (continuousAt_const.div hθ_cont.continuousAt hne)).mul continuousAt_const)).continuousWithinAt
  have hf0 : endemicBalanceFn Rnat Rint ρ q θ 0 < 0 := by
    have ht0 : thetaEnvelopeR0 Rnat Rint q θ 0 = Rnat := by
      rw [thetaEnvelopeR0_def, lowerEnvelopeR0_zero Rnat Rint hq, upperEnvelopeR0_zero]; ring
    rw [endemicBalanceFn_def, ht0]
    have hlt1 : 1 / Rnat < 1 := (div_lt_one (by linarith)).mpr hRnat
    nlinarith
  have hf1 : 0 < endemicBalanceFn Rnat Rint ρ q θ 1 := by
    have ht1 : thetaEnvelopeR0 Rnat Rint q θ 1 = Rint := by
      rw [thetaEnvelopeR0_def, lowerEnvelopeR0_one, upperEnvelopeR0_one Rnat Rint hq]; ring
    rw [endemicBalanceFn_def, ht1]
    have hpos : 0 < 1 / Rint := div_pos zero_lt_one (by linarith)
    have hle1 : 1 / Rint < 1 := (div_lt_one (by linarith)).mpr hRint
    nlinarith
  obtain ⟨I_star, hI_mem, hI_zero⟩ := intermediate_value_Icc zero_le_one hcont ⟨hf0.le, hf1.le⟩
  refine ⟨I_star, ⟨hI_mem, hI_zero⟩, fun J ⟨hJ_mem, hJ_zero⟩ ↦ ?_⟩
  exact (strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq hθ).injOn hJ_mem hI_mem
    (hJ_zero.trans hI_zero.symm)

/-- Endemic infection coordinate `I^*_θ` (`θ ∈ [0, 1]`), clamped to `[0, 1]` outside `[0, 1]`. -/
noncomputable def endemicContinuumI {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (θ : ℝ) : ℝ :=
  let θ' := max 0 (min 1 θ)
  have hθ' : θ' ∈ Set.Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  Classical.choose (existsUnique_endemicBalanceFn_eq_zero hRint hR hρ hρ₁ hq hθ')

theorem endemicContinuumI_spec {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    endemicContinuumI hRint hR hρ hρ₁ hq θ ∈ Set.Icc 0 1 ∧
    endemicBalanceFn Rnat Rint ρ q θ (endemicContinuumI hRint hR hρ hρ₁ hq θ) = 0 := by
  have hcl : max 0 (min 1 θ) = θ := by rw [min_eq_right hθ.2, max_eq_right hθ.1]
  have hθ' : max 0 (min 1 θ) ∈ Set.Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hs := (Classical.choose_spec
    (existsUnique_endemicBalanceFn_eq_zero hRint hR hρ hρ₁ hq hθ')).1
  have hs1 : endemicContinuumI hRint hR hρ hρ₁ hq θ ∈ Set.Icc 0 1 := hs.1
  have hs2 : endemicBalanceFn Rnat Rint ρ q (max 0 (min 1 θ))
      (endemicContinuumI hRint hR hρ hρ₁ hq θ) = 0 := hs.2
  rw [hcl] at hs2
  exact ⟨hs1, hs2⟩

theorem endemicContinuumI_eq_iff {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ I : ℝ} (hθ : θ ∈ Set.Icc 0 1) (hI : I ∈ Set.Icc 0 1) :
    I = endemicContinuumI hRint hR hρ hρ₁ hq θ ↔
      endemicBalanceFn Rnat Rint ρ q θ I = 0 := by
  have hsp := endemicContinuumI_spec hRint hR hρ hρ₁ hq hθ
  refine ⟨fun h ↦ h ▸ hsp.2, fun hz ↦ ?_⟩
  exact (strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq hθ).injOn hI hsp.1 (hz.trans hsp.2.symm)

/-- Strict bounds `(E_{int}).1 < I^*_θ < (E_{nat}).1` (hence `I^*_θ ∈ (0, 1)`) for `θ ∈ [0, 1]`. -/
theorem endemicContinuumI_strict_bounds {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (endemicEq Rint ρ).1 < endemicContinuumI hRint hR hρ hρ₁ hq θ ∧
    endemicContinuumI hRint hR hρ hρ₁ hq θ < (endemicEq Rnat ρ).1 := by
  set I_star := endemicContinuumI hRint hR hρ hρ₁ hq θ
  have hsp := endemicContinuumI_spec hRint hR hρ hρ₁ hq hθ
  change I_star ∈ Set.Icc 0 1 ∧ endemicBalanceFn Rnat Rint ρ q θ I_star = 0 at hsp
  have hRnat : 1 < Rnat := hRint.trans hR
  have hI_pos : 0 < I_star := by
    refine lt_of_le_of_ne hsp.1.1 fun h0 ↦ ?_
    have hz := hsp.2
    rw [← h0] at hz
    have ht0 : thetaEnvelopeR0 Rnat Rint q θ 0 = Rnat := by
      rw [thetaEnvelopeR0_def, lowerEnvelopeR0_zero Rnat Rint hq, upperEnvelopeR0_zero]; ring
    rw [endemicBalanceFn_def, ht0] at hz
    have hlt1 : 1 / Rnat < 1 := (div_lt_one (by linarith)).mpr hRnat
    nlinarith
  have hI_lt1 : I_star < 1 := by
    refine lt_of_le_of_ne hsp.1.2 fun h1 ↦ ?_
    have hz := hsp.2
    rw [h1] at hz
    have ht1 : thetaEnvelopeR0 Rnat Rint q θ 1 = Rint := by
      rw [thetaEnvelopeR0_def, lowerEnvelopeR0_one, upperEnvelopeR0_one Rnat Rint hq]; ring
    rw [endemicBalanceFn_def, ht1] at hz
    have hpos : 0 < 1 / Rint := div_pos zero_lt_one (by linarith)
    have hlt1 : 1 / Rint < 1 := (div_lt_one (by linarith)).mpr hRint
    nlinarith
  have hsb := envelopeR0_strict_bounds_on_Ioo hR hq ⟨hI_pos, hI_lt1⟩
  have hRθ_lo : Rint < thetaEnvelopeR0 Rnat Rint q θ I_star := by
    rw [thetaEnvelopeR0_def]; nlinarith [hθ.1, hθ.2, hsb.1, hsb.2.1]
  have hRθ_hi : thetaEnvelopeR0 Rnat Rint q θ I_star < Rnat := by
    rw [thetaEnvelopeR0_def]; nlinarith [hθ.1, hθ.2, hsb.2.1, hsb.2.2]
  have hI_eq : I_star = (1 - 1 / thetaEnvelopeR0 Rnat Rint q θ I_star) * ρ := by
    have hz := hsp.2; rw [endemicBalanceFn_def] at hz; linarith
  rw [endemicEq_fst, endemicEq_fst, hI_eq]
  have hinv_lo : 1 / thetaEnvelopeR0 Rnat Rint q θ I_star < 1 / Rint :=
    one_div_lt_one_div_of_lt (by linarith) hRθ_lo
  have hinv_hi : 1 / Rnat < 1 / thetaEnvelopeR0 Rnat Rint q θ I_star :=
    one_div_lt_one_div_of_lt (by linarith) hRθ_hi
  exact ⟨by nlinarith, by nlinarith⟩

theorem endemicContinuumI_mem_Ioo {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    endemicContinuumI hRint hR hρ hρ₁ hq θ ∈ Set.Ioo 0 1 := by
  have hb := endemicContinuumI_strict_bounds hRint hR hρ hρ₁ hq hθ
  have hRnat : 1 < Rnat := hRint.trans hR
  exact ⟨(endemicEq_mem_openPosQuadrant hRint hρ).1.trans hb.1,
    hb.2.trans_le (by
      have h := endemicEq_mem_sirSimplex hRnat.le hρ.le hρ₁
      linarith [h.2.1, h.2.2])⟩

/-- Effective reproduction number `R₀^θ = R̂^θ(I^*_θ)` at `E_θ`. -/
noncomputable def endemicContinuumR0 {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (θ : ℝ) : ℝ :=
  thetaEnvelopeR0 Rnat Rint q θ (endemicContinuumI hRint hR hρ hρ₁ hq θ)

theorem endemicContinuumR0_def {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (θ : ℝ) :
    endemicContinuumR0 hRint hR hρ hρ₁ hq θ =
      thetaEnvelopeR0 Rnat Rint q θ (endemicContinuumI hRint hR hρ hρ₁ hq θ) := by
  rfl

/-- Endemic equilibrium point `E_θ = (I^*_θ, S^*_θ) = ((1 - 1 / R₀^θ) * ρ, 1 / R₀^θ)`
(`\label{endemic}`). -/
noncomputable def endemicContinuumEq {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (θ : ℝ) : ℝ × ℝ :=
  endemicEq (endemicContinuumR0 hRint hR hρ hρ₁ hq θ) ρ

theorem endemicContinuumEq_fst {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (endemicContinuumEq hRint hR hρ hρ₁ hq θ).1 = endemicContinuumI hRint hR hρ hρ₁ hq θ := by
  have hsp := (endemicContinuumI_spec hRint hR hρ hρ₁ hq hθ).2
  rw [endemicBalanceFn_def] at hsp
  dsimp [endemicContinuumEq, endemicContinuumR0]
  linarith

theorem endemicContinuumEq_snd {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (θ : ℝ) :
    (endemicContinuumEq hRint hR hρ hρ₁ hq θ).2 = 1 / endemicContinuumR0 hRint hR hρ hρ₁ hq θ := by
  rfl

theorem endemicContinuumEq_snd_eq_sub_div {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (endemicContinuumEq hRint hR hρ hρ₁ hq θ).2 =
      1 - endemicContinuumI hRint hR hρ hρ₁ hq θ / ρ := by
  have hf := endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ
  dsimp [endemicContinuumEq] at hf
  rw [endemicContinuumEq_snd, ← hf]; field_simp [hρ.ne']; ring

/-- `θ ↦ I^*_θ` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_endemicContinuumI {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    StrictAntiOn (endemicContinuumI hRint hR hρ hρ₁ hq) (Set.Icc 0 1) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  let I₁ := endemicContinuumI hRint hR hρ hρ₁ hq θ₁
  let I₂ := endemicContinuumI hRint hR hρ hρ₁ hq θ₂
  have hs₁ := endemicContinuumI_spec hRint hR hρ hρ₁ hq h₁
  have hs₂ := endemicContinuumI_spec hRint hR hρ hρ₁ hq h₂
  have hI₁_oo := endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ hq h₁
  have hf_pos : 0 < endemicBalanceFn Rnat Rint ρ q θ₂ I₁ := by
    rw [← hs₁.2]
    exact strictMonoOn_endemicBalanceFn_theta hRint hR hρ hq hI₁_oo h₁ h₂ hlt
  by_contra hnot; push Not at hnot
  have hle : endemicBalanceFn Rnat Rint ρ q θ₂ I₁ ≤ endemicBalanceFn Rnat Rint ρ q θ₂ I₂ :=
    (strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq h₂).monotoneOn hs₁.1 hs₂.1 hnot
  linarith [hs₂.2]

/-- `θ ↦ I^*_θ` is continuous on `[0, 1]`. -/
theorem continuousOn_endemicContinuumI {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    ContinuousOn (endemicContinuumI hRint hR hρ hρ₁ hq) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro θ₀ hθ₀ ε hε
  let I₀ := endemicContinuumI hRint hR hρ hρ₁ hq θ₀
  have hI₀_oo := endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ hq hθ₀
  have hs₀ := endemicContinuumI_spec hRint hR hρ hρ₁ hq hθ₀
  let r := min (ε / 2) (min I₀ (1 - I₀))
  have hr_pos : 0 < r := lt_min (half_pos hε) (lt_min hI₀_oo.1 (sub_pos.mpr hI₀_oo.2))
  have hIm_mem : I₀ - r ∈ Set.Icc 0 1 :=
    ⟨by linarith [min_le_right (ε / 2) (min I₀ (1 - I₀)), min_le_left I₀ (1 - I₀)],
      by linarith [hI₀_oo.2]⟩
  have hIp_mem : I₀ + r ∈ Set.Icc 0 1 := ⟨by linarith [hI₀_oo.1],
    by linarith [min_le_right (ε / 2) (min I₀ (1 - I₀)), min_le_right I₀ (1 - I₀)]⟩
  have hfm_neg : endemicBalanceFn Rnat Rint ρ q θ₀ (I₀ - r) < 0 := by
    rw [← hs₀.2]
    exact strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq hθ₀ hIm_mem hs₀.1 (by linarith)
  have hfp_pos : 0 < endemicBalanceFn Rnat Rint ρ q θ₀ (I₀ + r) := by
    rw [← hs₀.2]
    exact strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq hθ₀ hs₀.1 hIp_mem (by linarith)
  have hcontOn_θ : ∀ I : ℝ, ContinuousOn (fun θ ↦ endemicBalanceFn Rnat Rint ρ q θ I)
      (Set.Icc 0 1) := fun I θ hθ ↦ by
    have hc : ContinuousAt (fun s ↦ thetaEnvelopeR0 Rnat Rint q s I) θ :=
      ((continuous_thetaEnvelopeR0 Rnat Rint hq).comp
        (continuous_id.prodMk continuous_const)).continuousAt
    have hne : thetaEnvelopeR0 Rnat Rint q θ I ≠ 0 := by
      linarith [(thetaEnvelopeR0_bounds hR.le hq hθ I).1]
    exact (continuousAt_const.sub ((continuousAt_const.sub
      (continuousAt_const.div hc hne)).mul continuousAt_const)).continuousWithinAt
  obtain ⟨δ₁, hδ₁, hm_ev⟩ := Metric.continuousWithinAt_iff.mp (hcontOn_θ (I₀ - r) θ₀ hθ₀)
    (-endemicBalanceFn Rnat Rint ρ q θ₀ (I₀ - r) / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hp_ev⟩ := Metric.continuousWithinAt_iff.mp (hcontOn_θ (I₀ + r) θ₀ hθ₀)
    (endemicBalanceFn Rnat Rint ρ q θ₀ (I₀ + r) / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ hd ↦ ?_⟩
  have h1 := hm_ev hθ (hd.trans_le (min_le_left _ _))
  have h2 := hp_ev hθ (hd.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h1 h2 ⊢
  have hfm_θ : endemicBalanceFn Rnat Rint ρ q θ (I₀ - r) < 0 := by linarith [(abs_lt.mp h1).2]
  have hfp_θ : 0 < endemicBalanceFn Rnat Rint ρ q θ (I₀ + r) := by linarith [(abs_lt.mp h2).1]
  have hsθ := endemicContinuumI_spec hRint hR hρ hρ₁ hq hθ
  have hlo : I₀ - r < endemicContinuumI hRint hR hρ hρ₁ hq θ := by
    by_contra hle; push Not at hle
    have := (strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq hθ).monotoneOn hsθ.1 hIm_mem hle
    linarith [hsθ.2]
  have hhi : endemicContinuumI hRint hR hρ hρ₁ hq θ < I₀ + r := by
    by_contra hge; push Not at hge
    have := (strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq hθ).monotoneOn hIp_mem hsθ.1 hge
    linarith [hsθ.2]
  have hr_eps : r ≤ ε / 2 := min_le_left _ _
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Compatible relay-state realization: for every `i₀ ∈ [0, 1]` and `θ ∈ [0, 1]`, there exists a
measurable `{0, 1}`-valued initial state `r₀` compatible with `i₀` realizing
`preisachOp Rnat Rint q r₀ (const i₀) 0 = R̂^θ(i₀)`. -/
theorem exists_compatibleInit_preisachOp_eq_thetaEnvelopeR0 (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {i₀ θ : ℝ} (hi₀ : i₀ ∈ Set.Icc 0 1) (hθ : θ ∈ Set.Icc 0 1) :
    ∃ r₀ : (ℝ × ℝ) → ℝ, IsCompatibleInit i₀ r₀ ∧
      preisachOp Rnat Rint q r₀ (fun _ ↦ i₀) 0 = thetaEnvelopeR0 Rnat Rint q θ i₀ := by
  classical
  let slice : ℝ → Set (ℝ × ℝ) := fun c ↦ {α ∈ preisachMiddleRect i₀ | α.1 ≤ c}
  have hslice_meas : ∀ c : ℝ, MeasurableSet (slice c) := fun c ↦
    (measurableSet_preisachMiddleRect i₀).inter (measurableSet_le measurable_fst measurable_const)
  have hslice_sub : ∀ c : ℝ, slice c ⊆ preisachTriangle := fun c _ h ↦ h.1.1
  let G : ℝ → ℝ := fun c ↦ ∫ α in slice c, q α
  have hG_lip : ∀ c₁ c₂ : ℝ, |G c₁ - G c₂| ≤ preisachSup q * |c₁ - c₂| := by
    intro c₁ c₂
    wlog hle : c₁ ≤ c₂ generalizing c₁ c₂
    · rw [abs_sub_comm, abs_sub_comm c₁ c₂]; exact this c₂ c₁ (le_of_not_ge hle)
    let D : Set (ℝ × ℝ) := {α ∈ preisachMiddleRect i₀ | c₁ < α.1 ∧ α.1 ≤ c₂}
    have hD_meas : MeasurableSet D :=
      (measurableSet_preisachMiddleRect i₀).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const))
    have hun : slice c₁ ∪ D = slice c₂ := by
      ext α; simp only [Set.mem_union, slice, D, Set.mem_sep_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans hle⟩) (fun hd ↦ ⟨hd.1, hd.2.2⟩),
        fun ⟨hm, h2⟩ ↦ (le_or_gt α.1 c₁).elim (fun h1 ↦ Or.inl ⟨hm, h1⟩)
          (fun h1 ↦ Or.inr ⟨hm, h1, h2⟩)⟩
    have hdisj : Disjoint (slice c₁) D :=
      Set.disjoint_left.mpr fun _ h1 hd ↦ not_lt_of_ge h1.2 hd.2.1
    have hdiff : G c₂ - G c₁ = ∫ α in D, q α := by
      dsimp [G]
      rw [← hun, MeasureTheory.setIntegral_union hdisj hD_meas
        (hq.integrableOn.mono_set (hslice_sub c₁)) (hq.integrableOn.mono_set fun _ h ↦ h.1.1)]
      ring
    have hD_nn : 0 ≤ ∫ α in D, q α :=
      MeasureTheory.setIntegral_nonneg hD_meas fun α hα ↦ (hq.2.1 α hα.1.1).le
    have hD_box : D ⊆ Set.Ioc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) 1 :=
      fun α hα ↦ ⟨hα.2, ⟨hα.1.1.1.trans hα.1.1.2.1.le, hα.1.1.2.2⟩⟩
    have hD_vol : (volume D).toReal ≤ c₂ - c₁ := by
      have hfin : volume (Set.Ioc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
      calc (volume D).toReal ≤ (volume (Set.Ioc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) 1)).toReal :=
            ENNReal.toReal_mono hfin (measure_mono hD_box)
        _ = c₂ - c₁ := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
              sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, mul_one,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    have hD_le : ∫ α in D, q α ≤ preisachSup q * (c₂ - c₁) :=
      (setIntegral_preisach_le_mul_volume hq hD_meas (fun _ h ↦ h.1.1)).trans
        (mul_le_mul_of_nonneg_left hD_vol hq.preisachSup_nonneg)
    rw [abs_sub_comm, hdiff, abs_of_nonneg hD_nn, abs_sub_comm c₁ c₂,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hD_le
  have hG_cont : ContinuousOn G (Set.Icc (-1) 1) := by
    rw [Metric.continuousOn_iff]; intro x _ ε hε
    let L := preisachSup q + 1
    have hL : 0 < L := by dsimp [L]; linarith [hq.preisachSup_nonneg]
    refine ⟨ε / L, div_pos hε hL, fun y _ hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |G y - G x| ≤ preisachSup q * |y - x| := hG_lip y x
      _ ≤ L * |y - x| := by dsimp [L]; nlinarith [abs_nonneg (y - x)]
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hG_neg1 : G (-1) = 0 := by
    have hemp : slice (-1) = ∅ := by
      ext α; simp only [slice, mem_preisachMiddleRect, mem_preisachTriangle, Set.mem_ofPred,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨h0, _, _⟩, _⟩, hle⟩; linarith
    simp [G, hemp]
  have hG_i0 : G i₀ = ∫ α in preisachMiddleRect i₀, q α := by
    have heq : slice i₀ = preisachMiddleRect i₀ := by
      ext α; simp only [slice, mem_preisachMiddleRect, Set.mem_ofPred]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.1.le⟩⟩
    simp [G, heq]
  have hmid_nn := setIntegral_preisachMiddleRect_nonneg hq i₀
  have htarget_mem : θ * (∫ α in preisachMiddleRect i₀, q α) ∈ Set.Icc (G (-1)) (G i₀) := by
    rw [hG_neg1, hG_i0]
    exact ⟨mul_nonneg hθ.1 hmid_nn, mul_le_of_le_one_left hmid_nn hθ.2⟩
  obtain ⟨c, _, hc_eq⟩ := intermediate_value_Icc (by linarith [hi₀.1] : (-1 : ℝ) ≤ i₀)
    (hG_cont.mono (Set.Icc_subset_Icc_right hi₀.2)) htarget_mem
  let A : Set (ℝ × ℝ) := preisachUpperSubtriangle i₀ ∪ slice c
  have hA_meas : MeasurableSet A :=
    (measurableSet_preisachUpperSubtriangle i₀).union (hslice_meas c)
  let r₀ : (ℝ × ℝ) → ℝ := fun α ↦ if α ∈ A then 1 else 0
  have hr₀_comp : IsCompatibleInit i₀ r₀ := by
    refine ⟨Measurable.ite hA_meas measurable_const measurable_const, fun α hα ↦ ⟨?_, ?_, ?_⟩⟩
    · dsimp [r₀]; split_ifs <;> simp
    · intro hle
      have hn : α ∉ A := by
        rintro (hu | hs)
        · linarith [hu.2, hα.2.1]
        · linarith [hs.1.2.1]
      simp [r₀, hn]
    · intro hge
      have hm : α ∈ A := Or.inl ⟨hα, hge⟩
      simp [r₀, hm]
  refine ⟨r₀, hr₀_comp, ?_⟩
  have hdisj_A : Disjoint (preisachUpperSubtriangle i₀) (slice c) :=
    (disjoint_preisachUpper_middle i₀).mono_right fun _ h ↦ h.1
  have hA_sub : A ⊆ preisachTriangle :=
    fun _ h ↦ h.elim (fun hx ↦ preisachUpperSubtriangle_subset i₀ hx) (fun hx ↦ hslice_sub c hx)
  have hint_r₀ : ∫ α in preisachTriangle, q α * preisachState r₀ (fun _ ↦ i₀) 0 α =
      (∫ α in preisachUpperSubtriangle i₀, q α) + θ * ∫ α in preisachMiddleRect i₀, q α := by
    have h1 : ∫ α in preisachTriangle, q α * preisachState r₀ (fun _ ↦ i₀) 0 α =
        ∫ α in A, q α := by
      rw [← MeasureTheory.integral_indicator measurableSet_preisachTriangle,
        ← MeasureTheory.integral_indicator hA_meas]
      congr 1; ext α
      by_cases hα : α ∈ preisachTriangle
      · rw [Set.indicator_of_mem hα, preisachState_zero hα hr₀_comp]
        by_cases hm : α ∈ A <;> simp [r₀, hm]
      · have hnm : α ∉ A := fun hm ↦ hα (hA_sub hm)
        simp [hα, hnm]
    rw [h1, MeasureTheory.setIntegral_union hdisj_A (hslice_meas c)
      (hq.integrableOn.mono_set (preisachUpperSubtriangle_subset i₀))
      (hq.integrableOn.mono_set (hslice_sub c))]
    dsimp [G] at hc_eq
    rw [hc_eq]
  rw [preisachOp_def, hint_r₀, thetaEnvelopeR0_eq_sub_integral Rnat Rint hq θ i₀]

/-- Exact characterization of endemic equilibrium projections `(I, S)` (`0 < I`) of the
SIR–Preisach system: `(I, S)` lifts to an equilibrium `u ∈ U` iff `(I, S) = E_θ` for some
`θ ∈ [0, 1]`. -/
theorem exists_isPreisachEquilibrium_endemic_iff {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {p : ℝ × ℝ} (hp1 : 0 < p.1) :
    (∃ u : PreisachPhasePoint, IsPreisachEquilibrium Rnat Rint ρ q u ∧ (u.I₀, u.S₀) = p) ↔
      ∃ θ ∈ Set.Icc 0 1, p = endemicContinuumEq hRint hR hρ hρ₁ hq θ := by
  constructor
  · rintro ⟨u, heq, rfl⟩
    let R_u := preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0
    have henv := preisachOp_zero_mem_envelopes hR.le hq (I := fun _ ↦ u.I₀) u.compat
    have hb := envelopeR0_bounds hR.le hq u.I₀
    have hRu_gt1 : 1 < R_u := lt_of_lt_of_le hRint (hb.1.trans henv.1)
    have hRu_ne : R_u ≠ 0 := by linarith
    rw [isPreisachEquilibrium_def] at heq
    have hS_eq : u.S₀ = 1 / R_u := by
      have hfac : R_u * u.S₀ - 1 = 0 := mul_right_cancel₀ hp1.ne' (by linarith [heq.1])
      field_simp [hRu_ne]; linarith
    have hI_eq : u.I₀ = (1 - 1 / R_u) * ρ := by
      have h2 := heq.2
      rw [hS_eq] at h2; field_simp [hRu_ne] at h2 ⊢; linarith
    have huI_lt1 : u.I₀ < 1 := by
      have hinv_pos : 0 < 1 / R_u := div_pos zero_lt_one (by linarith)
      nlinarith [hI_eq]
    have huI_oo : u.I₀ ∈ Set.Ioo 0 1 := ⟨hp1, huI_lt1⟩
    have hstrict := (envelopeR0_strict_bounds_on_Ioo hR hq huI_oo).2.1
    let θ := (upperEnvelopeR0 Rnat Rint q u.I₀ - R_u) /
      (upperEnvelopeR0 Rnat Rint q u.I₀ - lowerEnvelopeR0 Rnat Rint q u.I₀)
    have hden_pos : 0 < upperEnvelopeR0 Rnat Rint q u.I₀ - lowerEnvelopeR0 Rnat Rint q u.I₀ :=
      sub_pos.mpr hstrict
    have hθ_mem : θ ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr henv.2) hden_pos.le,
      (div_le_one hden_pos).mpr (by linarith [henv.1])⟩
    have hRθ_eq : thetaEnvelopeR0 Rnat Rint q θ u.I₀ = R_u := by
      rw [thetaEnvelopeR0_def]
      dsimp [θ]
      field_simp [hden_pos.ne']
      ring
    have hbal : endemicBalanceFn Rnat Rint ρ q θ u.I₀ = 0 := by
      rw [endemicBalanceFn_def, hRθ_eq, hI_eq]; ring
    have huI_eq : u.I₀ = endemicContinuumI hRint hR hρ hρ₁ hq θ :=
      (endemicContinuumI_eq_iff hRint hR hρ hρ₁ hq hθ_mem ⟨hp1.le, huI_lt1.le⟩).mpr hbal
    refine ⟨θ, hθ_mem, Prod.ext ?_ ?_⟩
    · rw [endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ_mem, huI_eq]
    · rw [endemicContinuumEq_snd, hS_eq, endemicContinuumR0_def, ← huI_eq, hRθ_eq]
  · rintro ⟨θ, hθ, rfl⟩
    let I_star := endemicContinuumI hRint hR hρ hρ₁ hq θ
    let R_star := endemicContinuumR0 hRint hR hρ hρ₁ hq θ
    have hI_oo := endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ hq hθ
    obtain ⟨r₀, hr₀_comp, hr₀_op⟩ :=
      exists_compatibleInit_preisachOp_eq_thetaEnvelopeR0 Rnat Rint hq ⟨hI_oo.1.le, hI_oo.2.le⟩ hθ
    have hR_gt1 : 1 < R_star := by
      dsimp [R_star]; rw [endemicContinuumR0_def]
      exact lt_of_lt_of_le hRint (thetaEnvelopeR0_bounds hR.le hq hθ I_star).1
    have hmem_D := endemicEq_mem_sirSimplex hR_gt1.le hρ.le hρ₁
    have hfst : (endemicContinuumEq hRint hR hρ hρ₁ hq θ).1 = I_star :=
      endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ
    let u : PreisachPhasePoint := {
      I₀ := (endemicContinuumEq hRint hR hρ hρ₁ hq θ).1
      S₀ := (endemicContinuumEq hRint hR hρ hρ₁ hq θ).2
      r₀ := r₀
      nonneg_I := hmem_D.1
      nonneg_S := hmem_D.2.1
      sum_le_one := hmem_D.2.2
      compat := hfst.symm ▸ hr₀_comp
    }
    refine ⟨u, ?_, rfl⟩
    rw [isPreisachEquilibrium_def]
    have hop_eq : preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0 = R_star := by
      dsimp [u, R_star]; rw [hfst, hr₀_op, endemicContinuumR0_def]
    rw [hop_eq]
    have hz := normSIRField_endemicEq (R₀ := R_star) (ρ := ρ) (by linarith)
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

private lemma pair_on_rho_line_eq_lineMap {ρ a b x : ℝ} (hρ : 0 < ρ) (hab : a ≠ b) :
    (x, 1 - x / ρ) = AffineMap.lineMap (a, 1 - a / ρ) (b, 1 - b / ρ) ((x - a) / (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  ext <;> simp only [AffineMap.lineMap_apply, vadd_eq_add, Prod.mk_add_mk, vsub_eq_sub,
    Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul] <;> field_simp [hρ.ne', hba] <;> ring

private lemma endemicEq_eq_rho_line {R ρ : ℝ} (hR : R ≠ 0) (hρ : 0 < ρ) :
    endemicEq R ρ = ((endemicEq R ρ).1, 1 - (endemicEq R ρ).1 / ρ) := by
  ext
  · rfl
  · simp only [endemicEq_fst, endemicEq_snd]; field_simp [hR, hρ.ne']; ring

/-- Proposition 2 (`\label{p1}`): under `1 < R₀^{int} < R₀^{nat}`, `0 < ρ ≤ 1`, and
`IsPreisachDensity q`, the endemic equilibrium states `(I, S)` (`0 < I`) of the SIR–Preisach
system form a non-degenerate closed line segment `segment ℝ E₀ E₁` (`E₀ ≠ E₁`) strictly contained
in `openSegment ℝ E_{int} E_{nat}`. -/
theorem proposition_two {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    let E₁ := endemicContinuumEq hRint hR hρ hρ₁ hq 1
    E₁.1 < E₀.1 ∧ E₀ ≠ E₁ ∧
    {p : ℝ × ℝ | 0 < p.1 ∧
      ∃ u : PreisachPhasePoint, IsPreisachEquilibrium Rnat Rint ρ q u ∧ (u.I₀, u.S₀) = p} =
      segment ℝ E₀ E₁ ∧
    segment ℝ E₀ E₁ ⊆ openSegment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) := by
  intro E₀ E₁
  have hRnat : 1 < Rnat := hRint.trans hR
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hI_lt : E₁.1 < E₀.1 := by
    dsimp only [E₀, E₁]
    rw [endemicContinuumEq_fst hRint hR hρ hρ₁ hq h1_mem,
      endemicContinuumEq_fst hRint hR hρ hρ₁ hq h0_mem]
    exact strictAntiOn_endemicContinuumI hRint hR hρ hρ₁ hq h0_mem h1_mem zero_lt_one
  have hne : E₀ ≠ E₁ := fun heq ↦ ne_of_lt hI_lt (congrArg Prod.fst heq.symm)
  have hEθ_line : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      endemicContinuumEq hRint hR hρ hρ₁ hq θ =
        ((endemicContinuumEq hRint hR hρ hρ₁ hq θ).1,
         1 - (endemicContinuumEq hRint hR hρ hρ₁ hq θ).1 / ρ) := fun θ hθ ↦
    Prod.ext rfl (by
      rw [endemicContinuumEq_snd_eq_sub_div hRint hR hρ hρ₁ hq hθ,
        endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ])
  have hseg_eq : endemicContinuumEq hRint hR hρ hρ₁ hq '' Set.Icc 0 1 = segment ℝ E₀ E₁ := by
    ext p
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      set x := (endemicContinuumEq hRint hR hρ hρ₁ hq θ).1
      have hx_eq : x = endemicContinuumI hRint hR hρ hρ₁ hq θ :=
        endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ
      have hx_le : x ≤ E₀.1 := by
        dsimp only [E₀]
        rw [hx_eq, endemicContinuumEq_fst hRint hR hρ hρ₁ hq h0_mem]
        exact (strictAntiOn_endemicContinuumI hRint hR hρ hρ₁ hq).antitoneOn h0_mem hθ hθ.1
      have hx_ge : E₁.1 ≤ x := by
        dsimp only [E₁]
        rw [hx_eq, endemicContinuumEq_fst hRint hR hρ hρ₁ hq h1_mem]
        exact (strictAntiOn_endemicContinuumI hRint hR hρ hρ₁ hq).antitoneOn hθ h1_mem hθ.2
      have ht_mem : (x - E₀.1) / (E₁.1 - E₀.1) ∈ Set.Icc 0 1 := by
        have hneg : E₁.1 - E₀.1 < 0 := sub_neg.mpr hI_lt
        exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le,
          (div_le_one_of_neg hneg).mpr (by linarith)⟩
      rw [hEθ_line θ hθ]
      change (x, 1 - x / ρ) ∈ segment ℝ E₀ E₁
      rw [pair_on_rho_line_eq_lineMap hρ (ne_of_gt hI_lt) (x := x)]
      have hE0 : (E₀.1, 1 - E₀.1 / ρ) = E₀ := (hEθ_line 0 h0_mem).symm
      have hE1 : (E₁.1, 1 - E₁.1 / ρ) = E₁ := (hEθ_line 1 h1_mem).symm
      rw [hE0, hE1]
      exact lineMap_mem_segment ℝ E₀ E₁ ht_mem
    · intro hp_seg
      rw [segment_eq_image_lineMap] at hp_seg
      obtain ⟨t, ht, rfl⟩ := hp_seg
      let x := (1 - t) * E₀.1 + t * E₁.1
      have hx_mem : x ∈ Set.Icc (endemicContinuumI hRint hR hρ hρ₁ hq 1)
          (endemicContinuumI hRint hR hρ hρ₁ hq 0) := by
        rw [← endemicContinuumEq_fst hRint hR hρ hρ₁ hq h1_mem,
          ← endemicContinuumEq_fst hRint hR hρ hρ₁ hq h0_mem]
        change x ∈ Set.Icc E₁.1 E₀.1
        exact ⟨by dsimp [x]; nlinarith [ht.1, ht.2, hI_lt],
          by dsimp [x]; nlinarith [ht.1, ht.2, hI_lt]⟩
      obtain ⟨θ, hθ, hθ_eq⟩ := intermediate_value_Icc' zero_le_one
        (continuousOn_endemicContinuumI hRint hR hρ hρ₁ hq) hx_mem
      refine ⟨θ, hθ, ?_⟩
      rw [hEθ_line θ hθ, endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ, hθ_eq]
      have hE0 := hEθ_line 0 h0_mem
      have hE1 := hEθ_line 1 h1_mem
      change E₀ = (E₀.1, 1 - E₀.1 / ρ) at hE0
      change E₁ = (E₁.1, 1 - E₁.1 / ρ) at hE1
      conv_rhs => rw [hE0, hE1]
      ext <;> simp only [AffineMap.lineMap_apply, vadd_eq_add, Prod.mk_add_mk, vsub_eq_sub,
        Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, x] <;> field_simp [hρ.ne'] <;> ring
  have hset_eq : {p : ℝ × ℝ | 0 < p.1 ∧
      ∃ u : PreisachPhasePoint, IsPreisachEquilibrium Rnat Rint ρ q u ∧ (u.I₀, u.S₀) = p} =
      endemicContinuumEq hRint hR hρ hρ₁ hq '' Set.Icc 0 1 := by
    ext p
    simp only [Set.mem_ofPred, Set.mem_image]
    constructor
    · rintro ⟨hp1, hu⟩
      obtain ⟨θ, hθ, rfl⟩ :=
        (exists_isPreisachEquilibrium_endemic_iff hRint hR hρ hρ₁ hq hp1).mp hu
      exact ⟨θ, hθ, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      have hp1 : 0 < (endemicContinuumEq hRint hR hρ hρ₁ hq θ).1 := by
        rw [endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ]
        exact (endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ hq hθ).1
      exact ⟨hp1, (exists_isPreisachEquilibrium_endemic_iff hRint hR hρ hρ₁ hq hp1).mpr
        ⟨θ, hθ, rfl⟩⟩
  have hmem_open : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      endemicContinuumEq hRint hR hρ hρ₁ hq θ ∈
        openSegment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) := by
    intro θ hθ
    have hsb := endemicContinuumI_strict_bounds hRint hR hρ hρ₁ hq hθ
    have hE_ord : (endemicEq Rint ρ).1 < (endemicEq Rnat ρ).1 := hsb.1.trans hsb.2
    set x := (endemicContinuumEq hRint hR hρ hρ₁ hq θ).1
    have hx_eq : x = endemicContinuumI hRint hR hρ hρ₁ hq θ :=
      endemicContinuumEq_fst hRint hR hρ hρ₁ hq hθ
    have ht_oo : (x - (endemicEq Rint ρ).1) / ((endemicEq Rnat ρ).1 - (endemicEq Rint ρ).1) ∈
        Set.Ioo 0 1 := by
      have hpos : 0 < (endemicEq Rnat ρ).1 - (endemicEq Rint ρ).1 := sub_pos.mpr hE_ord
      rw [hx_eq]
      exact ⟨div_pos (sub_pos.mpr hsb.1) hpos, (div_lt_one hpos).mpr (by linarith [hsb.2])⟩
    rw [hEθ_line θ hθ]
    change (x, 1 - x / ρ) ∈ openSegment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ)
    rw [pair_on_rho_line_eq_lineMap hρ hE_ord.ne (x := x),
      ← endemicEq_eq_rho_line (by linarith) hρ, ← endemicEq_eq_rho_line (by linarith) hρ]
    exact lineMap_mem_openSegment ℝ _ _ ht_oo
  refine ⟨hI_lt, hne, hset_eq.trans hseg_eq, ?_⟩
  exact (convex_openSegment (𝕜 := ℝ) (endemicEq Rint ρ) (endemicEq Rnat ρ)).segment_subset
    (hmem_open 0 h0_mem) (hmem_open 1 h1_mem)

end Papers.arxiv_2103_07989

end
