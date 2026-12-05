module

/- Source paper attribution (adapted work):
   Adapted from Nestor Jara, "Smoothness of class C^2 of nonautonomous linearization without
   spectral conditions", Journal of Dynamics and Differential Equations (2022),
   DOI: 10.1007/s10884-022-10207-5, arXiv:2107.06745 (v1), https://arxiv.org/abs/2107.06745.
   Copyright (c) 2021 Nestor Jara, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5, Disclaimer of Warranties). This file is an AI-generated Lean 4
   formalization adapted from the source work; no endorsement by the original author is implied. -/

public import Papers.arxiv_2107_06745.QuasilinearFlow

/-!
# Global `(c4)`-Free Quasilinear Flows, Duhamel Identities, and Green Integrals

This module develops the `(c4)`-free global flow API and Duhamel variation-of-constants identities
for `quasilinearSol` on `[0, ∞)`, together with the Green-integral bounds, algebraic splitting
identities, and initial-value differentiation formulas used in Section 3 of `arXiv:2107.06745v1`.

## Main declarations

- `Papers.«arxiv-2107.06745».exists_isQuasilinearSolOn_Icc_of_integrable`,
  `Papers.«arxiv-2107.06745».isQuasilinearSolOn_quasilinearSol_of_integrable`,
  `Papers.«arxiv-2107.06745».hasDerivWithinAt_quasilinearSol_of_integrable`,
  `Papers.«arxiv-2107.06745».hasDerivAt_quasilinearSol_of_integrable`,
  `Papers.«arxiv-2107.06745».eq_quasilinearSol_of_isQuasilinearSolOn_of_integrable`,
  `Papers.«arxiv-2107.06745».quasilinearSol_comp_of_integrable`,
  `Papers.«arxiv-2107.06745».norm_quasilinearSol_sub_le_of_integrable`,
  `Papers.«arxiv-2107.06745».continuous_quasilinearSol_state_of_integrable`,
  `Papers.«arxiv-2107.06745».quasilinearSol_eq_duhamel`,
  `Papers.«arxiv-2107.06745».transitionOp_quasilinearSol_eq`:
  `(c4)`-free global quasilinear flow API and Duhamel variation-of-constants identities.
- `Papers.«arxiv-2107.06745».integrableOn_greenOp_apply`,
  `Papers.«arxiv-2107.06745».norm_integral_greenOp_apply_le`,
  `Papers.«arxiv-2107.06745».integral_greenOp_apply_eq`,
  `Papers.«arxiv-2107.06745».hasDerivWithinAt_integral_greenOp_apply`,
  `Papers.«arxiv-2107.06745».integral_greenOp_apply_zero`:
  Green-integral integrability, uniform bounds, algebraic splitting, and IVP differentiation.

## Source correspondence

Corresponds to the Carathéodory/Picard global existence, Duhamel variation-of-constants, and
Green-integral variation-of-constants steps in Section 3 (lines 155–265) of
`main.tex` (`arXiv:2107.06745v1`).
-/

@[expose] public section

open BoundedContinuousFunction Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

/-! ### 1. `(c4)`-Free Global Quasilinear Flow API and Duhamel Formulas -/

section QuasilinearFlowNoC4

private lemma continuous_quasilinearField_ext {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A (max p.1 0) p.2 + f (max p.1 0) p.2) := by
  have hA_ext : Continuous fun t : ℝ ↦ A (max t 0) :=
    hA.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hcA : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A (max p.1 0) p.2 :=
    (hA_ext.comp continuous_fst).clm_apply continuous_snd
  have hcf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f (max p.1 0) p.2 :=
    hf.continuousOn.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
  exact hcA.add hcf

private lemma intervalIntegrable_quasilinear_of_continuousOn {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContinuousOn γ (uIcc s₁ s₂)) :
    IntervalIntegrable (fun s ↦ A s (γ s) + f s (γ s)) volume s₁ s₂ := by
  have hF_cont := continuous_quasilinearField_ext hA hf
  have hsub : uIcc s₁ s₂ ⊆ Ici 0 := fun s hs ↦ (le_min hs₁ hs₂).trans hs.1
  have hc : ContinuousOn (fun s ↦ A (max s 0) (γ s) + f (max s 0) (γ s)) (uIcc s₁ s₂) :=
    hF_cont.continuousOn.comp (continuousOn_id.prodMk hγ) fun s _ ↦ mem_univ _
  exact (hc.congr fun s hs ↦ by simp [max_eq_left (hsub hs)]).intervalIntegrable

private lemma isQuasilinearSolOn_iff_integral_Icc {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {a b τ : ℝ} (ha0 : 0 ≤ a) (hτ : τ ∈ Icc a b) {γ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsQuasilinearSolOn A f (Icc a b) γ ↔
      ContinuousOn γ (Icc a b) ∧
        ∀ t ∈ Icc a b, γ t = γ τ + ∫ s in τ..t, (A s (γ s) + f s (γ s)) := by
  have hF_cont := continuous_quasilinearField_ext hA hf
  constructor
  · intro hγ
    have hcont : ContinuousOn γ (Icc a b) := fun t ht ↦ (hγ t ht).continuousWithinAt
    refine ⟨hcont, fun t ht ↦ ?_⟩
    have hsub : uIcc τ t ⊆ Icc a b := uIcc_subset_Icc hτ ht
    have hint := intervalIntegrable_quasilinear_of_continuousOn hA hf
      (ha0.trans hτ.1) (ha0.trans ht.1) (hcont.mono hsub)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hcont.mono hsub) (fun s hs ↦
        (hγ s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt (le_min hτ.1 ht.1) hs.1)
            (lt_of_lt_of_le hs.2 (max_le hτ.2 ht.2))) |>.hasDerivWithinAt)
      hint
    rw [hftc, add_sub_cancel]
  · rintro ⟨hcont, hint⟩ t ht
    have hcomp : ContinuousOn (fun s ↦ A s (γ s) + f s (γ s)) (Icc a b) :=
      (hF_cont.continuousOn.comp (continuousOn_id.prodMk hcont) fun s _ ↦ mem_univ _).congr
        fun s hs ↦ by simp [max_eq_left (ha0.trans hs.1)]
    have hab : a ≤ b := hτ.1.trans hτ.2
    let g : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ A (projIcc a b hab s) (γ (projIcc a b hab s)) +
        f (projIcc a b hab s) (γ (projIcc a b hab s))
    have hg_cont : Continuous g :=
      hcomp.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
        fun s ↦ (projIcc a b hab s).2
    have hprim := (hg_cont.integral_hasStrictDerivAt τ t).hasDerivAt.const_add (γ τ)
    simp only [g, projIcc_of_mem hab ht] at hprim
    refine hprim.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by
      have hcongr : ∫ r in τ..t, g r = ∫ r in τ..t, (A r (γ r) + f r (γ r)) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          simp [g, projIcc_of_mem hab (uIcc_subset_Icc hτ ht hr)]
      rw [hcongr, ← hint t ht])
    have hcongr : ∫ r in τ..s, g r = ∫ r in τ..s, (A r (γ r) + f r (γ r)) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        simp [g, projIcc_of_mem hab (uIcc_subset_Icc hτ hs hr)]
    rw [hcongr, ← hint s hs]

private lemma exists_picard_Icc_of_small_integral {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {c d' t₀ : ℝ} (hc0 : 0 ≤ c) (ht₀ : t₀ ∈ Icc c d')
    (hv_int : IntegrableOn v (Icc c d'))
    (hsmall : ∫ r in Icc c d', (‖A r‖ + v r) ≤ 1 / 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      IsQuasilinearSolOn A f (Icc c d') γ ∧ γ t₀ = x₀ := by
  have hcd : c ≤ d' := ht₀.1.trans ht₀.2
  have hF_cont := continuous_quasilinearField_ext hA hf
  have hcont_ext (γ : Icc c d' →ᵇ EuclideanSpace ℝ (Fin d)) :
      Continuous fun s : ℝ ↦
        A (max (projIcc c d' hcd s : ℝ) 0) (γ (projIcc c d' hcd s)) +
          f (max (projIcc c d' hcd s : ℝ) 0) (γ (projIcc c d' hcd s)) :=
    hF_cont.comp ((continuous_subtype_val.comp (continuous_projIcc (h := hcd))).prodMk
      (γ.continuous.comp (continuous_projIcc (h := hcd))))
  let Φ : (Icc c d' →ᵇ EuclideanSpace ℝ (Fin d)) →
      (Icc c d' →ᵇ EuclideanSpace ℝ (Fin d)) := fun γ ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ x₀ + ∫ s in t₀..(t : ℝ),
          (A (max (projIcc c d' hcd s : ℝ) 0) (γ (projIcc c d' hcd s)) +
            f (max (projIcc c d' hcd s : ℝ) 0) (γ (projIcc c d' hcd s))),
        continuous_const.add
          ((intervalIntegral.continuous_primitive (fun a b ↦ (hcont_ext γ).intervalIntegrable a b)
            t₀).comp continuous_subtype_val)⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm]
    have hint1 := (hcont_ext γ₁).intervalIntegrable t₀ t (μ := volume)
    have hint2 := (hcont_ext γ₂).intervalIntegrable t₀ t (μ := volume)
    change ‖(x₀ + ∫ s in t₀..(t : ℝ), _) - (x₀ + ∫ s in t₀..(t : ℝ), _)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
    have hw_int : IntegrableOn (fun r ↦ (‖A r‖ + v r) * dist γ₁ γ₂) (Icc c d') :=
      (((hA.mono (fun r (hr : r ∈ Icc c d') ↦ hc0.trans hr.1)).norm.integrableOn_Icc).add
        hv_int).mul_const _
    have hw_nn : ∀ s ∈ Icc c d', 0 ≤ (‖A s‖ + v s) * dist γ₁ γ₂ := fun s hs ↦
      mul_nonneg (add_nonneg (norm_nonneg _) (hf.nonneg_v (hc0.trans hs.1))) dist_nonneg
    have hnorm_le : ∀ s ∈ uIcc t₀ (t : ℝ),
        ‖(A (max (projIcc c d' hcd s : ℝ) 0) (γ₁ (projIcc c d' hcd s)) +
            f (max (projIcc c d' hcd s : ℝ) 0) (γ₁ (projIcc c d' hcd s))) -
          (A (max (projIcc c d' hcd s : ℝ) 0) (γ₂ (projIcc c d' hcd s)) +
            f (max (projIcc c d' hcd s : ℝ) 0) (γ₂ (projIcc c d' hcd s)))‖ ≤
          (‖A s‖ + v s) * dist γ₁ γ₂ := by
      intro s hs
      have hs_mem : s ∈ Icc c d' := uIcc_subset_Icc ht₀ t.2 hs
      have hs0 : 0 ≤ s := hc0.trans hs_mem.1
      rw [projIcc_of_mem hcd hs_mem, max_eq_left hs0]
      have hsub : (A s (γ₁ ⟨s, hs_mem⟩) + f s (γ₁ ⟨s, hs_mem⟩)) -
          (A s (γ₂ ⟨s, hs_mem⟩) + f s (γ₂ ⟨s, hs_mem⟩)) =
          A s (γ₁ ⟨s, hs_mem⟩ - γ₂ ⟨s, hs_mem⟩) +
            (f s (γ₁ ⟨s, hs_mem⟩) - f s (γ₂ ⟨s, hs_mem⟩)) := by
        rw [map_sub]; abel
      rw [hsub]
      calc ‖A s (γ₁ ⟨s, hs_mem⟩ - γ₂ ⟨s, hs_mem⟩) +
              (f s (γ₁ ⟨s, hs_mem⟩) - f s (γ₂ ⟨s, hs_mem⟩))‖
          ≤ ‖A s (γ₁ ⟨s, hs_mem⟩ - γ₂ ⟨s, hs_mem⟩)‖ +
              ‖f s (γ₁ ⟨s, hs_mem⟩) - f s (γ₂ ⟨s, hs_mem⟩)‖ := norm_add_le _ _
        _ ≤ ‖A s‖ * ‖γ₁ ⟨s, hs_mem⟩ - γ₂ ⟨s, hs_mem⟩‖ +
              v s * ‖γ₁ ⟨s, hs_mem⟩ - γ₂ ⟨s, hs_mem⟩‖ :=
              add_le_add ((A s).le_opNorm _) (hf.norm_sub_le hs0 _ _)
        _ = (‖A s‖ + v s) * dist (γ₁ ⟨s, hs_mem⟩) (γ₂ ⟨s, hs_mem⟩) := by
              rw [← add_mul, dist_eq_norm]
        _ ≤ (‖A s‖ + v s) * dist γ₁ γ₂ := by
              gcongr
              · exact add_nonneg (norm_nonneg _) (hf.nonneg_v hs0)
              · exact BoundedContinuousFunction.dist_coe_le_dist _
    have hstep : ‖∫ s in t₀..(t : ℝ),
        ((A (max (projIcc c d' hcd s : ℝ) 0) (γ₁ (projIcc c d' hcd s)) +
            f (max (projIcc c d' hcd s : ℝ) 0) (γ₁ (projIcc c d' hcd s))) -
          (A (max (projIcc c d' hcd s : ℝ) 0) (γ₂ (projIcc c d' hcd s)) +
            f (max (projIcc c d' hcd s : ℝ) 0) (γ₂ (projIcc c d' hcd s))))‖ ≤
        ∫ s in Icc c d', (‖A s‖ + v s) * dist γ₁ γ₂ := by
      have hsub_uIcc : uIcc t₀ (t : ℝ) ⊆ Icc c d' := uIcc_subset_Icc ht₀ t.2
      have hw_uIcc : IntervalIntegrable (fun s ↦ (‖A s‖ + v s) * dist γ₁ γ₂) volume t₀ t :=
        intervalIntegrable_iff.mpr (hw_int.mono_set (uIoc_subset_uIcc.trans hsub_uIcc))
      rcases le_total t₀ (t : ℝ) with htt | htt
      · refine (intervalIntegral.norm_integral_le_of_norm_le htt
          (Eventually.of_forall fun s hs ↦ ?_) hw_uIcc).trans ?_
        · exact hnorm_le s (by rw [uIcc_of_le htt]; exact ⟨hs.1.le, hs.2⟩)
        · rw [intervalIntegral.integral_of_le htt]
          exact setIntegral_mono_set hw_int
            (ae_restrict_of_forall_mem measurableSet_Icc hw_nn)
            (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc ht₀.1 t.2.2 (Ioc_subset_Icc_self hr))
      · rw [intervalIntegral.integral_symm, norm_neg]
        refine (intervalIntegral.norm_integral_le_of_norm_le htt
          (Eventually.of_forall fun s hs ↦ ?_) hw_uIcc.symm).trans ?_
        · exact hnorm_le s (by rw [uIcc_of_ge htt]; exact ⟨hs.1.le, hs.2⟩)
        · rw [intervalIntegral.integral_of_le htt]
          exact setIntegral_mono_set hw_int
            (ae_restrict_of_forall_mem measurableSet_Icc hw_nn)
            (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc t.2.1 ht₀.2 (Ioc_subset_Icc_self hr))
    calc ‖∫ s in t₀..(t : ℝ), _‖ ≤ ∫ s in Icc c d', (‖A s‖ + v s) * dist γ₁ γ₂ := hstep
      _ = (∫ s in Icc c d', (‖A s‖ + v s)) * dist γ₁ γ₂ := integral_mul_const _ _
      _ ≤ (1 / 2) * dist γ₁ γ₂ := by gcongr
  set γ₀ := hΦ_contr.fixedPoint Φ
  have hfix : Φ γ₀ = γ₀ := hΦ_contr.fixedPoint_isFixedPt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ γ₀ (projIcc c d' hcd t)
  have hγ_cont : ContinuousOn γ (Icc c d') :=
    (γ₀.continuous.comp (continuous_projIcc (h := hcd))).continuousOn
  have hγ_init : γ t₀ = x₀ := by
    have hpt := congrArg (fun w : Icc c d' →ᵇ EuclideanSpace ℝ (Fin d) ↦ w ⟨t₀, ht₀⟩) hfix
    simpa [Φ, γ, projIcc_of_mem hcd ht₀] using hpt.symm
  refine ⟨γ, (isQuasilinearSolOn_iff_integral_Icc hA hf hc0 ht₀).mpr ⟨hγ_cont, fun t ht ↦ ?_⟩,
    hγ_init⟩
  have hpt := congrArg (fun w : Icc c d' →ᵇ EuclideanSpace ℝ (Fin d) ↦ w ⟨t, ht⟩) hfix
  have hcongr : ∫ s in t₀..t,
      (A (max (projIcc c d' hcd s : ℝ) 0) (γ₀ (projIcc c d' hcd s)) +
        f (max (projIcc c d' hcd s : ℝ) 0) (γ₀ (projIcc c d' hcd s))) =
      ∫ s in t₀..t, (A s (γ s) + f s (γ s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs_mem : s ∈ Icc c d' := uIcc_subset_Icc ht₀ ht hs
      have hs0 : 0 ≤ s := hc0.trans hs_mem.1
      simp only [γ, projIcc_of_mem hcd hs_mem, max_eq_left hs0]
  dsimp only [γ]
  rw [projIcc_of_mem hcd ht, ← hpt, projIcc_of_mem hcd ht₀]
  have hγ₀_init : γ₀ ⟨t₀, ht₀⟩ = x₀ := by simpa [γ, projIcc_of_mem hcd ht₀] using hγ_init
  rw [hγ₀_init]
  simpa [Φ] using congrArg (x₀ + ·) hcongr

private lemma isQuasilinearSolOn_Icc_glue {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {a m b : ℝ} (ha0 : 0 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ₁ : IsQuasilinearSolOn A f (Icc a m) γ₁)
    (hγ₂ : IsQuasilinearSolOn A f (Icc m b) γ₂)
    (hjoin : γ₁ m = γ₂ m) :
    IsQuasilinearSolOn A f (Icc a b) (fun t ↦ if t ≤ m then γ₁ t else γ₂ t) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ if t ≤ m then γ₁ t else γ₂ t
  have hγ_left : EqOn γ γ₁ (Icc a m) := fun t ht ↦ by simp [γ, ht.2]
  have hγ_right : EqOn γ γ₂ (Icc m b) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [γ, hjoin]
    · simp [γ, not_le.mpr hlt]
  have h1 := (isQuasilinearSolOn_iff_integral_Icc hA hf ha0 ⟨ham, le_rfl⟩).mp hγ₁
  have h2 := (isQuasilinearSolOn_iff_integral_Icc hA hf (ha0.trans ham) ⟨le_rfl, hmb⟩).mp hγ₂
  have hγ_cont : ContinuousOn γ (Icc a b) := by
    have hunion : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc ham hmb).symm
    rw [hunion]
    exact ContinuousOn.union_of_isClosed (h1.1.congr hγ_left)
      (h2.1.congr hγ_right) isClosed_Icc isClosed_Icc
  refine (isQuasilinearSolOn_iff_integral_Icc hA hf ha0 ⟨ham, hmb⟩).mpr ⟨hγ_cont, fun t ht ↦ ?_⟩
  have hγm : γ m = γ₁ m := hγ_left ⟨ham, le_rfl⟩
  change γ t = γ m + ∫ s in m..t, (A s (γ s) + f s (γ s))
  rw [hγm]
  rcases le_or_gt t m with htm | hmt
  · rw [hγ_left ⟨ht.1, htm⟩, h1.2 t ⟨ht.1, htm⟩]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      have hs_mem : s ∈ Icc a m := uIcc_subset_Icc ⟨ham, le_rfl⟩ ⟨ht.1, htm⟩ hs
      rw [hγ_left hs_mem]
  · rw [hγ_right ⟨hmt.le, ht.2⟩, h2.2 t ⟨hmt.le, ht.2⟩, ← hjoin]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      have hs_mem : s ∈ Icc m b := uIcc_subset_Icc ⟨le_rfl, hmb⟩ ⟨hmt.le, ht.2⟩ hs
      rw [hγ_right hs_mem]

/-- Existence of a solution of `y' = A(t) y + f(t, y)` on `[0, b]` passing through `η` at `τ`
without assuming spatial smoothness `(c4)`. -/
theorem exists_isQuasilinearSolOn_Icc_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) (hv_int : IntegrableOn v (Icc 0 b))
    (η : EuclideanSpace ℝ (Fin d)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      IsQuasilinearSolOn A f (Icc 0 b) γ ∧ γ τ = η := by
  have hb : 0 ≤ b := hτ.1.trans hτ.2
  let w : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
  have hw_int : IntegrableOn w (Icc 0 b) :=
    ((hA.mono Icc_subset_Ici_self).norm.integrableOn_Icc).add hv_int
  have hw_uIcc : IntegrableOn w (uIcc 0 b) := by rwa [uIcc_of_le hb]
  have hprim_cont : ContinuousOn (fun t ↦ ∫ r in (0 : ℝ)..t, w r) (Icc 0 b) := by
    simpa only [uIcc_of_le hb] using intervalIntegral.continuousOn_primitive_interval hw_uIcc
  have hprim_uc : UniformContinuousOn (fun t ↦ ∫ r in (0 : ℝ)..t, w r) (Icc 0 b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hprim_cont
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hprim_uc (1 / 2) (by norm_num)
  have hsmall_of_le : ∀ {c d' : ℝ}, 0 ≤ c → c ≤ d' → d' ≤ b → d' - c < δ →
      ∫ r in Icc c d', w r ≤ 1 / 2 := fun {c d'} hc hcd hdb hlt ↦ by
    have hc_mem : c ∈ Icc 0 b := ⟨hc, hcd.trans hdb⟩
    have hd_mem : d' ∈ Icc 0 b := ⟨hc.trans hcd, hdb⟩
    have hdist : dist c d' < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcd)]
      exact hlt
    have hdiff := hδ_unif c hc_mem d' hd_mem hdist
    have hint_w : IntervalIntegrable w volume c d' :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (hw_int.mono_set (Icc_subset_Icc hc hdb))
    have h_eq : (∫ r in (0 : ℝ)..d', w r) - (∫ r in (0 : ℝ)..c, w r) = ∫ r in c..d', w r := by
      have hc0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr
        (hw_int.mono_set (Icc_subset_Icc_right (hcd.trans hdb)))
      exact sub_eq_iff_eq_add'.mpr
        (intervalIntegral.integral_add_adjacent_intervals hc0 hint_w).symm
    have h_Icc : ∫ r in c..d', w r = ∫ r in Icc c d', w r := by
      rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo,
        integral_Icc_eq_integral_Ioo]
    rw [Real.dist_eq, abs_sub_comm] at hdiff
    rw [← h_Icc, ← h_eq]
    exact (le_abs_self _).trans hdiff.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, b / (N + 1 : ℝ) < δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hlt := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hstep : ∀ k ≤ N + 1, ∀ (a : ℝ) (ha : a ∈ Icc 0 b),
      a ≤ (k : ℝ) * (b / (N + 1 : ℝ)) →
      ∀ (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 a) (x₀ : EuclideanSpace ℝ (Fin d)),
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        IsQuasilinearSolOn A f (Icc 0 a) γ ∧ γ t₀ = x₀ := by
    intro k
    induction k with
    | zero =>
      intro _ a ha ha0 t₀ ht₀ x₀
      obtain rfl : a = 0 := le_antisymm (by simpa using ha0) ha.1
      obtain rfl : t₀ = 0 := le_antisymm ht₀.2 ht₀.1
      refine exists_picard_Icc_of_small_integral hA hf le_rfl ⟨le_rfl, le_rfl⟩
        (hv_int.mono_set (Icc_subset_Icc_right hb)) ?_ x₀
      simp
    | succ k ih =>
      intro hk a ha ha_le t₀ ht₀ x₀
      set m : ℝ := min a ((k : ℝ) * (b / (N + 1 : ℝ)))
      have hm_nn : 0 ≤ m := le_min ha.1 (by positivity)
      have hm_le_a : m ≤ a := min_le_left _ _
      have hm_mem : m ∈ Icc 0 b := ⟨hm_nn, hm_le_a.trans ha.2⟩
      have hm_le_k : m ≤ (k : ℝ) * (b / (N + 1 : ℝ)) := min_le_right _ _
      have hsmall_ma : ∫ r in Icc m a, w r ≤ 1 / 2 := by
        refine hsmall_of_le hm_nn hm_le_a ha.2 ?_
        rcases le_or_gt a ((k : ℝ) * (b / (N + 1 : ℝ))) with h_le | h_lt
        · have hma_eq : m = a := min_eq_left h_le
          simpa [hma_eq] using hδ
        · have hma_eq : m = (k : ℝ) * (b / (N + 1 : ℝ)) := min_eq_right h_lt.le
          rw [hma_eq]
          have hsub_le : a - (k : ℝ) * (b / (N + 1 : ℝ)) ≤ b / (N + 1 : ℝ) := by
            push_cast at ha_le
            linarith
          exact hsub_le.trans_lt hN
      rcases le_total t₀ m with htm | hmt
      · obtain ⟨γ₁, hγ₁_sol, hγ₁_init⟩ :=
          ih (Nat.le_of_succ_le hk) m hm_mem hm_le_k t₀ ⟨ht₀.1, htm⟩ x₀
        obtain ⟨γ₂, hγ₂_sol, hγ₂_init⟩ :=
          exists_picard_Icc_of_small_integral hA hf hm_nn ⟨le_rfl, hm_le_a⟩
            (hv_int.mono_set (Icc_subset_Icc hm_nn ha.2)) hsmall_ma (γ₁ m)
        refine ⟨fun t ↦ if t ≤ m then γ₁ t else γ₂ t,
          isQuasilinearSolOn_Icc_glue hA hf le_rfl hm_nn hm_le_a hγ₁_sol hγ₂_sol hγ₂_init.symm,
          ?_⟩
        simp [htm, hγ₁_init]
      · obtain ⟨γ₂, hγ₂_sol, hγ₂_init⟩ :=
          exists_picard_Icc_of_small_integral hA hf hm_nn ⟨hmt, ht₀.2⟩
            (hv_int.mono_set (Icc_subset_Icc hm_nn ha.2)) hsmall_ma x₀
        obtain ⟨γ₁, hγ₁_sol, hγ₁_init⟩ :=
          ih (Nat.le_of_succ_le hk) m hm_mem hm_le_k m ⟨hm_nn, le_rfl⟩ (γ₂ m)
        refine ⟨fun t ↦ if t ≤ m then γ₁ t else γ₂ t,
          isQuasilinearSolOn_Icc_glue hA hf le_rfl hm_nn hm_le_a hγ₁_sol hγ₂_sol hγ₁_init,
          ?_⟩
        rcases hmt.eq_or_lt with rfl | hlt
        · simp [hγ₁_init, hγ₂_init]
        · simp [not_le.mpr hlt, hγ₂_init]
  have hb_eq : b = ((N + 1 : ℕ) : ℝ) * (b / (N + 1 : ℝ)) := by
    push_cast
    field_simp
  exact hstep (N + 1) le_rfl b ⟨hb, le_rfl⟩ hb_eq.le τ hτ η

private lemma isQuasilinearSolOn_quasilinearSol_Icc_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {b τ : ℝ} (hτ : τ ∈ Icc 0 b) (η : EuclideanSpace ℝ (Fin d)) :
    IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η) := by
  have hab : (0 : ℝ) ≤ b := hτ.1.trans hτ.2
  obtain ⟨γ₀, hγ₀_sol, hγ₀_init⟩ :=
    exists_isQuasilinearSolOn_Icc_of_integrable hA hf hτ (hv_loc b hab) η
  have heq : EqOn (quasilinearSol A f τ η) γ₀ (Icc 0 b) := fun t ht ↦ by
    have hex : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
        IsQuasilinearSolOn A f (Icc 0 (max t τ + 1)) γ ∧ γ τ = η :=
      exists_isQuasilinearSolOn_Icc_of_integrable hA hf
        ⟨hτ.1, (le_max_right t τ).trans (by linarith)⟩
        (hv_loc _ (le_trans hτ.1 ((le_max_right t τ).trans (by linarith)))) η
    rw [quasilinearSol_def]
    simp only [dite_eq_left, hex]
    set γt := Classical.choose hex
    have hγt_sol : IsQuasilinearSolOn A f (Icc 0 (max t τ + 1)) γt := (Classical.choose_spec hex).1
    have hγt_init : γt τ = η := (Classical.choose_spec hex).2
    have hsub1 : Icc 0 (min b (max t τ + 1)) ⊆ Icc 0 (max t τ + 1) :=
      Icc_subset_Icc_right (min_le_right _ _)
    have hsub2 : Icc 0 (min b (max t τ + 1)) ⊆ Icc 0 b :=
      Icc_subset_Icc_right (min_le_left _ _)
    have hτ_min : τ ∈ Icc 0 (min b (max t τ + 1)) :=
      ⟨hτ.1, le_min hτ.2 ((le_max_right t τ).trans (by linarith))⟩
    have ht_min : t ∈ Icc 0 (min b (max t τ + 1)) :=
      ⟨ht.1, le_min ht.2 ((le_max_left t τ).trans (by linarith))⟩
    have hu_eq := eqOn_of_isQuasilinearSolOn_Icc hA hf hτ_min
      ((hv_loc b hab).mono_set hsub2)
      (fun s hs ↦ (hγt_sol s (hsub1 hs)).mono hsub1)
      (fun s hs ↦ (hγ₀_sol s (hsub2 hs)).mono hsub2)
      (hγt_init.trans hγ₀_init.symm)
    exact hu_eq ht_min
  intro t ht
  have hd := (hγ₀_sol t ht).congr heq (heq ht)
  simpa only [heq ht] using hd

/-- Global existence of `quasilinearSol A f τ η` as a solution on `[0, ∞)` without `(c4)`,
assuming only local integrability of the Lipschitz factor `v`. -/
theorem isQuasilinearSolOn_quasilinearSol_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    IsQuasilinearSolOn A f (Ici 0) (quasilinearSol A f τ η) := by
  intro t ht
  have hb : τ ∈ Icc 0 (max t τ + 1) := ⟨hτ, (le_max_right t τ).trans (by linarith)⟩
  have hsol := isQuasilinearSolOn_quasilinearSol_Icc_of_integrable hA hf hv_loc hb η
  rcases ht.eq_or_lt with rfl | hpos
  · have hsub : Icc 0 (max 0 τ + 1) ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      Icc_mem_nhdsGE (by linarith [le_max_right (0 : ℝ) τ])
    exact (hsol 0 ⟨le_rfl, by linarith [le_max_right (0 : ℝ) τ]⟩).mono_of_mem_nhdsWithin hsub
  · have hmem : Icc 0 (max t τ + 1) ∈ 𝓝 t :=
      Icc_mem_nhds hpos (lt_of_le_of_lt (le_max_left t τ) (by linarith))
    exact ((hsol t ⟨ht, (le_max_left t τ).trans (by linarith)⟩).hasDerivAt hmem).hasDerivWithinAt

/-- Within-half-line derivative `HasDerivWithinAt` of `quasilinearSol A f τ η` at `t ≥ 0`
without `(c4)`. -/
theorem hasDerivWithinAt_quasilinearSol_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (quasilinearSol A f τ η)
      (A t (quasilinearSol A f τ η t) + f t (quasilinearSol A f τ η t)) (Ici 0) t :=
  isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ η t ht

/-- Interior derivative `HasDerivAt` of `quasilinearSol A f τ η` for `t > 0` without `(c4)`. -/
theorem hasDerivAt_quasilinearSol_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (quasilinearSol A f τ η)
      (A t (quasilinearSol A f τ η t) + f t (quasilinearSol A f τ η t)) t :=
  (hasDerivWithinAt_quasilinearSol_of_integrable hA hf hv_loc hτ ht.le η).hasDerivAt
    (Ici_mem_nhds ht)

/-- Global uniqueness on `[0, ∞)` for `quasilinearSol` without `(c4)`. -/
theorem eq_quasilinearSol_of_isQuasilinearSolOn_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {y : ℝ → EuclideanSpace ℝ (Fin d)} (hy : IsQuasilinearSolOn A f (Ici 0) y)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    y t = quasilinearSol A f τ (y τ) t := by
  set b := max t τ
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_right t τ⟩
  have htb : t ∈ Icc 0 b := ⟨ht, le_max_left t τ⟩
  have hsol_y : IsQuasilinearSolOn A f (Icc 0 b) y := fun s hs ↦
    (hy s hs.1).mono Icc_subset_Ici_self
  have hsol_q : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ (y τ)) := fun s hs ↦
    (isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ (y τ) s hs.1).mono
      Icc_subset_Ici_self
  exact eqOn_of_isQuasilinearSolOn_Icc hA hf hτb (hv_loc b (hτ.trans (le_max_right t τ)))
    hsol_y hsol_q (by simp) htb

/-- Flow cocycle identity `y(t, s, y(s, τ, η)) = y(t, τ, η)` for `t, s, τ ≥ 0` without `(c4)`. -/
theorem quasilinearSol_comp_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t s τ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    quasilinearSol A f s (quasilinearSol A f τ η s) t = quasilinearSol A f τ η t :=
  (eq_quasilinearSol_of_isQuasilinearSolOn_of_integrable hA hf hv_loc
    (isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ η) hs ht).symm

/-- Grönwall Lipschitz estimate for `quasilinearSol` without `(c4)`. -/
theorem norm_quasilinearSol_sub_le_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (η₁ η₂ : EuclideanSpace ℝ (Fin d)) :
    ‖quasilinearSol A f τ η₁ t - quasilinearSol A f τ η₂ t‖ ≤
      ‖η₁ - η₂‖ * Real.exp (∫ r in min t τ..max t τ, (‖A r‖ + v r)) := by
  set b := max t τ
  have hb0 : 0 ≤ b := ht.trans (le_max_left t τ)
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_right t τ⟩
  have htb : t ∈ Icc 0 b := ⟨ht, le_max_left t τ⟩
  have hy₁ : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η₁) := fun s hs ↦
    (isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ η₁ s hs.1).mono
      Icc_subset_Ici_self
  have hy₂ : IsQuasilinearSolOn A f (Icc 0 b) (quasilinearSol A f τ η₂) := fun s hs ↦
    (isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ η₂ s hs.1).mono
      Icc_subset_Ici_self
  have hy₁_int := (isQuasilinearSolOn_iff_integral_Icc hA hf le_rfl hτb).mp hy₁
  have hy₂_int := (isQuasilinearSolOn_iff_integral_Icc hA hf le_rfl hτb).mp hy₂
  let w : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
  have hw_nn : ∀ r ∈ Icc 0 b, 0 ≤ w r := fun r hr ↦ add_nonneg (norm_nonneg _) (hf.nonneg_v hr.1)
  have hw_int : IntegrableOn w (Icc 0 b) :=
    (hA.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc b hb0)
  have hdiff_cont : ContinuousOn (fun s ↦ ‖quasilinearSol A f τ η₁ s - quasilinearSol A f τ η₂ s‖)
      (Icc 0 b) := (hy₁_int.1.sub hy₂_int.1).norm
  have hint_bnd (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Icc 0 b) (hs₂ : s₂ ∈ Icc 0 b) (hle : s₁ ≤ s₂) :
      ‖∫ r in s₁..s₂, ((A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
          (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r)))‖ ≤
        ∫ r in s₁..s₂, w r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun r hr ↦ ?_) ?_
    · have hr0 : 0 ≤ r := hs₁.1.trans hr.1.le
      calc ‖(A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
            (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r))‖
          = ‖A r (quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r) +
              (f r (quasilinearSol A f τ η₁ r) - f r (quasilinearSol A f τ η₂ r))‖ := by
              rw [map_sub]; abel_nf
        _ ≤ ‖A r (quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r)‖ +
              ‖f r (quasilinearSol A f τ η₁ r) - f r (quasilinearSol A f τ η₂ r)‖ :=
              norm_add_le _ _
        _ ≤ ‖A r‖ * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ +
              v r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ :=
              add_le_add ((A r).le_opNorm _) (hf.norm_sub_le hr0 _ _)
        _ = w r * ‖quasilinearSol A f τ η₁ r - quasilinearSol A f τ η₂ r‖ := (add_mul _ _ _).symm
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      exact (hw_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2)).mul_continuousOn
        (hdiff_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2)) isCompact_Icc
  rcases le_total τ t with hτt | htτ
  · have hexp_eq : (∫ r in min t τ..max t τ, (‖A r‖ + v r)) = ∫ r in τ..t, (‖A r‖ + v r) := by
      rw [min_eq_right hτt, max_eq_left hτt]
    rw [hexp_eq]
    have htb_le : t ≤ b := le_max_left t τ
    refine le_mul_exp_of_le_add_integral_Icc_left (norm_nonneg _)
      (hdiff_cont.mono (Icc_subset_Icc hτ htb_le))
      (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ hw_nn r ⟨hτ.trans hr.1, hr.2.trans htb_le⟩)
      (hw_int.mono_set (Icc_subset_Icc hτ htb_le)) (fun s hs ↦ ?_) ⟨hτt, le_rfl⟩
    have hs' : s ∈ Icc 0 b := ⟨hτ.trans hs.1, hs.2.trans htb_le⟩
    have hi1 := intervalIntegrable_quasilinear_of_continuousOn hA hf hτ hs'.1
      (hy₁_int.1.mono (uIcc_subset_Icc hτb hs'))
    have hi2 := intervalIntegrable_quasilinear_of_continuousOn hA hf hτ hs'.1
      (hy₂_int.1.mono (uIcc_subset_Icc hτb hs'))
    have hsub : quasilinearSol A f τ η₁ s - quasilinearSol A f τ η₂ s = (η₁ - η₂) +
        ∫ r in τ..s, ((A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
          (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r))) := by
      rw [hy₁_int.2 s hs', hy₂_int.2 s hs', quasilinearSol_init, quasilinearSol_init,
        intervalIntegral.integral_sub hi1 hi2]
      abel
    rw [hsub]
    exact (norm_add_le _ _).trans (add_le_add_right (hint_bnd τ s hτb hs' hs.1) _)
  · have hexp_eq : (∫ r in min t τ..max t τ, (‖A r‖ + v r)) = ∫ r in t..τ, (‖A r‖ + v r) := by
      rw [min_eq_left htτ, max_eq_right htτ]
    rw [hexp_eq]
    have hτb_le : τ ≤ b := le_max_right t τ
    refine le_mul_exp_of_le_add_integral_Icc_right (norm_nonneg _)
      (hdiff_cont.mono (Icc_subset_Icc ht hτb_le))
      (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ hw_nn r ⟨ht.trans hr.1, hr.2.trans hτb_le⟩)
      (hw_int.mono_set (Icc_subset_Icc ht hτb_le)) (fun s hs ↦ ?_) ⟨le_rfl, htτ⟩
    have hs' : s ∈ Icc 0 b := ⟨ht.trans hs.1, hs.2.trans hτb_le⟩
    have hi1 := intervalIntegrable_quasilinear_of_continuousOn hA hf hs'.1 hτ
      (hy₁_int.1.mono (uIcc_subset_Icc hs' hτb))
    have hi2 := intervalIntegrable_quasilinear_of_continuousOn hA hf hs'.1 hτ
      (hy₂_int.1.mono (uIcc_subset_Icc hs' hτb))
    have hsub : quasilinearSol A f τ η₁ s - quasilinearSol A f τ η₂ s = (η₁ - η₂) -
        ∫ r in s..τ, ((A r (quasilinearSol A f τ η₁ r) + f r (quasilinearSol A f τ η₁ r)) -
          (A r (quasilinearSol A f τ η₂ r) + f r (quasilinearSol A f τ η₂ r))) := by
      have h1 := hy₁_int.2 s hs'
      have h2 := hy₂_int.2 s hs'
      rw [quasilinearSol_init, intervalIntegral.integral_symm s τ] at h1 h2
      rw [h1, h2, intervalIntegral.integral_sub hi1 hi2]
      abel
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add_right (hint_bnd s τ hs' hτb hs.2) _)

/-- Continuous dependence of `η ↦ quasilinearSol A f τ η t` without `(c4)`. -/
theorem continuous_quasilinearSol_state_of_integrable {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    Continuous (fun η ↦ quasilinearSol A f τ η t) := by
  set C := Real.exp (∫ r in min t τ..max t τ, (‖A r‖ + v r))
  exact (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun η₁ η₂ ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm, dist_eq_norm, dist_eq_norm]
    exact norm_quasilinearSol_sub_le_of_integrable hA hf hv_loc hτ ht η₁ η₂).continuous

/-- Duhamel / variation-of-constants formula for `quasilinearSol A f τ η t`:
`y(t, τ, η) = X(t, τ) η + ∫ s in τ..t, X(t, s) f(s, y(s, τ, η))`. -/
theorem quasilinearSol_eq_duhamel {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    quasilinearSol A f τ η t =
      transitionOp A t τ η +
        ∫ s in τ..t, transitionOp A t s (f s (quasilinearSol A f τ η s)) := by
  let y := quasilinearSol A f τ η
  have hy_sol := isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ η
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ transitionOp A t r (y r)
  have hsub : uIcc τ t ⊆ Ici 0 := fun s hs ↦ (le_min hτ ht).trans hs.1
  have hy_cont : ContinuousOn y (uIcc τ t) := fun s hs ↦
    (hy_sol s (hsub hs)).continuousWithinAt.mono hsub
  have hg_cont : ContinuousOn g (uIcc τ t) :=
    ((continuous_transitionOp_snd hA t).continuousOn).clm_apply hy_cont
  have hf_cont : ContinuousOn (fun s ↦ f s (y s)) (uIcc τ t) :=
    hf.continuousOn.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hsub hs, mem_univ _⟩
  have hderiv_cont : ContinuousOn (fun s ↦ transitionOp A t s (f s (y s))) (uIcc τ t) :=
    ((continuous_transitionOp_snd hA t).continuousOn).clm_apply hf_cont
  have hderiv : ∀ s ∈ Ioo (min τ t) (max τ t),
      HasDerivWithinAt g (transitionOp A t s (f s (y s))) (Ioi s) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := (le_min hτ ht).trans hs.1.le
    have hy_deriv : HasDerivAt y (A s (y s) + f s (y s)) s :=
      hasDerivAt_quasilinearSol_of_integrable hA hf hv_loc hτ
        ((le_min hτ ht).trans_lt hs.1) η
    have hX_deriv := hasDerivAt_transitionOp_snd hA t hs0
    refine ((hX_deriv.clm_apply hy_deriv).congr_deriv ?_).hasDerivWithinAt
    simp [map_add]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hg_cont hderiv
    hderiv_cont.intervalIntegrable
  have hg_t : g t = y t := by simp [g]
  have hg_τ : g τ = transitionOp A t τ η := by simp [g, y]
  rw [hg_t, hg_τ] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Rewritten Duhamel identity: `X(τ, t) y(t, τ, η) = η - ∫ s in t..τ, X(τ, s) f(s, y(s, τ, η))`. -/
theorem transitionOp_quasilinearSol_eq {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    transitionOp A τ t (quasilinearSol A f τ η t) =
      η - ∫ s in t..τ, transitionOp A τ s (f s (quasilinearSol A f τ η s)) := by
  have hduh := quasilinearSol_eq_duhamel hA hf hv_loc ht hτ η
  have hcomp := congrArg (transitionOp A τ t) hduh
  have hsub : uIcc τ t ⊆ Ici 0 := fun s hs ↦ (le_min hτ ht).trans hs.1
  have hy_cont : ContinuousOn (quasilinearSol A f τ η) (uIcc τ t) := fun s hs ↦
    ((isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ η s
      (hsub hs)).continuousWithinAt).mono hsub
  have hf_cont : ContinuousOn (fun s ↦ f s (quasilinearSol A f τ η s)) (uIcc τ t) :=
    hf.continuousOn.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hsub hs, mem_univ _⟩
  have hint : IntervalIntegrable
      (fun s ↦ transitionOp A t s (f s (quasilinearSol A f τ η s))) volume τ t :=
    (((continuous_transitionOp_snd hA t).continuousOn).clm_apply hf_cont).intervalIntegrable
  rw [map_add, transitionOp_comp_apply hA τ t τ η, transitionOp_self, ContinuousLinearMap.id_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint] at hcomp
  rw [hcomp, intervalIntegral.integral_symm t τ, ← sub_eq_add_neg]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦
    transitionOp_comp_apply hA τ t s _

end QuasilinearFlowNoC4

/-! ### 2. Green-Integral Variation-of-Constants Identity and IVP -/

section GreenIntegralAPI

/-- Reformulation of `HasBoundedGreenIntegral` at a fixed `t ≥ 0` in terms of `G(t, s)`. -/
lemma integrableOn_greenOp_bound {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ}
    (hG : HasBoundedGreenIntegral A P Q u p)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ‖greenOp A P Q t s‖ * u s) (Ici 0) ∧
      (∫ s in Ici 0, ‖greenOp A P Q t s‖ * u s) ≤ p :=
  (hasBoundedGreenIntegral_iff_greenOp.mp hG) t ht

/-- Integrability of `s ↦ G(t, s) g(s)` on `[0, ∞)` when `g` is continuous on `[0, ∞)` and
bounded in norm by `u` satisfying `(c2)`. -/
theorem integrableOn_greenOp_apply {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG : HasBoundedGreenIntegral A P Q u p)
    {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ greenOp A P Q t s (g s)) (Ici 0) := by
  have hint_norm := (integrableOn_greenOp_bound hG ht).1
  have hmeas_op := aestronglyMeasurable_greenOp_snd hA hPQ t
  have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ici 0)) :=
    hg_cont.aestronglyMeasurable measurableSet_Ici
  have hmeas : AEStronglyMeasurable (fun s ↦ greenOp A P Q t s (g s))
      (volume.restrict (Ici 0)) :=
    (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))).aestronglyMeasurable_comp₂
      hmeas_op hmeas_g
  refine hint_norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact ((greenOp A P Q t s).le_opNorm (g s)).trans
    (mul_le_mul_of_nonneg_left (hg_bound s hs) (norm_nonneg _))

/-- Norm bound `‖∫ s in Ici 0, G(t, s) g(s)‖ ≤ p` for `t ≥ 0` under `(c2)` and `‖g s‖ ≤ u s`. -/
theorem norm_integral_greenOp_apply_le {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ}
    (hG : HasBoundedGreenIntegral A P Q u p)
    (hu : ∀ s ≥ 0, 0 ≤ u s)
    {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ici 0, greenOp A P Q t s (g s)‖ ≤ p := by
  have hint_norm := (integrableOn_greenOp_bound hG ht).1
  have hp_bound := (integrableOn_greenOp_bound hG ht).2
  by_cases hint : IntegrableOn (fun s ↦ greenOp A P Q t s (g s)) (Ici 0)
  · calc ‖∫ s in Ici 0, greenOp A P Q t s (g s)‖
        ≤ ∫ s in Ici 0, ‖greenOp A P Q t s (g s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ici 0, ‖greenOp A P Q t s‖ * u s := by
            refine setIntegral_mono_on hint.norm hint_norm measurableSet_Ici fun s hs ↦ ?_
            exact ((greenOp A P Q t s).le_opNorm (g s)).trans
              (mul_le_mul_of_nonneg_left (hg_bound s hs) (norm_nonneg _))
      _ ≤ p := hp_bound
  · rw [integral_undef hint, norm_zero]
    have hnn : 0 ≤ ∫ s in Ici 0, ‖greenOp A P Q t s‖ * u s :=
      setIntegral_nonneg measurableSet_Ici fun s hs ↦ mul_nonneg (norm_nonneg _) (hu s hs)
    exact hnn.trans hp_bound

/-- Algebraic variation-of-constants splitting identity for `∫ s in Ici 0, G(t, s) g(s)`:
`∫₀^∞ G(t, s) g(s) ds = X(t, 0) (-∫₀^∞ (X(0, s) ∘ Q(s)) g(s) ds + ∫₀^t X(0, s) g(s) ds)`. -/
theorem integral_greenOp_apply_eq {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG : HasBoundedGreenIntegral A P Q u p)
    {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ici 0, greenOp A P Q t s (g s) =
      transitionOp A t 0 (-(∫ s in Ici 0, (transitionOp A 0 s).comp (Q s) (g s)) +
        ∫ s in (0 : ℝ)..t, transitionOp A 0 s (g s)) := by
  have hint_full : IntegrableOn (fun s ↦ greenOp A P Q t s (g s)) (Ici 0) :=
    integrableOn_greenOp_apply hA hPQ hG hg_cont hg_bound ht
  have hint_0 := integrableOn_greenOp_apply hA hPQ hG hg_cont hg_bound le_rfl
  have hunion : Icc 0 t ∪ Ioi t = Ici 0 := Icc_union_Ioi_eq_Ici ht
  have hdisj : Disjoint (Icc 0 t) (Ioi t) :=
    disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2
  have hint_left : IntegrableOn (fun s ↦ greenOp A P Q t s (g s)) (Icc 0 t) :=
    hint_full.mono_set Icc_subset_Ici_self
  have hint_right : IntegrableOn (fun s ↦ greenOp A P Q t s (g s)) (Ioi t) :=
    hint_full.mono_set (fun s hs ↦ ht.trans hs.le)
  have hsplit : ∫ s in Ici 0, greenOp A P Q t s (g s) =
      (∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (g s)) -
        ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (g s) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
    have hcongr1 : ∫ s in Icc 0 t, greenOp A P Q t s (g s) =
        ∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (g s) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp [greenOp_of_le A P Q hs.2]
    have hcongr2 : ∫ s in Ioi t, greenOp A P Q t s (g s) =
        -∫ s in Ioi t, (transitionOp A t s).comp (Q s) (g s) := by
      rw [← MeasureTheory.integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        simp [greenOp_of_lt A P Q hs]
    rw [hcongr1, hcongr2, sub_eq_add_neg]
  have hint_Q_full : IntegrableOn (fun s ↦ (transitionOp A 0 s).comp (Q s) (g s)) (Ici 0) := by
    have hunion0 : Icc (0 : ℝ) 0 ∪ Ioi (0 : ℝ) = Ici 0 := Icc_union_Ioi_eq_Ici le_rfl
    rw [← hunion0, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hcQ : ContinuousOn (fun s ↦ (transitionOp A 0 s).comp (Q s) (g s)) (Icc 0 0) :=
        (((continuous_transitionOp_snd hA 0).continuousOn.clm_comp
          (hPQ.continuousOn_Q hA)).clm_apply hg_cont).mono Icc_subset_Ici_self
      exact hcQ.integrableOn_Icc
    · have hint0' : IntegrableOn (fun s ↦ greenOp A P Q 0 s (g s)) (Ioi 0) :=
        hint_0.mono_set (fun s hs ↦ hs.le)
      exact (hint0'.neg).congr_fun (fun s hs ↦ by simp [greenOp_of_lt A P Q hs]) measurableSet_Ioi
  have hint_Q_left : IntegrableOn (fun s ↦ (transitionOp A 0 s).comp (Q s) (g s)) (Icc 0 t) :=
    hint_Q_full.mono_set Icc_subset_Ici_self
  have hint_Q_right : IntegrableOn (fun s ↦ (transitionOp A 0 s).comp (Q s) (g s)) (Ioi t) :=
    hint_Q_full.mono_set (fun s hs ↦ ht.trans hs.le)
  have hint_X_left : IntegrableOn (fun s ↦ transitionOp A 0 s (g s)) (Icc 0 t) := by
    have hcX : ContinuousOn (fun s ↦ transitionOp A 0 s (g s)) (Icc 0 t) :=
      ((continuous_transitionOp_snd hA 0).continuousOn.clm_apply hg_cont).mono Icc_subset_Ici_self
    exact hcX.integrableOn_Icc
  have hP_eq : ∀ s ∈ Icc 0 t, (transitionOp A t s).comp (P s) (g s) =
      transitionOp A t 0 (transitionOp A 0 s (g s) - (transitionOp A 0 s).comp (Q s) (g s)) := by
    intro s hs
    have hPs : P s = ContinuousLinearMap.id ℝ _ - Q s := eq_sub_of_add_eq (hPQ.add_eq_id hs.1)
    rw [ContinuousLinearMap.comp_apply, hPs, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, map_sub, transitionOp_comp_apply hA t 0 s (g s),
      ContinuousLinearMap.comp_apply, transitionOp_comp_apply hA t 0 s (Q s (g s))]
  have hQ_eq : ∀ s ∈ Ioi t, (transitionOp A t s).comp (Q s) (g s) =
      transitionOp A t 0 ((transitionOp A 0 s).comp (Q s) (g s)) := fun s _ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      transitionOp_comp_apply hA t 0 s (Q s (g s))]
  have hIcc_int : ∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (g s) =
      transitionOp A t 0 ((∫ s in (0 : ℝ)..t, transitionOp A 0 s (g s)) -
        ∫ s in Icc 0 t, (transitionOp A 0 s).comp (Q s) (g s)) := by
    have hsub_int : IntegrableOn
        (fun s ↦ transitionOp A 0 s (g s) - (transitionOp A 0 s).comp (Q s) (g s)) (Icc 0 t) :=
      hint_X_left.sub hint_Q_left
    rw [setIntegral_congr_fun measurableSet_Icc hP_eq,
      ContinuousLinearMap.integral_comp_comm (transitionOp A t 0) hsub_int]
    congr 1
    rw [integral_sub hint_X_left hint_Q_left, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  have hIoi_int : ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (g s) =
      transitionOp A t 0 (∫ s in Ioi t, (transitionOp A 0 s).comp (Q s) (g s)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hQ_eq,
      ContinuousLinearMap.integral_comp_comm (transitionOp A t 0) hint_Q_right]
  rw [hsplit, hIcc_int, hIoi_int, ← map_sub]
  congr 1
  have hQ_sum : (∫ s in Icc 0 t, (transitionOp A 0 s).comp (Q s) (g s)) +
      (∫ s in Ioi t, (transitionOp A 0 s).comp (Q s) (g s)) =
      ∫ s in Ici 0, (transitionOp A 0 s).comp (Q s) (g s) := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hint_Q_left hint_Q_right, hunion]
  rw [← hQ_sum]
  abel

/-- Within-half-line derivative of `t ↦ ∫ s in Ici 0, G(t, s) g(s)` at `t ≥ 0`:
`(d/dt) ∫₀^∞ G(t, s) g(s) ds = A(t) (∫₀^∞ G(t, s) g(s) ds) + g(t)`. -/
theorem hasDerivWithinAt_integral_greenOp_apply {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG : HasBoundedGreenIntegral A P Q u p)
    {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ ∫ s in Ici 0, greenOp A P Q r s (g s))
      (A t (∫ s in Ici 0, greenOp A P Q t s (g s)) + g t) (Ici 0) t := by
  let c₀ : EuclideanSpace ℝ (Fin d) := -(∫ s in Ici 0, (transitionOp A 0 s).comp (Q s) (g s))
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
    c₀ + ∫ s in (0 : ℝ)..r, transitionOp A 0 s (g s)
  have hF_deriv : HasDerivWithinAt F (transitionOp A 0 t (g t)) (Ici 0) t := by
    let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ transitionOp A 0 (max s 0) (g (max s 0))
    have hψ_cont : Continuous ψ := by
      have hX_cont : Continuous (fun s : ℝ ↦ transitionOp A 0 (max s 0)) :=
        (continuous_transitionOp_snd hA 0).comp (continuous_id.max continuous_const)
      have hg_ext : Continuous (fun s : ℝ ↦ g (max s 0)) :=
        hg_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
      exact hX_cont.clm_apply hg_ext
    have hprim := (hψ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c₀
    have hψ_eq : EqOn (fun r ↦ c₀ + ∫ s in (0 : ℝ)..r, ψ s) F (Ici 0) := fun r hr ↦ by
      dsimp only [F]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (uIcc_of_le hr ▸ hs).1
      simp [ψ, max_eq_left hs0]
    have ht_eq : ψ t = transitionOp A 0 t (g t) := by simp [ψ, max_eq_left ht]
    rw [← ht_eq]
    exact hprim.hasDerivWithinAt.congr hψ_eq.symm (hψ_eq ht).symm
  have hX_deriv : HasDerivWithinAt (fun r ↦ transitionOp A r 0)
      ((A t).comp (transitionOp A t 0)) (Ici 0) t :=
    hasDerivWithinAt_transitionOp_fst hA ht 0
  have hprod := hX_deriv.clm_apply hF_deriv
  have heq : EqOn (fun r ↦ transitionOp A r 0 (F r))
      (fun r ↦ ∫ s in Ici 0, greenOp A P Q r s (g s)) (Ici 0) := fun r hr ↦
    (integral_greenOp_apply_eq hA hPQ hG hg_cont hg_bound hr).symm
  refine (hprod.congr heq.symm (heq ht).symm).congr_deriv ?_
  have hval := (integral_greenOp_apply_eq hA hPQ hG hg_cont hg_bound ht).symm
  rw [ContinuousLinearMap.comp_apply, ← hval, transitionOp_comp_symm_apply hA t 0 (g t),
    add_comm]

/-- Value at `t = 0` of `∫ s in Ici 0, G(t, s) g(s)`:
`∫ s in Ici 0, G(0, s) g(s) = -∫ s in Ici 0, (X(0, s) ∘ Q(s)) (g s)`. -/
theorem integral_greenOp_apply_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG : HasBoundedGreenIntegral A P Q u p)
    {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s) :
    ∫ s in Ici 0, greenOp A P Q 0 s (g s) =
      -∫ s in Ici 0, (transitionOp A 0 s).comp (Q s) (g s) := by
  have h := integral_greenOp_apply_eq hA hPQ hG hg_cont hg_bound le_rfl
  simpa using h

end GreenIntegralAPI

end Papers.arxiv_2107_06745

