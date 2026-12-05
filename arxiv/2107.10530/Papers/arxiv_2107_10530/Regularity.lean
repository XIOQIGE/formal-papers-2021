module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Interior Regularity and Continuous Flux Extension for Traveling Waves

This module proves the interior `C²` and classical ODE regularity of weak traveling waves away from
degeneracies of `D` and establishes the continuous extension `𝒱` of `D(φ) φ'` across isolated
degeneracies together with its vanishing plateau-boundary limits (Lemma 3.1) for Diego Berti,
Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction equations with sign-changing
diffusivity and bistable reaction term* (`arXiv:2107.10530v1`, Sections 2–3).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **Section 2 interior regularity**: `unitIntervalC1Ext`, `hasDerivAt_unitIntervalC1Ext`,
  `contDiff_unitIntervalC1Ext`, `contDiffOn_two_of_isTravelingWave_ne_zero`,
  `hasDerivAt_flux_of_isTravelingWave_ne_zero`, `isClassicalTWOn_of_isTravelingWave_ne_zero`.
* **Plateau thresholds and continuous flux extension**: `plateauOneEnd`, `plateauZeroStart`,
  `globalTW_flux_continuousExtension`, `wavefront_flux_continuousExtension`,
  `wavefront_flux_tendsto_zero`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 2 (line 333, interior `C²` and classical regularity where `D(φ) ≠ 0`):
    `contDiffOn_two_of_isTravelingWave_ne_zero`, `isClassicalTWOn_of_isTravelingWave_ne_zero`.
  - Section 3 (``, ``, ``):
    `plateauOneEnd`, `plateauZeroStart`, `wavefront_flux_continuousExtension`,
    `wavefront_flux_tendsto_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Interior Regularity Away from `D(φ) = 0` -/

section InteriorRegularity

/-- Canonical affine `C¹(ℝ)` extension of `F : ℝ → ℝ` outside `[0, 1]`, matching its one-sided
derivatives within `[0, 1]` at `0` and `1`. -/
def unitIntervalC1Ext (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then F 0 + derivWithin F (Icc 0 1) 0 * u
  else if u ≤ 1 then F u
  else F 1 + derivWithin F (Icc 0 1) 1 * (u - 1)

theorem unitIntervalC1Ext_of_mem_Icc (F : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    unitIntervalC1Ext F u = F u := by
  simp [unitIntervalC1Ext, not_lt.mpr hu.1, hu.2]

private lemma unitIntervalC1Ext_of_neg (F : ℝ → ℝ) {u : ℝ} (hu : u < 0) :
    unitIntervalC1Ext F u = F 0 + derivWithin F (Icc 0 1) 0 * u := by
  simp [unitIntervalC1Ext, hu]

private lemma unitIntervalC1Ext_of_gt_one (F : ℝ → ℝ) {u : ℝ} (hu : 1 < u) :
    unitIntervalC1Ext F u = F 1 + derivWithin F (Icc 0 1) 1 * (u - 1) := by
  simp [unitIntervalC1Ext, show ¬ u < 0 by linarith, not_le.mpr hu]

private lemma unitIntervalC1Ext_of_nonpos (F : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    unitIntervalC1Ext F u = F 0 + derivWithin F (Icc 0 1) 0 * u := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp [unitIntervalC1Ext_of_mem_Icc F (left_mem_Icc.mpr zero_le_one)]
  · exact unitIntervalC1Ext_of_neg F hlt

private lemma unitIntervalC1Ext_of_one_le (F : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    unitIntervalC1Ext F u = F 1 + derivWithin F (Icc 0 1) 1 * (u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp [unitIntervalC1Ext_of_mem_Icc F (right_mem_Icc.mpr zero_le_one)]
  · exact unitIntervalC1Ext_of_gt_one F hlt

/-- Pointwise derivative of `unitIntervalC1Ext F` on `ℝ` when `F ∈ C¹([0, 1])`. -/
theorem hasDerivAt_unitIntervalC1Ext {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc 0 1)) (u : ℝ) :
    HasDerivAt (unitIntervalC1Ext F)
      (derivWithin F (Icc 0 1) (projIcc 0 1 zero_le_one u)) u := by
  have hdiff := hF.differentiableOn one_ne_zero
  have haf0 : ∀ x, HasDerivAt (fun t : ℝ ↦ F 0 + derivWithin F (Icc 0 1) 0 * t)
      (derivWithin F (Icc 0 1) 0) x := fun x ↦
    (((hasDerivAt_id x).const_mul _).const_add _).congr_deriv (by simp)
  have haf1 : ∀ x, HasDerivAt (fun t : ℝ ↦ F 1 + derivWithin F (Icc 0 1) 1 * (t - 1))
      (derivWithin F (Icc 0 1) 1) x := fun x ↦
    ((((hasDerivAt_id x).sub_const 1).const_mul _).const_add _).congr_deriv (by simp)
  by_cases hneg : u < 0
  · rw [show (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = 0 from
      congrArg Subtype.val (projIcc_of_le_left zero_le_one hneg.le)]
    exact (haf0 u).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hneg) fun _ hx ↦ unitIntervalC1Ext_of_neg F hx)
  · by_cases hgt : 1 < u
    · rw [show (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = 1 from
        congrArg Subtype.val (projIcc_of_right_le zero_le_one hgt.le)]
      exact (haf1 u).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt) fun _ hx ↦ unitIntervalC1Ext_of_gt_one F hx)
    · have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hneg, not_lt.mp hgt⟩
      rw [show (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u from
        congrArg Subtype.val (projIcc_of_mem zero_le_one hu_mem)]
      rcases eq_or_lt_of_le hu_mem.1 with rfl | h0
      · have hL : HasDerivWithinAt (unitIntervalC1Ext F) (derivWithin F (Icc 0 1) 0) (Iic 0) 0 :=
          (haf0 0).hasDerivWithinAt.congr (fun _ hx ↦ unitIntervalC1Ext_of_nonpos F hx)
            (unitIntervalC1Ext_of_nonpos F le_rfl)
        have hR : HasDerivWithinAt (unitIntervalC1Ext F) (derivWithin F (Icc 0 1) 0) (Ici 0) 0 :=
          ((hdiff 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.congr
            (fun _ hx ↦ unitIntervalC1Ext_of_mem_Icc F hx)
            (unitIntervalC1Ext_of_mem_Icc F
              (left_mem_Icc.mpr zero_le_one))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
        simpa [Iic_union_Ici] using hL.union hR
      · rcases eq_or_lt_of_le hu_mem.2 with rfl | h1
        · have hL : HasDerivWithinAt (unitIntervalC1Ext F)
              (derivWithin F (Icc 0 1) 1) (Iic 1) 1 :=
            ((hdiff 1 (right_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.congr
              (fun _ hx ↦ unitIntervalC1Ext_of_mem_Icc F hx)
              (unitIntervalC1Ext_of_mem_Icc F
                (right_mem_Icc.mpr zero_le_one))).mono_of_mem_nhdsWithin
                (Icc_mem_nhdsLE zero_lt_one)
          have hR : HasDerivWithinAt (unitIntervalC1Ext F)
              (derivWithin F (Icc 0 1) 1) (Ici 1) 1 :=
            (haf1 1).hasDerivWithinAt.congr (fun _ hx ↦ unitIntervalC1Ext_of_one_le F hx)
              (unitIntervalC1Ext_of_one_le F le_rfl)
          simpa [Iic_union_Ici] using hL.union hR
        · exact ((hdiff u hu_mem).hasDerivWithinAt.congr
            (fun _ hx ↦ unitIntervalC1Ext_of_mem_Icc F hx)
            (unitIntervalC1Ext_of_mem_Icc F hu_mem)).hasDerivAt (Icc_mem_nhds h0 h1)

/-- Global `C¹` regularity of `unitIntervalC1Ext F` when `F ∈ C¹([0, 1])`. -/
theorem contDiff_unitIntervalC1Ext {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc 0 1)) :
    ContDiff ℝ 1 (unitIntervalC1Ext F) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_unitIntervalC1Ext hF u).differentiableAt, ?_⟩
  have hcont_d : ContinuousOn (derivWithin F (Icc 0 1)) (Icc 0 1) :=
    hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  rw [show deriv (unitIntervalC1Ext F) =
      fun u ↦ derivWithin F (Icc 0 1) (projIcc 0 1 zero_le_one u) from
    funext fun u ↦ (hasDerivAt_unitIntervalC1Ext hF u).deriv]
  exact hcont_d.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun u ↦ (projIcc 0 1 zero_le_one u).2

private lemma uIcc_subset_Ioo_of_mem {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b :=
  fun _ hz ↦ ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hx.2 hy.2)⟩

/-- On any open interval `(a, b)`, the weak traveling-wave identity implies that
`D(φ) φ' =ᵐ C + f(φ) - c φ - ∫ g(φ)` and `A(φ)` has classical derivative
`C + f(φ) - c φ - ∫ g(φ)` everywhere on `(a, b)`. -/
theorem exists_const_flux_primitive_deriv_on_Ioo {f D g : ℝ → ℝ} {a b c : ℝ} {φ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hab : a < b)
    (htw : IsTravelingWave f D g (Ioo a b) c φ) :
    ∃ C : ℝ,
      let ξ₀ := (a + b) / 2
      let W : ℝ → ℝ := fun ξ ↦ C + f (φ ξ) - c * φ ξ - ∫ s in ξ₀..ξ, g (φ s)
      ContinuousOn W (Ioo a b) ∧
      (fun ξ ↦ D (φ ξ) * deriv φ ξ) =ᵐ[volume.restrict (Ioo a b)] W ∧
      (∀ ξ ∈ Ioo a b, HasDerivAt (fun t ↦ ∫ s in ξ₀..t, g (φ s)) (g (φ ξ)) ξ) ∧
      ∀ ξ ∈ Ioo a b, HasDerivAt (fun t ↦ diffusivityPrimitive D (φ t)) (W ξ) ξ := by
  let ξ₀ : ℝ := (a + b) / 2
  have hξ₀ : ξ₀ ∈ Ioo a b := ⟨by dsimp [ξ₀]; linarith, by dsimp [ξ₀]; linarith⟩
  have hgφ : ContinuousOn (fun ξ ↦ g (φ ξ)) (Ioo a b) :=
    hg.comp htw.continuousOn fun ξ hξ ↦ htw.mem_Icc hξ
  have hfφ : ContinuousOn (fun ξ ↦ f (φ ξ)) (Ioo a b) :=
    hf.comp htw.continuousOn fun ξ hξ ↦ htw.mem_Icc hξ
  let G : ℝ → ℝ := fun ξ ↦ ∫ s in ξ₀..ξ, g (φ s)
  have hG_deriv : ∀ ξ ∈ Ioo a b, HasDerivAt G (g (φ ξ)) ξ := fun ξ hξ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hgφ.mono (uIcc_subset_Ioo_of_mem hξ₀ hξ)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hgφ ξ hξ)
      (hgφ.continuousAt (isOpen_Ioo.mem_nhds hξ))
  have hG_cont : ContinuousOn G (Ioo a b) :=
    fun ξ hξ ↦ (hG_deriv ξ hξ).continuousAt.continuousWithinAt
  let U : ℝ → ℝ := fun ξ ↦ D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ + G ξ
  have hU_loc : LocallyIntegrableOn U (Ioo a b) volume :=
    ((htw.locallyIntegrableOn.sub (hfφ.locallyIntegrableOn measurableSet_Ioo)).add
      ((continuousOn_const.mul htw.continuousOn).locallyIntegrableOn measurableSet_Ioo)).add
      (hG_cont.locallyIntegrableOn measurableSet_Ioo)
  have hU_pair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ ξ, deriv ψ ξ • U ξ = 0 := by
    intro ψ hψ hsupp
    have hcs : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
    have hne : (tsupport ψ ∪ {ξ₀}).Nonempty := ⟨ξ₀, mem_union_right _ (mem_singleton ξ₀)⟩
    have hK : IsCompact (tsupport ψ ∪ {ξ₀}) := hcs.union isCompact_singleton
    have hKsub : tsupport ψ ∪ {ξ₀} ⊆ Ioo a b :=
      union_subset hsupp (singleton_subset_iff.mpr hξ₀)
    obtain ⟨p, hp_mem, hp_min⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨q, hq_mem, hq_max⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
    have hp_ab : p ∈ Ioo a b := hKsub hp_mem
    have hq_ab : q ∈ Ioo a b := hKsub hq_mem
    let a' := (a + p) / 2
    let b' := (q + b) / 2
    have ha'_mem : a' ∈ Ioo a b := ⟨by dsimp [a']; linarith [hp_ab.1],
      by dsimp [a']; linarith [hp_ab.2]⟩
    have hb'_mem : b' ∈ Ioo a b := ⟨by dsimp [b']; linarith [hq_ab.1],
      by dsimp [b']; linarith [hq_ab.2]⟩
    have hab' : a' < b' := by have : p ≤ q := hp_min hq_mem; dsimp [a', b']; linarith
    have hsub' : tsupport ψ ⊆ Ioo a' b' := fun x hx ↦ by
      have : p ≤ x := hp_min (mem_union_left _ hx)
      have : x ≤ q := hq_max (mem_union_left _ hx)
      exact ⟨by dsimp [a']; linarith [hp_ab.1], by dsimp [b']; linarith [hq_ab.2]⟩
    have hψ_a' : ψ a' = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsub' h).1.ne rfl
    have hψ_b' : ψ b' = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsub' h).2.ne rfl
    have hIcc_sub : uIcc a' b' ⊆ Ioo a b := uIcc_subset_Ioo_of_mem ha'_mem hb'_mem
    have hibp : ∫ ξ in a'..b', G ξ * deriv ψ ξ = - ∫ ξ in a'..b', g (φ ξ) * ψ ξ := by
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x hx ↦ hG_deriv x (hIcc_sub hx))
        (fun x _ ↦ (hψ.contDiffAt.differentiableAt (by simp)).hasDerivAt)
        (hgφ.mono hIcc_sub).intervalIntegrable
        ((hψ.continuous_deriv (by simp)).intervalIntegrable a' b')]
      simp [hψ_a', hψ_b']
    have hsupp_dψ : tsupport (deriv ψ) ⊆ Ioo a' b' := tsupport_deriv_subset.trans hsub'
    have hGψ'_glob : ∫ ξ, G ξ * deriv ψ ξ = ∫ ξ in a'..b', G ξ * deriv ψ ξ := by
      rw [intervalIntegral.integral_of_le hab'.le,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hx' : x ∉ tsupport (deriv ψ) := fun h ↦
        hx (mem_Ioc.mpr ⟨(hsupp_dψ h).1, (hsupp_dψ h).2.le⟩)
      simp [image_eq_zero_of_notMem_tsupport hx']
    have hgψ_glob : ∫ ξ, g (φ ξ) * ψ ξ = ∫ ξ in a'..b', g (φ ξ) * ψ ξ := by
      rw [intervalIntegral.integral_of_le hab'.le,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hx' : x ∉ tsupport ψ := fun h ↦
        hx (mem_Ioc.mpr ⟨(hsub' h).1, (hsub' h).2.le⟩)
      simp [image_eq_zero_of_notMem_tsupport hx']
    have hweak := htw.weak_eq hψ hcs hsupp
    have hint1 : Integrable (fun ξ ↦ (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ) := by
      have hloc1 : LocallyIntegrableOn
          (fun ξ ↦ D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) (Ioo a b) :=
        (htw.locallyIntegrableOn.sub (hfφ.locallyIntegrableOn measurableSet_Ioo)).add
          ((continuousOn_const.mul htw.continuousOn).locallyIntegrableOn measurableSet_Ioo)
      have := _root_.TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
        ⟨deriv ψ, (contDiff_infty_iff_deriv.mp hψ).2, hcs.deriv,
          tsupport_deriv_subset.trans hsupp⟩ hloc1
      simpa [mul_comm] using this
    have hint2 : Integrable (fun ξ ↦ g (φ ξ) * ψ ξ) := by
      have := _root_.TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
        ⟨ψ, hψ, hcs, hsupp⟩ (hgφ.locallyIntegrableOn (μ := volume) measurableSet_Ioo)
      simpa [mul_comm] using this
    have hint3 : Integrable (fun ξ ↦ G ξ * deriv ψ ξ) := by
      have := _root_.TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
        ⟨deriv ψ, (contDiff_infty_iff_deriv.mp hψ).2, hcs.deriv,
          tsupport_deriv_subset.trans hsupp⟩
        (hG_cont.locallyIntegrableOn (μ := volume) measurableSet_Ioo)
      simpa [mul_comm] using this
    have hweak' : ∫ ξ, (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ =
        ∫ ξ, g (φ ξ) * ψ ξ := by
      rwa [integral_sub hint1 hint2, sub_eq_zero] at hweak
    have heq_integrand : (fun ξ ↦ deriv ψ ξ • U ξ) =
        fun ξ ↦ (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ + G ξ * deriv ψ ξ := by
      ext ξ; simp only [U, smul_eq_mul]; ring
    rw [heq_integrand, integral_add hint1 hint3, hweak', hGψ'_glob, hgψ_glob, hibp, add_neg_cancel]
  obtain ⟨C, hC⟩ := hU_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hU_pair
  let W : ℝ → ℝ := fun ξ ↦ C + f (φ ξ) - c * φ ξ - G ξ
  have hW_cont : ContinuousOn W (Ioo a b) :=
    (((continuousOn_const.add hfφ).sub (continuousOn_const.mul htw.continuousOn)).sub hG_cont)
  have hflux_ae : (fun ξ ↦ D (φ ξ) * deriv φ ξ) =ᵐ[volume.restrict (Ioo a b)] W := by
    filter_upwards [hC] with ξ hξ; dsimp [U, W] at hξ ⊢; linarith
  refine ⟨C, hW_cont, hflux_ae, hG_deriv, fun ξ hξ ↦ ?_⟩
  have hprim_eq : ∀ t ∈ Ioo a b,
      diffusivityPrimitive D (φ t) - diffusivityPrimitive D (φ ξ₀) = ∫ s in ξ₀..t, W s := by
    intro t ht
    rcases le_total ξ₀ t with hle | hge
    · rw [htw.primitive_sub_eq hξ₀ ht hle (Icc_subset_Ioo hξ₀.1 ht.2)]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hle]
      filter_upwards [ae_imp_of_ae_restrict hflux_ae] with s hs hs_mem
      exact hs ⟨lt_of_lt_of_le hξ₀.1 hs_mem.1.le, lt_of_le_of_lt hs_mem.2 ht.2⟩
    · have h1 := htw.primitive_sub_eq ht hξ₀ hge (Icc_subset_Ioo ht.1 hξ₀.2)
      have h2 : ∫ s in t..ξ₀, D (φ s) * deriv φ s = ∫ s in t..ξ₀, W s := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hge]
        filter_upwards [ae_imp_of_ae_restrict hflux_ae] with s hs hs_mem
        exact hs ⟨lt_of_lt_of_le ht.1 hs_mem.1.le, lt_of_le_of_lt hs_mem.2 hξ₀.2⟩
      rw [intervalIntegral.integral_symm t ξ₀]
      linarith
  have hW_deriv : HasDerivAt (fun t ↦ diffusivityPrimitive D (φ ξ₀) + ∫ s in ξ₀..t, W s)
      (W ξ) ξ := by
    have hint : IntervalIntegrable W volume ξ₀ ξ :=
      (hW_cont.mono (uIcc_subset_Ioo_of_mem hξ₀ hξ)).intervalIntegrable
    simpa using (intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hW_cont ξ hξ)
      (hW_cont.continuousAt (isOpen_Ioo.mem_nhds hξ))).const_add (diffusivityPrimitive D (φ ξ₀))
  refine hW_deriv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht
  linarith [hprim_eq t ht]

/-- **Interior `C²` regularity of traveling waves away from `D(φ) = 0`**:
if `f, D ∈ C¹([0, 1])`, `g ∈ C⁰([0, 1])`, and `φ` is a weak traveling wave on an open set `J`
such that `D(φ ξ) ≠ 0` for all `ξ ∈ J`, then `φ ∈ C²(J)`. -/
theorem contDiffOn_two_of_isTravelingWave_ne_zero {f D g : ℝ → ℝ} {J : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hD : ContDiffOn ℝ 1 D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (htw : IsTravelingWave f D g J c φ)
    (hne : ∀ ξ ∈ J, D (φ ξ) ≠ 0) :
    ContDiffOn ℝ 2 φ J := by
  let D_ext := unitIntervalC1Ext D
  have hD_ext_c1 : ContDiff ℝ 1 D_ext := contDiff_unitIntervalC1Ext hD
  let A_ext : ℝ → ℝ := fun ρ ↦ ∫ s in (0 : ℝ)..ρ, D_ext s
  have hA_deriv : ∀ ρ, HasDerivAt A_ext (D_ext ρ) ρ := fun ρ ↦
    intervalIntegral.integral_hasDerivAt_right
      (hD_ext_c1.continuous.intervalIntegrable 0 ρ)
      (hD_ext_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 ρ))
      hD_ext_c1.continuous.continuousAt
  have hA_c2 : ContDiff ℝ 2 A_ext := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun ρ ↦ (hA_deriv ρ).differentiableAt, by simp, ?_⟩
    rwa [show deriv A_ext = D_ext from funext fun ρ ↦ (hA_deriv ρ).deriv]
  have hA_strict : ∀ ρ, HasStrictDerivAt A_ext (D_ext ρ) ρ := fun ρ ↦ by
    have hs : HasStrictDerivAt A_ext (deriv A_ext ρ) ρ := hA_c2.hasStrictDerivAt (by norm_num)
    rwa [(hA_deriv ρ).deriv] at hs
  have hA_eq_prim : ∀ ρ ∈ Icc (0 : ℝ) 1, A_ext ρ = diffusivityPrimitive D ρ := by
    intro ρ hρ
    dsimp [A_ext]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    exact unitIntervalC1Ext_of_mem_Icc D
      (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hρ hs)
  intro ξ₀ hξ₀
  obtain ⟨δ, hδ, hIoo_sub⟩ := Metric.isOpen_iff.mp htw.isOpen ξ₀ hξ₀
  have hab : ξ₀ - δ < ξ₀ + δ := by linarith
  have hξ₀_mem : ξ₀ ∈ Ioo (ξ₀ - δ) (ξ₀ + δ) := ⟨by linarith, by linarith⟩
  have hsub : Ioo (ξ₀ - δ) (ξ₀ + δ) ⊆ J := fun x hx ↦ hIoo_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htw_loc : IsTravelingWave f D g (Ioo (ξ₀ - δ) (ξ₀ + δ)) c φ :=
    htw.mono isOpen_Ioo hsub
  obtain ⟨C, hW_cont, _, hG_deriv, hAφ_deriv⟩ :=
    exists_const_flux_primitive_deriv_on_Ioo hf.continuousOn hg hab htw_loc
  let m := (ξ₀ - δ + (ξ₀ + δ)) / 2
  let W : ℝ → ℝ := fun ξ ↦ C + f (φ ξ) - c * φ ξ - ∫ s in m..ξ, g (φ s)
  have hφ_hasDeriv : ∀ ξ ∈ Ioo (ξ₀ - δ) (ξ₀ + δ), HasDerivAt φ (W ξ / D (φ ξ)) ξ := by
    intro ξ hξ
    have hξJ : ξ ∈ J := hsub hξ
    have hDξ_ne : D_ext (φ ξ) ≠ 0 := by
      dsimp [D_ext]
      rw [unitIntervalC1Ext_of_mem_Icc D (htw.mem_Icc hξJ)]
      exact hne ξ hξJ
    have hstrict := hA_strict (φ ξ)
    let invA := hstrict.localInverse A_ext (D_ext (φ ξ)) (φ ξ) hDξ_ne
    have hinv_deriv : HasDerivAt invA (D_ext (φ ξ))⁻¹ (A_ext (φ ξ)) :=
      (hstrict.to_localInverse hDξ_ne).hasDerivAt
    have hev_left : ∀ᶠ y in 𝓝 (φ ξ), invA (A_ext y) = y :=
      hstrict.eventually_left_inverse hDξ_ne
    have hφ_contAt : ContinuousAt φ ξ :=
      htw_loc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hξ)
    have hev_φ : φ =ᶠ[𝓝 ξ] fun t ↦ invA (A_ext (φ t)) :=
      (hφ_contAt.eventually hev_left).mono fun _ ht ↦ ht.symm
    have hAφ_eq : (fun t ↦ A_ext (φ t)) =ᶠ[𝓝 ξ] fun t ↦ diffusivityPrimitive D (φ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht
      exact hA_eq_prim (φ t) (htw_loc.mem_Icc ht)
    have hAext_φ : HasDerivAt (fun t ↦ A_ext (φ t)) (W ξ) ξ :=
      (hAφ_deriv ξ hξ).congr_of_eventuallyEq hAφ_eq
    have hcomp : HasDerivAt (fun t ↦ invA (A_ext (φ t))) ((D_ext (φ ξ))⁻¹ * W ξ) ξ :=
      hinv_deriv.comp ξ hAext_φ
    refine (hcomp.congr_of_eventuallyEq hev_φ).congr_deriv ?_
    dsimp [D_ext]
    rw [unitIntervalC1Ext_of_mem_Icc D (htw.mem_Icc hξJ), inv_mul_eq_div]
  have hφ_c1 : ContDiffOn ℝ 1 φ (Ioo (ξ₀ - δ) (ξ₀ + δ)) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun ξ hξ ↦ (hφ_hasDeriv ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have hD_cont : ContinuousOn (fun ξ ↦ D (φ ξ)) (Ioo (ξ₀ - δ) (ξ₀ + δ)) :=
      hD.continuousOn.comp htw_loc.continuousOn fun ξ hξ ↦ htw_loc.mem_Icc hξ
    exact (hW_cont.div hD_cont fun ξ hξ ↦ hne ξ (hsub hξ)).congr
      fun ξ hξ ↦ (hφ_hasDeriv ξ hξ).deriv
  have hf_ext_c1 : ContDiff ℝ 1 (unitIntervalC1Ext f) := contDiff_unitIntervalC1Ext hf
  have hW_c1 : ContDiffOn ℝ 1 W (Ioo (ξ₀ - δ) (ξ₀ + δ)) := by
    have hfφ_c1 : ContDiffOn ℝ 1 (fun ξ ↦ f (φ ξ)) (Ioo (ξ₀ - δ) (ξ₀ + δ)) := by
      refine (hf_ext_c1.contDiffOn.comp hφ_c1 (mapsTo_univ _ _)).congr fun ξ hξ ↦ ?_
      exact (unitIntervalC1Ext_of_mem_Icc f (htw_loc.mem_Icc hξ)).symm
    have hG_c1 : ContDiffOn ℝ 1 (fun ξ ↦ ∫ s in m..ξ, g (φ s)) (Ioo (ξ₀ - δ) (ξ₀ + δ)) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun ξ hξ ↦ (hG_deriv ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact (hg.comp htw_loc.continuousOn fun ξ hξ ↦ htw_loc.mem_Icc hξ).congr
        fun ξ hξ ↦ (hG_deriv ξ hξ).deriv
    exact (((contDiffOn_const.add hfφ_c1).sub (contDiffOn_const.mul hφ_c1)).sub hG_c1)
  have hDφ_c1 : ContDiffOn ℝ 1 (fun ξ ↦ D (φ ξ)) (Ioo (ξ₀ - δ) (ξ₀ + δ)) := by
    refine (hD_ext_c1.contDiffOn.comp hφ_c1 (mapsTo_univ _ _)).congr fun ξ hξ ↦ ?_
    exact (unitIntervalC1Ext_of_mem_Icc D (htw_loc.mem_Icc hξ)).symm
  have hφ_c2 : ContDiffOn ℝ 2 φ (Ioo (ξ₀ - δ) (ξ₀ + δ)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun ξ hξ ↦ (hφ_hasDeriv ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (hW_c1.div hDφ_c1 fun ξ hξ ↦ hne ξ (hsub hξ)).congr
      fun ξ hξ ↦ (hφ_hasDeriv ξ hξ).deriv
  exact (hφ_c2.contDiffAt (isOpen_Ioo.mem_nhds hξ₀_mem)).contDiffWithinAt

/-- Pointwise classical ODE identity and `C¹` flux derivative for a weak traveling wave on any
open set `J` where `D(φ) ≠ 0`. -/
theorem hasDerivAt_flux_of_isTravelingWave_ne_zero {f D g : ℝ → ℝ} {J : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hD : ContDiffOn ℝ 1 D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (htw : IsTravelingWave f D g J c φ)
    (hne : ∀ ξ ∈ J, D (φ ξ) ≠ 0) {ξ : ℝ} (hξ : ξ ∈ J) :
    DifferentiableAt ℝ φ ξ ∧
      HasDerivAt (fun s ↦ D (φ s) * deriv φ s)
        ((derivWithin f (Icc 0 1) (φ ξ) - c) * deriv φ ξ - g (φ ξ)) ξ := by
  have hφ_c2 := contDiffOn_two_of_isTravelingWave_ne_zero hf hD hg htw hne
  obtain ⟨δ, hδ, hIoo_sub⟩ := Metric.isOpen_iff.mp htw.isOpen ξ hξ
  have hab : ξ - δ < ξ + δ := by linarith
  have hξ_mem : ξ ∈ Ioo (ξ - δ) (ξ + δ) := ⟨by linarith, by linarith⟩
  have hsub : Ioo (ξ - δ) (ξ + δ) ⊆ J := fun x hx ↦ hIoo_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htw_loc : IsTravelingWave f D g (Ioo (ξ - δ) (ξ + δ)) c φ := htw.mono isOpen_Ioo hsub
  obtain ⟨C, _, _, hG_deriv, hAφ_deriv⟩ :=
    exists_const_flux_primitive_deriv_on_Ioo hf.continuousOn hg hab htw_loc
  let m := (ξ - δ + (ξ + δ)) / 2
  let W : ℝ → ℝ := fun t ↦ C + f (φ t) - c * φ t - ∫ s in m..t, g (φ s)
  have hD_ext_c1 : ContDiff ℝ 1 (unitIntervalC1Ext D) := contDiff_unitIntervalC1Ext hD
  let A_ext : ℝ → ℝ := fun ρ ↦ ∫ s in (0 : ℝ)..ρ, unitIntervalC1Ext D s
  have hA_deriv : ∀ ρ, HasDerivAt A_ext (unitIntervalC1Ext D ρ) ρ := fun ρ ↦
    intervalIntegral.integral_hasDerivAt_right
      (hD_ext_c1.continuous.intervalIntegrable 0 ρ)
      (hD_ext_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 ρ))
      hD_ext_c1.continuous.continuousAt
  have hφ_diff : ∀ t ∈ J, DifferentiableAt ℝ φ t := fun t ht ↦
    (hφ_c2.contDiffAt (htw.isOpen.mem_nhds ht)).differentiableAt (by norm_num)
  have hflux_eq_W : ∀ t ∈ Ioo (ξ - δ) (ξ + δ), D (φ t) * deriv φ t = W t := by
    intro t ht
    have htJ : t ∈ J := hsub ht
    have hchain : HasDerivAt (fun s ↦ A_ext (φ s))
        (unitIntervalC1Ext D (φ t) * deriv φ t) t :=
      (hA_deriv (φ t)).comp t (hφ_diff t htJ).hasDerivAt
    have hA_eq : (fun s ↦ diffusivityPrimitive D (φ s)) =ᶠ[𝓝 t] fun s ↦ A_ext (φ s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      dsimp [A_ext]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      exact (unitIntervalC1Ext_of_mem_Icc D
        (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) (htw_loc.mem_Icc hs) hu)).symm
    have hchain' : HasDerivAt (fun s ↦ diffusivityPrimitive D (φ s))
        (D (φ t) * deriv φ t) t := by
      rw [← unitIntervalC1Ext_of_mem_Icc D (htw.mem_Icc htJ)]
      exact hchain.congr_of_eventuallyEq hA_eq
    exact hchain'.unique (hAφ_deriv t ht)
  refine ⟨hφ_diff ξ hξ, ?_⟩
  have hf_chain : HasDerivAt (fun t ↦ f (φ t))
      (derivWithin f (Icc 0 1) (φ ξ) * deriv φ ξ) ξ := by
    have h1 : HasDerivAt (unitIntervalC1Ext f)
        (derivWithin f (Icc 0 1) (projIcc 0 1 zero_le_one (φ ξ))) (φ ξ) :=
      hasDerivAt_unitIntervalC1Ext hf (φ ξ)
    rw [show (projIcc (0 : ℝ) 1 zero_le_one (φ ξ) : ℝ) = φ ξ from
      congrArg Subtype.val (projIcc_of_mem zero_le_one (htw.mem_Icc hξ))] at h1
    have h2 := h1.comp ξ (hφ_diff ξ hξ).hasDerivAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [htw.isOpen.mem_nhds hξ] with t ht
    exact (unitIntervalC1Ext_of_mem_Icc f (htw.mem_Icc ht)).symm
  have hW_deriv : HasDerivAt W
      ((derivWithin f (Icc 0 1) (φ ξ) - c) * deriv φ ξ - g (φ ξ)) ξ := by
    have h1 := ((hf_chain.const_add C).sub
      (((hφ_diff ξ hξ).hasDerivAt).const_mul c)).sub (hG_deriv ξ hξ_mem)
    exact h1.congr_deriv (by ring)
  refine hW_deriv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hξ_mem] with t ht
  exact hflux_eq_W t ht

/-- **Interior classical traveling-wave regularity**: if `f, D ∈ C¹([0, 1])`, `g ∈ C⁰([0, 1])`,
and `φ` is a weak traveling wave on an open set `J` where `D(φ ξ) ≠ 0` for all `ξ ∈ J`, then
`φ` is a classical traveling wave on `J` (`IsClassicalTWOn f D g J c φ`). -/
theorem isClassicalTWOn_of_isTravelingWave_ne_zero {f D g : ℝ → ℝ} {J : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hD : ContDiffOn ℝ 1 D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (htw : IsTravelingWave f D g J c φ)
    (hne : ∀ ξ ∈ J, D (φ ξ) ≠ 0) :
    IsClassicalTWOn f D g J c φ := by
  have hpt : ∀ ξ ∈ J, DifferentiableAt ℝ φ ξ ∧
      HasDerivAt (fun s ↦ D (φ s) * deriv φ s)
        ((derivWithin f (Icc 0 1) (φ ξ) - c) * deriv φ ξ - g (φ ξ)) ξ :=
    fun _ hξ ↦ hasDerivAt_flux_of_isTravelingWave_ne_zero hf hD hg htw hne hξ
  have hφ_c2 := contDiffOn_two_of_isTravelingWave_ne_zero hf hD hg htw hne
  have hderiv_cont : ContinuousOn (deriv φ) J := by
    have h1 : ContDiffOn ℝ (0 + 1) φ J := hφ_c2.of_le (by norm_num)
    exact ((contDiffOn_succ_iff_deriv_of_isOpen htw.isOpen).mp h1).2.2.continuousOn
  have hflux_deriv_cont : ContinuousOn (fun ξ ↦ deriv (fun s ↦ D (φ s) * deriv φ s) ξ) J := by
    have hrhs_cont : ContinuousOn
        (fun ξ ↦ (derivWithin f (Icc 0 1) (φ ξ) - c) * deriv φ ξ - g (φ ξ)) J := by
      have hf' : ContinuousOn (fun ξ ↦ derivWithin f (Icc 0 1) (φ ξ)) J :=
        (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp
          htw.continuousOn fun ξ hξ ↦ htw.mem_Icc hξ
      have hg' : ContinuousOn (fun ξ ↦ g (φ ξ)) J :=
        hg.comp htw.continuousOn fun ξ hξ ↦ htw.mem_Icc hξ
      exact ((hf'.sub continuousOn_const).mul hderiv_cont).sub hg'
    exact hrhs_cont.congr fun ξ hξ ↦ (hpt ξ hξ).2.deriv
  refine ⟨htw, fun ξ hξ ↦ (hpt ξ hξ).1, ?_, ?_⟩
  · intro a _ b _ hab hsub
    have hint : IntervalIntegrable (fun ξ ↦ deriv (fun s ↦ D (φ s) * deriv φ s) ξ) volume a b := by
      refine (hflux_deriv_cont.mono ?_).intervalIntegrable
      rwa [uIcc_of_le hab]
    refine ⟨?_, hint⟩
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ D (φ s) * deriv φ s) (fun x hx ↦ ?_) hint).symm
    rw [uIcc_of_le hab] at hx
    have hxJ := hsub hx
    exact (hpt x hxJ).2.congr_deriv (hpt x hxJ).2.deriv.symm
  · refine (ae_restrict_iff' htw.isOpen.measurableSet).mpr (Filter.Eventually.of_forall ?_)
    intro ξ hξ
    rw [(hpt ξ hξ).2.deriv]
    ring

end InteriorRegularity

/-! ### 2. Plateau Thresholds and Continuous Extension of the Flux `𝒱 = D(φ) φ'` -/

section FluxContinuity

/-- Extended-real right endpoint `ξ₁ = inf {ξ : φ(ξ) < 1}` of the upper plateau `{φ = 1}` of a
profile `φ` (`-∞` when `φ < 1` everywhere on `ℝ`). -/
def plateauOneEnd (φ : ℝ → ℝ) : EReal :=
  sInf ((fun ξ : ℝ ↦ (ξ : EReal)) '' {ξ : ℝ | φ ξ < 1})

/-- Extended-real left endpoint `ξ₀ = sup {ξ : 0 < φ(ξ)}` of the lower plateau `{φ = 0}` of a
profile `φ` (`+∞` when `0 < φ` everywhere on `ℝ`). -/
def plateauZeroStart (φ : ℝ → ℝ) : EReal :=
  sSup ((fun ξ : ℝ ↦ (ξ : EReal)) '' {ξ : ℝ | 0 < φ ξ})

theorem plateauOneEnd_def (φ : ℝ → ℝ) :
    plateauOneEnd φ = sInf ((fun ξ : ℝ ↦ (ξ : EReal)) '' {ξ : ℝ | φ ξ < 1}) := rfl

theorem plateauZeroStart_def (φ : ℝ → ℝ) :
    plateauZeroStart φ = sSup ((fun ξ : ℝ ↦ (ξ : EReal)) '' {ξ : ℝ | 0 < φ ξ}) := rfl

/-- On any global traveling wave, the weak identity yields a globally continuous canonical flux
representative `W(ξ) = C + f(φ ξ) - c φ ξ - ∫₀^ξ g(φ s) ds` that agrees a.e. with `D(φ) φ'` and
equals `D(φ ξ) * deriv φ ξ` at every point where `D(φ ξ) ≠ 0`. -/
theorem globalTW_flux_continuousExtension {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hD : ContDiffOn ℝ 1 D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (htw : IsGlobalTW f D g c φ) :
    ∃ 𝒱 : ℝ → ℝ, Continuous 𝒱 ∧
      𝒱 =ᵐ[volume] (fun ξ ↦ D (φ ξ) * deriv φ ξ) ∧
      EqOn 𝒱 (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0} ∧
      ∃ C : ℝ, ∀ ξ : ℝ, 𝒱 ξ = C + f (φ ξ) - c * φ ξ - ∫ s in (0 : ℝ)..ξ, g (φ s) := by
  have hφ_cont : Continuous φ := continuousOn_univ.mp htw.continuousOn
  have hgφ : Continuous (fun ξ ↦ g (φ ξ)) :=
    hg.comp_continuous hφ_cont fun ξ ↦ htw.mem_Icc (mem_univ ξ)
  have hfφ : Continuous (fun ξ ↦ f (φ ξ)) :=
    hf.continuousOn.comp_continuous hφ_cont fun ξ ↦ htw.mem_Icc (mem_univ ξ)
  let G : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, g (φ s)
  have hG_deriv : ∀ ξ, HasDerivAt G (g (φ ξ)) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hgφ.intervalIntegrable 0 ξ)
      (hgφ.stronglyMeasurableAtFilter volume (𝓝 ξ)) hgφ.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun ξ ↦ (hG_deriv ξ).continuousAt
  -- Obtain the constant `C` on `(-1, 1)` and verify that it works on every `(-n, n)`.
  have htw_n : ∀ R : ℝ, 0 < R → IsTravelingWave f D g (Ioo (-R) R) c φ :=
    fun R _ ↦ htw.mono isOpen_Ioo (subset_univ _)
  obtain ⟨C₀, _, hflux_1, _, _⟩ :=
    exists_const_flux_primitive_deriv_on_Ioo hf.continuousOn hg (by norm_num : (-1 : ℝ) < 1)
      (htw_n 1 one_pos)
  let 𝒱 : ℝ → ℝ := fun ξ ↦ C₀ + f (φ ξ) - c * φ ξ - G ξ
  have h𝒱_cont : Continuous 𝒱 :=
    ((continuous_const.add hfφ).sub (continuous_const.mul hφ_cont)).sub hG_cont
  have hflux_ae_R : ∀ R : ℝ, 1 ≤ R →
      (fun ξ ↦ D (φ ξ) * deriv φ ξ) =ᵐ[volume.restrict (Ioo (-R) R)] 𝒱 := by
    intro R hR
    have hpos : 0 < R := lt_of_lt_of_le one_pos hR
    obtain ⟨CR, _, hflux_R, _, _⟩ :=
      exists_const_flux_primitive_deriv_on_Ioo hf.continuousOn hg (by linarith : -R < R)
        (htw_n R hpos)
    have hmid0 : (-1 + (1 : ℝ)) / 2 = 0 := by norm_num
    have hmidR : (-R + R) / 2 = 0 := by ring
    -- Compare `C₀` and `CR` on `(-1, 1) ⊆ (-R, R)`.
    have hsub1 : Ioo (-1 : ℝ) 1 ⊆ Ioo (-R) R := Ioo_subset_Ioo (by linarith) (by linarith)
    have hR_on_1 : (fun ξ ↦ D (φ ξ) * deriv φ ξ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun ξ ↦ CR + f (φ ξ) - c * φ ξ - G ξ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hflux_R] with ξ hξ
      simpa [G, hmidR] using hξ
    have h0_on_1 : (fun ξ ↦ D (φ ξ) * deriv φ ξ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 𝒱 := by
      filter_upwards [hflux_1] with ξ hξ
      simpa [𝒱, G, hmid0] using hξ
    have heq_ae : (fun ξ ↦ CR + f (φ ξ) - c * φ ξ - G ξ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        𝒱 := hR_on_1.symm.trans h0_on_1
    have heq_pt := Measure.eqOn_open_of_ae_eq heq_ae isOpen_Ioo
      (((continuous_const.add hfφ).sub (continuous_const.mul hφ_cont)).sub hG_cont).continuousOn
      h𝒱_cont.continuousOn (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
    have hCR : CR = C₀ := by dsimp [𝒱] at heq_pt; linarith
    filter_upwards [hflux_R] with ξ hξ
    simpa [𝒱, G, hmidR, hCR] using hξ
  have hflux_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ := by
    have huniv : (⋃ n : ℕ, Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩
    change ∀ᵐ ξ ∂volume, 𝒱 ξ = D (φ ξ) * deriv φ ξ
    rw [← Measure.restrict_univ (μ := volume), ← huniv, ae_restrict_iUnion_iff]
    exact fun n ↦ (hflux_ae_R ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).symm
  have hopen_ne : IsOpen {ξ : ℝ | D (φ ξ) ≠ 0} :=
    isOpen_ne_fun (hD.continuousOn.comp_continuous hφ_cont fun ξ ↦ htw.mem_Icc (mem_univ ξ))
      continuous_const
  have htw_ne : IsTravelingWave f D g {ξ : ℝ | D (φ ξ) ≠ 0} c φ :=
    htw.mono hopen_ne (subset_univ _)
  have hφ_c2 := contDiffOn_two_of_isTravelingWave_ne_zero hf hD hg htw_ne fun _ hξ ↦ hξ
  have hderiv_cont : ContinuousOn (deriv φ) {ξ : ℝ | D (φ ξ) ≠ 0} := by
    have h1 : ContDiffOn ℝ (0 + 1) φ {ξ : ℝ | D (φ ξ) ≠ 0} := hφ_c2.of_le (by norm_num)
    exact ((contDiffOn_succ_iff_deriv_of_isOpen hopen_ne).mp h1).2.2.continuousOn
  have hDφ'_cont : ContinuousOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0} :=
    ((hD.continuousOn.comp_continuous hφ_cont fun ξ ↦ htw.mem_Icc (mem_univ ξ)).continuousOn).mul
      hderiv_cont
  have heq_ne : EqOn 𝒱 (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0} :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hflux_ae) hopen_ne h𝒱_cont.continuousOn hDφ'_cont
  exact ⟨𝒱, h𝒱_cont, hflux_ae, heq_ne, C₀, fun _ ↦ rfl⟩

/-- **Continuous extension of the wavefront flux `𝒱 = D(φ) φ'`**:
for any sign-changing bistable system and wavefront `φ`, `D(φ) φ'` admits a continuous extension
`𝒱 : ℝ → ℝ` agreeing with `D(φ) φ'` almost everywhere and everywhere that `D(φ) ≠ 0`. -/
theorem wavefront_flux_continuousExtension {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ) :
    ∃ 𝒱 : ℝ → ℝ, Continuous 𝒱 ∧
      𝒱 =ᵐ[volume] (fun ξ ↦ D (φ ξ) * deriv φ ξ) ∧
      EqOn 𝒱 (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0} := by
  obtain ⟨𝒱, hcont, hae, heq, _⟩ :=
    globalTW_flux_continuousExtension hs.convection.contDiffOn hs.diffusivity.contDiffOn
      hs.reaction.continuousOn hwf.globalTW
  exact ⟨𝒱, hcont, hae, heq⟩

private lemma tendsto_atTop_of_antitoneOn_Ici {G : ℝ → ℝ} {M : ℝ}
    (hanti : AntitoneOn G (Ici M)) (hbdd : BddBelow (range fun n : ℕ ↦ G (M + n))) :
    Tendsto G atTop (𝓝 (⨅ n : ℕ, G (M + n))) := by
  have hseq : Antitone (fun n : ℕ ↦ G (M + n)) := fun m n hmn ↦
    hanti (le_add_of_nonneg_right (Nat.cast_nonneg m))
      (le_add_of_nonneg_right (Nat.cast_nonneg n)) (add_le_add_right (Nat.cast_le.mpr hmn) M)
  have hlim := tendsto_atTop_ciInf hseq hbdd
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine eventually_atTop.mpr ⟨M + N, fun ξ hξ ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (ξ - M)
  have hM_le : M ≤ ξ := (le_add_of_nonneg_right (Nat.cast_nonneg N)).trans hξ
  have hle1 : (⨅ n : ℕ, G (M + n)) ≤ G (M + K) := ciInf_le hbdd K
  have hle2 : G (M + K) ≤ G ξ :=
    hanti hM_le (le_add_of_nonneg_right (Nat.cast_nonneg K)) (by linarith)
  have hle3 : G ξ ≤ G (M + N) := hanti (le_add_of_nonneg_right (Nat.cast_nonneg N)) hM_le hξ
  have hdistN : |G (M + N) - ⨅ n : ℕ, G (M + n)| < ε := by simpa [Real.dist_eq] using hN N le_rfl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hdistN).1], by linarith [(abs_lt.mp hdistN).2]⟩

private lemma flux_tendsto_zero_atBot_of_lt_one {f D g : ℝ → ℝ} {α γ c : ℝ} {φ 𝒱 : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ)
    (h𝒱_cont : Continuous 𝒱) (h𝒱_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ)
    (h𝒱_ne : EqOn 𝒱 (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0}) {C₀ : ℝ}
    (h𝒱_form : ∀ ξ, 𝒱 ξ = C₀ + f (φ ξ) - c * φ ξ - ∫ s in (0 : ℝ)..ξ, g (φ s))
    (hlt_all : ∀ ξ : ℝ, φ ξ < 1) :
    Tendsto 𝒱 atBot (𝓝 0) := by
  have hgφ_cont : Continuous (fun ξ ↦ g (φ ξ)) :=
    hs.reaction.continuousOn.comp_continuous hwf.continuous fun ξ ↦ hwf.range_subset_Icc ξ
  let G : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, g (φ s)
  have hG_deriv : ∀ ξ, HasDerivAt G (g (φ ξ)) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hgφ_cont.intervalIntegrable 0 ξ)
      (hgφ_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hgφ_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun ξ ↦ (hG_deriv ξ).continuousAt
  obtain ⟨Kf, hKf⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.convection.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := diffusivityPrimitive D)
    fun ρ hρ ↦ (diffusivityPrimitive_hasDerivWithinAt hs.diffusivity.continuousOn
      hρ).continuousWithinAt
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hwf.tendsto_atBot.eventually
    (lt_mem_nhds (max_lt hs.diffusivity.alpha_lt_one hs.reaction.gamma_lt_one)))
  have hG_mono : MonotoneOn G (Iic M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic M) hG_cont.continuousOn
      (fun x _ ↦ (hG_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Iic] at hx; rw [(hG_deriv x).deriv]
    exact (hs.reaction.pos_right ⟨lt_of_le_of_lt (le_max_right α γ) (hM x hx.le), hlt_all x⟩).le
  have h𝒱_nonneg : ∀ ξ ≤ M, 0 ≤ 𝒱 ξ := fun ξ hξ ↦ by
    have hD_neg := hs.diffusivity.neg_right ⟨lt_of_le_of_lt (le_max_left α γ) (hM ξ hξ), hlt_all ξ⟩
    rw [h𝒱_ne hD_neg.ne]
    exact mul_nonneg_of_nonpos_of_nonpos hD_neg.le hwf.antitone.deriv_nonpos
  have hprim_bound : ∀ u v, u ≤ v → ∫ s in u..v, 𝒱 s ≤ 2 * |B| := fun u v huv ↦ by
    have hp := hwf.globalTW.primitive_sub_eq (mem_univ u) (mem_univ v) huv (subset_univ _)
    have hi : ∫ s in u..v, D (φ s) * deriv φ s = ∫ s in u..v, 𝒱 s :=
      intervalIntegral.integral_congr_ae (h𝒱_ae.symm.mono fun _ ht _ ↦ ht)
    have b1 := (hB _ (hwf.range_subset_Icc v)).trans (le_abs_self B)
    have b2 := (hB _ (hwf.range_subset_Icc u)).trans (le_abs_self B)
    linarith [(abs_le.mp b1).2, (abs_le.mp b2).1]
  have hG_bdd : BddBelow (range fun t : ℕ ↦ G (-(-M + t))) := by
    by_contra hnot_bdd
    have hunb : ∀ r : ℝ, ∃ n : ℕ, G (-(-M + n)) < r := fun r ↦ by
      by_contra! h; exact hnot_bdd ⟨r, by rintro _ ⟨n, rfl⟩; exact h n⟩
    obtain ⟨N, hGN⟩ := hunb (C₀ - Kf - |c| - 1)
    have h𝒱_ge_one : ∀ ξ ≤ M - (N : ℝ), 1 ≤ 𝒱 ξ := fun ξ hξ ↦ by
      have hG_le : G ξ ≤ G (-(-M + N)) := by
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using
          hG_mono (hξ.trans (sub_le_self M (Nat.cast_nonneg N)))
            (sub_le_self M (Nat.cast_nonneg N)) hξ
      rw [h𝒱_form ξ]
      have h1 := hKf _ (hwf.range_subset_Icc ξ)
      have hφ_mem := hwf.range_subset_Icc ξ
      have h2 : |c * φ ξ| ≤ |c| := by
        rw [abs_mul, abs_of_nonneg hφ_mem.1]
        exact mul_le_of_le_one_right (abs_nonneg c) hφ_mem.2
      dsimp [G] at hG_le hGN; linarith [(abs_le.mp h1).1, le_abs_self (c * φ ξ)]
    let R₀ := M - (N : ℝ)
    let ξ_bad := R₀ - (2 * |B| + 1)
    have hbad_le : ξ_bad ≤ R₀ := by dsimp [ξ_bad]; linarith [abs_nonneg B]
    have h1 : 2 * |B| + 1 ≤ ∫ s in ξ_bad..R₀, 𝒱 s := by
      calc 2 * |B| + 1 = ∫ _ in ξ_bad..R₀, (1 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; dsimp [ξ_bad]; ring
        _ ≤ ∫ s in ξ_bad..R₀, 𝒱 s :=
            intervalIntegral.integral_mono_on hbad_le intervalIntegrable_const
              (h𝒱_cont.intervalIntegrable ξ_bad R₀) fun s hs ↦ h𝒱_ge_one s hs.2
    linarith [hprim_bound ξ_bad R₀ hbad_le]
  have hG_anti_neg : AntitoneOn (fun t ↦ G (-t)) (Ici (-M)) := fun x hx y hy hxy ↦
    hG_mono (neg_le.mp hy) (neg_le.mp hx) (neg_le_neg hxy)
  have hG_atBot : Tendsto G atBot (𝓝 (⨅ n : ℕ, G (-(-M + n)))) := by
    simpa [Function.comp_def] using
      (tendsto_atTop_of_antitoneOn_Ici hG_anti_neg hG_bdd).comp tendsto_neg_atBot_atTop
  let L_V := C₀ + f 1 - c * 1 - ⨅ n : ℕ, G (-(-M + n))
  have h𝒱_atBot : Tendsto 𝒱 atBot (𝓝 L_V) := by
    have hf_atBot : Tendsto (fun ξ ↦ f (φ ξ)) atBot (𝓝 (f 1)) :=
      (hs.convection.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hwf.tendsto_atBot
          (Eventually.of_forall fun ξ ↦ hwf.range_subset_Icc ξ))
    exact (((tendsto_const_nhds.add hf_atBot).sub
      (tendsto_const_nhds.mul hwf.tendsto_atBot)).sub hG_atBot).congr fun ξ ↦ (h𝒱_form ξ).symm
  have hLV_nonneg : 0 ≤ L_V :=
    ge_of_tendsto h𝒱_atBot (eventually_le_atBot M |>.mono h𝒱_nonneg)
  have hLV_zero : L_V = 0 := by
    by_contra hne_zero
    have hLV_pos : 0 < L_V := lt_of_le_of_ne hLV_nonneg (Ne.symm hne_zero)
    obtain ⟨R, hR⟩ := eventually_atBot.mp
      (h𝒱_atBot.eventually (lt_mem_nhds (half_lt_self hLV_pos)))
    let R₀ := min R M
    let ξ_bad := R₀ - (4 * |B| + 2) / L_V
    have hbad_le : ξ_bad ≤ R₀ := by
      have : 0 ≤ (4 * |B| + 2) / L_V := div_nonneg (by positivity) hLV_pos.le
      dsimp [ξ_bad]; linarith
    have h1 : 2 * |B| + 1 ≤ ∫ s in ξ_bad..R₀, 𝒱 s := by
      calc 2 * |B| + 1 = (L_V / 2) * (R₀ - ξ_bad) := by
            dsimp [ξ_bad]; field_simp [hLV_pos.ne']; ring
        _ = ∫ _ in ξ_bad..R₀, (L_V / 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ s in ξ_bad..R₀, 𝒱 s :=
            intervalIntegral.integral_mono_on hbad_le intervalIntegrable_const
              (h𝒱_cont.intervalIntegrable ξ_bad R₀) fun s hs ↦
              (hR s (hs.2.trans (min_le_left R M))).le
    linarith [hprim_bound ξ_bad R₀ hbad_le]
  rwa [hLV_zero] at h𝒱_atBot

private lemma flux_tendsto_zero_atTop_of_pos {f D g : ℝ → ℝ} {α γ c : ℝ} {φ 𝒱 : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ)
    (h𝒱_cont : Continuous 𝒱) (h𝒱_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ)
    (h𝒱_ne : EqOn 𝒱 (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0}) {C₀ : ℝ}
    (h𝒱_form : ∀ ξ, 𝒱 ξ = C₀ + f (φ ξ) - c * φ ξ - ∫ s in (0 : ℝ)..ξ, g (φ s))
    (hpos_all : ∀ ξ : ℝ, 0 < φ ξ) :
    Tendsto 𝒱 atTop (𝓝 0) := by
  have hgφ_cont : Continuous (fun ξ ↦ g (φ ξ)) :=
    hs.reaction.continuousOn.comp_continuous hwf.continuous fun ξ ↦ hwf.range_subset_Icc ξ
  let G : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, g (φ s)
  have hG_deriv : ∀ ξ, HasDerivAt G (g (φ ξ)) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hgφ_cont.intervalIntegrable 0 ξ)
      (hgφ_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hgφ_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun ξ ↦ (hG_deriv ξ).continuousAt
  obtain ⟨Kf, hKf⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.convection.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := diffusivityPrimitive D)
    fun ρ hρ ↦ (diffusivityPrimitive_hasDerivWithinAt hs.diffusivity.continuousOn
      hρ).continuousWithinAt
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hwf.tendsto_atTop.eventually
    (gt_mem_nhds (lt_min hs.diffusivity.alpha_pos hs.reaction.gamma_pos)))
  have hG_anti : AntitoneOn G (Ici M) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici M) hG_cont.continuousOn
      (fun x _ ↦ (hG_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hG_deriv x).deriv]
    exact (hs.reaction.neg_left ⟨hpos_all x,
      lt_of_lt_of_le (hM x hx.le) (min_le_right α γ)⟩).le
  have h𝒱_nonpos : ∀ ξ ≥ M, 𝒱 ξ ≤ 0 := fun ξ hξ ↦ by
    have hD_pos := hs.diffusivity.pos_left ⟨hpos_all ξ, lt_of_lt_of_le (hM ξ hξ) (min_le_left α γ)⟩
    rw [h𝒱_ne hD_pos.ne']
    exact mul_nonpos_of_nonneg_of_nonpos hD_pos.le hwf.antitone.deriv_nonpos
  have hG_bdd : BddBelow (range fun t : ℕ ↦ G (M + t)) := by
    refine ⟨C₀ - Kf - |c|, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hnp := h𝒱_nonpos (M + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
    rw [h𝒱_form (M + n)] at hnp
    have h1 := hKf _ (hwf.range_subset_Icc (M + n))
    have hφ_mem := hwf.range_subset_Icc (M + n)
    have h2 : |c * φ (M + n)| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg hφ_mem.1]
      exact mul_le_of_le_one_right (abs_nonneg c) hφ_mem.2
    dsimp [G]; linarith [(abs_le.mp h1).1, le_abs_self (c * φ (M + n))]
  have hG_atTop := tendsto_atTop_of_antitoneOn_Ici hG_anti hG_bdd
  let L_V := C₀ + f 0 - c * 0 - ⨅ n : ℕ, G (M + n)
  have h𝒱_atTop : Tendsto 𝒱 atTop (𝓝 L_V) := by
    have hf_atTop : Tendsto (fun ξ ↦ f (φ ξ)) atTop (𝓝 (f 0)) :=
      (hs.convection.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hwf.tendsto_atTop
          (Eventually.of_forall fun ξ ↦ hwf.range_subset_Icc ξ))
    exact (((tendsto_const_nhds.add hf_atTop).sub
      (tendsto_const_nhds.mul hwf.tendsto_atTop)).sub hG_atTop).congr fun ξ ↦ (h𝒱_form ξ).symm
  have hLV_nonpos : L_V ≤ 0 :=
    le_of_tendsto h𝒱_atTop (eventually_ge_atTop M |>.mono h𝒱_nonpos)
  have hLV_zero : L_V = 0 := by
    by_contra hne_zero
    have hLV_neg : L_V < 0 := lt_of_le_of_ne hLV_nonpos hne_zero
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (h𝒱_atTop.eventually (gt_mem_nhds (by linarith : L_V < L_V / 2)))
    let R₀ := max R M
    let ξ_bad := R₀ + (4 * |B| + 2) / (-L_V)
    have hbad_ge : R₀ ≤ ξ_bad := by
      have : 0 ≤ (4 * |B| + 2) / (-L_V) := div_nonneg (by positivity) (neg_pos.mpr hLV_neg).le
      dsimp [ξ_bad]; linarith
    have hp := hwf.globalTW.primitive_sub_eq (mem_univ R₀) (mem_univ ξ_bad) hbad_ge (subset_univ _)
    have hi : ∫ s in R₀..ξ_bad, D (φ s) * deriv φ s = ∫ s in R₀..ξ_bad, 𝒱 s :=
      intervalIntegral.integral_congr_ae (h𝒱_ae.symm.mono fun _ ht _ ↦ ht)
    have h1 : ∫ s in R₀..ξ_bad, 𝒱 s ≤ -(2 * |B| + 1) := by
      calc ∫ s in R₀..ξ_bad, 𝒱 s
          ≤ ∫ _ in R₀..ξ_bad, (L_V / 2) :=
            intervalIntegral.integral_mono_on hbad_ge (h𝒱_cont.intervalIntegrable R₀ ξ_bad)
              intervalIntegrable_const fun s hs ↦ (hR s ((le_max_left R M).trans hs.1)).le
        _ = (L_V / 2) * (ξ_bad - R₀) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ = -(2 * |B| + 1) := by
            have hneg_ne : -L_V ≠ 0 := (neg_pos.mpr hLV_neg).ne'
            dsimp [ξ_bad]; field_simp [hneg_ne]; ring
    have b1 := (hB _ (hwf.range_subset_Icc ξ_bad)).trans (le_abs_self B)
    have b2 := (hB _ (hwf.range_subset_Icc R₀)).trans (le_abs_self B)
    linarith [(abs_le.mp b1).1, (abs_le.mp b2).2]
  rwa [hLV_zero] at h𝒱_atTop

/-- **Vanishing of the flux `𝒱` at the plateau boundaries `ξ₁⁺` and `ξ₀⁻`**:
if `𝒱` is any continuous function agreeing a.e. with `D(φ) φ'` for a wavefront `φ`, then
`𝒱(ξ) → 0` as `ξ → ξ₁⁺` (`ξ → -∞` if `ξ₁ = -∞`, or `ξ → r₁⁺` if `ξ₁ = r₁ ∈ ℝ`, with `𝒱 r₁ = 0`)
and `𝒱(ξ) → 0` as `ξ → ξ₀⁻` (`ξ → +∞` if `ξ₀ = +∞`, or `ξ → r₀⁻` if `ξ₀ = r₀ ∈ ℝ`, with
`𝒱 r₀ = 0`). -/
theorem wavefront_flux_tendsto_zero {f D g : ℝ → ℝ} {α γ c : ℝ} {φ 𝒱 : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ)
    (h𝒱_cont : Continuous 𝒱) (h𝒱_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ) :
    ((plateauOneEnd φ = ⊥ ∧ Tendsto 𝒱 atBot (𝓝 0)) ∨
      ∃ ξ₁ : ℝ, plateauOneEnd φ = ξ₁ ∧ (∀ ξ ≤ ξ₁, φ ξ = 1) ∧ (∀ ξ > ξ₁, φ ξ < 1) ∧
        Tendsto 𝒱 (𝓝[>] ξ₁) (𝓝 0) ∧ 𝒱 ξ₁ = 0) ∧
    ((plateauZeroStart φ = ⊤ ∧ Tendsto 𝒱 atTop (𝓝 0)) ∨
      ∃ ξ₀ : ℝ, plateauZeroStart φ = ξ₀ ∧ (∀ ξ ≥ ξ₀, φ ξ = 0) ∧ (∀ ξ < ξ₀, 0 < φ ξ) ∧
        Tendsto 𝒱 (𝓝[<] ξ₀) (𝓝 0) ∧ 𝒱 ξ₀ = 0) := by
  obtain ⟨𝒱₀, h𝒱₀_cont, h𝒱₀_ae, h𝒱₀_ne, C₀, h𝒱₀_eq⟩ :=
    globalTW_flux_continuousExtension hs.convection.contDiffOn hs.diffusivity.contDiffOn
      hs.reaction.continuousOn hwf.globalTW
  have h𝒱_eq : ∀ x, 𝒱 x = 𝒱₀ x := fun x ↦
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (h𝒱_ae.trans h𝒱₀_ae.symm)) isOpen_univ
      h𝒱_cont.continuousOn h𝒱₀_cont.continuousOn (mem_univ x)
  have h𝒱_ne : EqOn 𝒱 (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0} :=
    fun ξ hξ ↦ (h𝒱_eq ξ).trans (h𝒱₀_ne hξ)
  have h𝒱_form : ∀ ξ, 𝒱 ξ = C₀ + f (φ ξ) - c * φ ξ - ∫ s in (0 : ℝ)..ξ, g (φ s) :=
    fun ξ ↦ (h𝒱_eq ξ).trans (h𝒱₀_eq ξ)
  have hφ_cont : Continuous φ := hwf.continuous
  have hS1_ne : {ξ : ℝ | φ ξ < 1}.Nonempty :=
    (hwf.tendsto_atTop.eventually (gt_mem_nhds zero_lt_one)).exists
  have hS0_ne : {ξ : ℝ | 0 < φ ξ}.Nonempty :=
    (hwf.tendsto_atBot.eventually (lt_mem_nhds zero_lt_one)).exists
  constructor
  · by_cases hbdd1 : BddBelow {ξ : ℝ | φ ξ < 1}
    · right
      let ξ₁ : ℝ := sInf {ξ : ℝ | φ ξ < 1}
      have hpe : plateauOneEnd φ = ξ₁ := by
        rw [plateauOneEnd_def]
        refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) (le_sInf ?_)
        · induction y with
          | bot => exact absurd hy not_lt_bot
          | top => exact le_top
          | coe r =>
            obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hS1_ne (EReal.coe_lt_coe_iff.mp hy)
            exact (sInf_le (mem_image_of_mem _ ht_mem)).trans (EReal.coe_le_coe_iff.mpr ht_lt.le)
        · rintro _ ⟨t, ht, rfl⟩; exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd1 ht)
      have hle1 : ∀ ξ ≤ ξ₁, φ ξ = 1 := by
        intro ξ hξ
        rcases lt_or_eq_of_le hξ with hlt | rfl
        · exact le_antisymm (hwf.range_subset_Icc ξ).2
            (not_lt.mp fun hm ↦ not_le_of_gt hlt (csInf_le hbdd1 hm))
        · have : (𝓝[<] ξ₁).NeBot := nhdsLT_neBot ξ₁
          refine tendsto_nhds_unique
            (hφ_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ξ₁))) ?_
          refine tendsto_const_nhds.congr'
            (eventually_of_mem self_mem_nhdsWithin fun t (ht : t < ξ₁) ↦ ?_)
          exact (le_antisymm (hwf.range_subset_Icc t).2
            (not_lt.mp fun hm ↦ not_le_of_gt ht (csInf_le hbdd1 hm))).symm
      have hgt1 : ∀ ξ > ξ₁, φ ξ < 1 := fun ξ hξ ↦ by
        obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hS1_ne hξ
        exact lt_of_le_of_lt (hwf.antitone ht_lt.le) ht_mem
      have h𝒱_zero_lt : ∀ ξ < ξ₁, 𝒱 ξ = 0 := by
        have hae_Iio : 𝒱 =ᵐ[volume.restrict (Iio ξ₁)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_restrict_of_ae h𝒱_ae, self_mem_ae_restrict measurableSet_Iio]
            with t ht ht_mem
          have hev : φ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
            eventually_of_mem (Iio_mem_nhds ht_mem) fun s hs ↦ hle1 s hs.le
          rw [ht, hev.deriv_eq, deriv_const, mul_zero]
        exact fun ξ hξ ↦ Measure.eqOn_open_of_ae_eq hae_Iio isOpen_Iio h𝒱_cont.continuousOn
          continuousOn_const hξ
      have h𝒱_ξ₁ : 𝒱 ξ₁ = 0 := by
        have : (𝓝[<] ξ₁).NeBot := nhdsLT_neBot ξ₁
        exact tendsto_nhds_unique
          (h𝒱_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ξ₁)))
          (tendsto_const_nhds.congr'
            (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (h𝒱_zero_lt t ht).symm))
      refine ⟨ξ₁, hpe, hle1, hgt1, ?_, h𝒱_ξ₁⟩
      have hlim :=
        h𝒱_cont.continuousAt (x := ξ₁).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ξ₁))
      rwa [h𝒱_ξ₁] at hlim
    · left
      have hnot_bdd1 : ∀ r : ℝ, ∃ ξ, φ ξ < 1 ∧ ξ < r := fun r ↦ by
        by_contra! h; exact hbdd1 ⟨r, fun ξ hξ ↦ h ξ hξ⟩
      have hpe : plateauOneEnd φ = ⊥ := by
        rw [plateauOneEnd_def, sInf_eq_bot]; intro y hy
        induction y with
        | bot => exact absurd rfl hy.ne
        | top => obtain ⟨ξ, hξ⟩ := hS1_ne; exact ⟨ξ, mem_image_of_mem _ hξ, EReal.coe_lt_top ξ⟩
        | coe r =>
          obtain ⟨ξ, hξ_mem, hξ_lt⟩ := hnot_bdd1 r
          exact ⟨ξ, mem_image_of_mem _ hξ_mem, EReal.coe_lt_coe_iff.mpr hξ_lt⟩
      refine ⟨hpe, flux_tendsto_zero_atBot_of_lt_one hs hwf h𝒱_cont h𝒱_ae h𝒱_ne h𝒱_form fun ξ ↦ ?_⟩
      obtain ⟨t, ht_mem, ht_lt⟩ := hnot_bdd1 ξ
      exact lt_of_le_of_lt (hwf.antitone ht_lt.le) ht_mem
  · by_cases hbdd0 : BddAbove {ξ : ℝ | 0 < φ ξ}
    · right
      let ξ₀ : ℝ := sSup {ξ : ℝ | 0 < φ ξ}
      have hpz : plateauZeroStart φ = ξ₀ := by
        rw [plateauZeroStart_def]
        refine le_antisymm (sSup_le ?_) (le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_)
        · rintro _ ⟨t, ht, rfl⟩; exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd0 ht)
        · induction y with
          | top => exact absurd hy not_top_lt
          | bot => exact bot_le
          | coe r =>
            obtain ⟨t, ht_mem, ht_gt⟩ := exists_lt_of_lt_csSup hS0_ne (EReal.coe_lt_coe_iff.mp hy)
            exact (EReal.coe_le_coe_iff.mpr ht_gt.le).trans (le_sSup (mem_image_of_mem _ ht_mem))
      have hge0 : ∀ ξ ≥ ξ₀, φ ξ = 0 := by
        intro ξ hξ
        rcases lt_or_eq_of_le hξ with hgt | rfl
        · exact le_antisymm (not_lt.mp fun hm ↦ not_le_of_gt hgt (le_csSup hbdd0 hm))
            (hwf.range_subset_Icc ξ).1
        · have : (𝓝[>] ξ₀).NeBot := nhdsGT_neBot ξ₀
          refine tendsto_nhds_unique
            (hφ_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ξ₀))) ?_
          refine tendsto_const_nhds.congr'
            (eventually_of_mem self_mem_nhdsWithin fun t (ht : ξ₀ < t) ↦ ?_)
          exact (le_antisymm (not_lt.mp fun hm ↦ not_le_of_gt ht (le_csSup hbdd0 hm))
            (hwf.range_subset_Icc t).1).symm
      have hlt0 : ∀ ξ < ξ₀, 0 < φ ξ := fun ξ hξ ↦ by
        obtain ⟨t, ht_mem, ht_gt⟩ := exists_lt_of_lt_csSup hS0_ne hξ
        exact lt_of_lt_of_le ht_mem (hwf.antitone ht_gt.le)
      have h𝒱_zero_gt : ∀ ξ > ξ₀, 𝒱 ξ = 0 := by
        have hae_Ioi : 𝒱 =ᵐ[volume.restrict (Ioi ξ₀)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_restrict_of_ae h𝒱_ae, self_mem_ae_restrict measurableSet_Ioi]
            with t ht ht_mem
          have hev : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            eventually_of_mem (Ioi_mem_nhds ht_mem) fun s hs ↦ hge0 s hs.le
          rw [ht, hev.deriv_eq, deriv_const, mul_zero]
        exact fun ξ hξ ↦ Measure.eqOn_open_of_ae_eq hae_Ioi isOpen_Ioi h𝒱_cont.continuousOn
          continuousOn_const hξ
      have h𝒱_ξ₀ : 𝒱 ξ₀ = 0 := by
        have : (𝓝[>] ξ₀).NeBot := nhdsGT_neBot ξ₀
        exact tendsto_nhds_unique
          (h𝒱_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ξ₀)))
          (tendsto_const_nhds.congr'
            (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (h𝒱_zero_gt t ht).symm))
      refine ⟨ξ₀, hpz, hge0, hlt0, ?_, h𝒱_ξ₀⟩
      have hlim :=
        h𝒱_cont.continuousAt (x := ξ₀).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ξ₀))
      rwa [h𝒱_ξ₀] at hlim
    · left
      have hnot_bdd0 : ∀ r : ℝ, ∃ ξ, 0 < φ ξ ∧ r < ξ := fun r ↦ by
        by_contra! h; exact hbdd0 ⟨r, fun ξ hξ ↦ h ξ hξ⟩
      have hpz : plateauZeroStart φ = ⊤ := by
        rw [plateauZeroStart_def, sSup_eq_top]; intro y hy
        induction y with
        | top => exact absurd rfl hy.ne
        | bot => obtain ⟨ξ, hξ⟩ := hS0_ne; exact ⟨ξ, mem_image_of_mem _ hξ, EReal.bot_lt_coe ξ⟩
        | coe r =>
          obtain ⟨ξ, hξ_mem, hξ_gt⟩ := hnot_bdd0 r
          exact ⟨ξ, mem_image_of_mem _ hξ_mem, EReal.coe_lt_coe_iff.mpr hξ_gt⟩
      refine ⟨hpz, flux_tendsto_zero_atTop_of_pos hs hwf h𝒱_cont h𝒱_ae h𝒱_ne h𝒱_form fun ξ ↦ ?_⟩
      obtain ⟨t, ht_mem, ht_gt⟩ := hnot_bdd0 ξ
      exact lt_of_lt_of_le ht_mem (hwf.antitone ht_gt.le)

end FluxContinuity

end Papers.arxiv_2107_10530

end
