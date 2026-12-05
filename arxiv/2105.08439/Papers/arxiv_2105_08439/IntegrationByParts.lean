module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.Poincare
public import Papers.arxiv_2105_08439.Sobolev4
public import Papers.arxiv_2105_08439.StateSpace
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Twice-Iterated Integration by Parts, Skew-Symmetry, and Dissipativity

This module formalizes twice-iterated integration by parts on `(0, l₀) ∪ (l₀, l)`, skew-symmetry
of the open-loop operator `A`, dissipativity of `A` and `\tilde{A}`, and injectivity of both
operators (`arXiv:2105.08439`, Section 3).

## Main declarations

* `Papers.arxiv_2105_08439.integral_fourthDeriv_mul_beamDeflection`: global twice-iterated
  integration by parts on `(0, l₀) ∪ (l₀, l)`.
* `Papers.arxiv_2105_08439.inner_undampedBeamOp_skew`,
  `Papers.arxiv_2105_08439.inner_undampedBeamOp_self`,
  `Papers.arxiv_2105_08439.isDissipative_undampedBeamOp`,
  `Papers.arxiv_2105_08439.undampedBeamOp_injective`: skew-symmetry, energy preservation, and
  injectivity of `A`.
* `Papers.arxiv_2105_08439.inner_beamFeedbackCLM`,
  `Papers.arxiv_2105_08439.inner_beamFeedbackCLM_comm`,
  `Papers.arxiv_2105_08439.inner_dampedBeamOp_self`,
  `Papers.arxiv_2105_08439.inner_dampedBeamOp_self_nonpos`,
  `Papers.arxiv_2105_08439.isDissipative_dampedBeamOp`,
  `Papers.arxiv_2105_08439.dampedBeamOp_injective`: bilinear dissipation identity,
  dissipativity, and injectivity of `\tilde{A}`.

## Source correspondence

* `Asymptotic.tex`:
  * Lemma 1 (``, `line 322`): `inner_dampedBeamOp_self`,
    `inner_dampedBeamOp_self_nonpos`, `isDissipative_dampedBeamOp`.

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 3: Integration by parts, skew-symmetry, and dissipativity -/

section IntegrationByParts

variable {k : ℕ} (P : BeamShaker k)

/-- Restriction of a `BeamDeflection` to `[a, b] ⊆ [0, l]` preserves its continuous
representative pointwise. -/
theorem intervalRepresentativeL_restrictL_eq {a b : ℝ} (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ P.l) (u : BeamDeflection P.l) :
    ∀ t : Icc a b,
      W1p.intervalRepresentativeL hab
        (W1p.restrictL (fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩ :
          subInterval a b ≤ beamInterval P.l) (Wkp.lowerOrder 1 u.toWkp)) t =
      u.contRep P.l_pos ⟨t.1, ⟨ha.trans t.2.1, t.2.2.trans hb⟩⟩ := by
  have hsub : subInterval a b ≤ beamInterval P.l := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  let w₁ : W1p volume (subInterval a b) 2 := W1p.restrictL hsub (Wkp.lowerOrder 1 u.toWkp)
  let contSub : C(Icc a b, ℝ) :=
    ⟨fun t : Icc a b ↦ u.contRep P.l_pos ⟨t.1, ⟨ha.trans t.2.1, t.2.2.trans hb⟩⟩,
      ((u.contRep P.l_pos).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))⟩
  have heq : W1p.intervalRepresentativeL hab w₁ = contSub := by
    apply (W1p.intervalRepresentativeL_eq_iff hab w₁ contSub).2
    have hval1 : W1p.value w₁ =ᵐ[volume.restrict (Ioo a b)]
        W1p.value (Wkp.lowerOrder 1 u.toWkp) :=
      W1p.value_restrictL_ae hsub (Wkp.lowerOrder 1 u.toWkp)
    have hval2 : (W1p.value (Wkp.lowerOrder 1 u.toWkp) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ u.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x) := by
      rw [BeamDeflection.contRep_def]
      exact (W1p.value_ae_eq_intervalRepresentativeL P.l_pos _).filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hval1, hval2, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    have hxab : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hx0l : x ∈ Icc 0 P.l := ⟨ha.trans hxab.1, hxab.2.trans hb⟩
    rw [h1, h2, projIcc_of_mem hab.le hxab, projIcc_of_mem P.l_pos.le hx0l]
    rfl
  intro t
  exact congrArg (fun f : C(Icc a b, ℝ) ↦ f t) heq

/-- Restriction of a `BeamDeflection` to `[a, b] ⊆ [0, l]` preserves its derivative's
continuous representative pointwise. -/
theorem derivIntervalRepresentativeL_restrictL_eq {a b : ℝ} (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ P.l) (u : BeamDeflection P.l) :
    ∀ t : Icc a b,
      Wkp.derivIntervalRepresentativeL hab
        (Wkp.restrictL (fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩ :
          subInterval a b ≤ beamInterval P.l) 2 u.toWkp) t =
      u.derivContRep P.l_pos ⟨t.1, ⟨ha.trans t.2.1, t.2.2.trans hb⟩⟩ := by
  have hsub : subInterval a b ≤ beamInterval P.l := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  let u₂ : Wkp volume (subInterval a b) 2 2 := Wkp.restrictL hsub 2 u.toWkp
  let w₁ : W1p volume (subInterval a b) 2 := Wkp.derivW1pL a b 2 u₂
  let contSub : C(Icc a b, ℝ) :=
    ⟨fun t : Icc a b ↦ u.derivContRep P.l_pos ⟨t.1, ⟨ha.trans t.2.1, t.2.2.trans hb⟩⟩,
      ((u.derivContRep P.l_pos).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))⟩
  have heq : W1p.intervalRepresentativeL hab w₁ = contSub := by
    apply (W1p.intervalRepresentativeL_eq_iff hab w₁ contSub).2
    have hval1 : W1p.value w₁ =ᵐ[volume.restrict (Ioo a b)]
        W1p.gradient (Wkp.lowerOrder 1 u.toWkp) := by
      rw [Wkp.value_derivW1pL, Wkp.lowerOrder_restrictL, Wkp.restrictL_one]
      exact W1p.gradient_restrictL_ae hsub (Wkp.lowerOrder 1 u.toWkp)
    have hval2 : (W1p.gradient (Wkp.lowerOrder 1 u.toWkp) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ u.derivContRep P.l_pos (projIcc 0 P.l P.l_pos.le x) := by
      rw [BeamDeflection.derivContRep_def]
      exact (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL P.l_pos u.toWkp).filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hval1, hval2, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    have hxab : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hx0l : x ∈ Icc 0 P.l := ⟨ha.trans hxab.1, hxab.2.trans hb⟩
    rw [h1, h2, projIcc_of_mem hab.le hxab, projIcc_of_mem P.l_pos.le hx0l]
    rfl
  intro t
  rw [Wkp.derivIntervalRepresentativeL_def]
  exact congrArg (fun f : C(Icc a b, ℝ) ↦ f t) heq

private lemma wkp4SecondDeriv_ae_of_eq {a b : ℝ}
    (hsub : subInterval a b ≤ beamInterval P.l) (u : BeamDeflection P.l)
    (u4 : Wkp volume (subInterval a b) 2 4)
    (hae : (Wkp.value 4 u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] Wkp.value 2 u.toWkp) :
    (wkp4SecondDerivLp u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u.secondDeriv := by
  have hord2 : wkp4Order2 a b u4 = Wkp.restrictL hsub 2 u.toWkp := by
    apply (Wkp.restrictL_eq_of_value_ae_eq hsub 2 _).symm
    rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
    exact hae.symm
  have hgrad := Wkp.iteratedGradient_restrictL_ae hsub 1 u.toWkp
  filter_upwards [wkp4SecondDerivLp_ae u4, hgrad,
    u.secondDeriv_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x h1 h2 h3
  rw [h1, hord2, h2, h3]

private lemma integral_Ioo_split {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 P.l) volume) :
    ∫ x in Ioo 0 P.l, f x =
      (∫ x in (0 : ℝ)..P.l₀, f x) + ∫ x in P.l₀..P.l, f x := by
  have hf_int : IntervalIntegrable f volume 0 P.l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le).2 hf
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le P.l_pos.le]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩)))
    (hf_int.mono_set (uIcc_subset_uIcc
      (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩) right_mem_uIcc))).symm

private lemma mul_sub_mul_comm (a b c d : ℝ) : a * b - c * d = b * a - d * c := by
  rw [mul_comm a b, mul_comm c d]

private lemma integral_ibp_step1 {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ P.l)
    (u4 : Wkp volume (subInterval a b) 2 4) (w : BeamDeflection P.l) :
    ∫ x in a..b, wkp4FourthDeriv u4 x * w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x) =
      W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u4) ⟨b, right_mem_Icc.2 hab.le⟩ *
          w.contRep P.l_pos ⟨b, ⟨ha.trans hab.le, hb⟩⟩ -
        W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u4) ⟨a, left_mem_Icc.2 hab.le⟩ *
          w.contRep P.l_pos ⟨a, ⟨ha, hab.le.trans hb⟩⟩ -
        ∫ x in a..b, w.derivContRep P.l_pos (projIcc 0 P.l P.l_pos.le x) *
          wkp4ThirdDerivLp u4 x := by
  have hsub : subInterval a b ≤ beamInterval P.l := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab
    (W1p.restrictL hsub (Wkp.lowerOrder 1 w.toWkp)) (wkp4ThirdDerivW1p u4)
  rw [wkp4ThirdDerivW1p_gradient] at hibp
  have hlhs : ∫ t in a..b, W1p.intervalRepresentativeL hab
        (W1p.restrictL hsub (Wkp.lowerOrder 1 w.toWkp)) (projIcc a b hab.le t) *
        wkp4FourthDeriv u4 t =
      ∫ t in a..b, wkp4FourthDeriv u4 t * w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hab.le] at ht
    have htab : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have ht0l : t ∈ Icc 0 P.l := ⟨ha.trans htab.1, htab.2.trans hb⟩
    rw [projIcc_of_mem hab.le htab, projIcc_of_mem P.l_pos.le ht0l,
      intervalRepresentativeL_restrictL_eq P hab ha hb w ⟨t, htab⟩, mul_comm]
  have hrhs : ∫ t in a..b, W1p.gradient (W1p.restrictL hsub (Wkp.lowerOrder 1 w.toWkp)) t *
        W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u4) (projIcc a b hab.le t) =
      ∫ t in a..b, w.derivContRep P.l_pos (projIcc 0 P.l P.l_pos.le t) *
        wkp4ThirdDerivLp u4 t := by
    have hgrad : (W1p.gradient (W1p.restrictL hsub (Wkp.lowerOrder 1 w.toWkp)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo a b)]
        fun t ↦ w.derivContRep P.l_pos (projIcc 0 P.l P.l_pos.le t) := by
      have hae1 := W1p.gradient_restrictL_ae hsub (Wkp.lowerOrder 1 w.toWkp)
      have hae2 := (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL P.l_pos
        w.toWkp).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
      filter_upwards [hae1, hae2] with t h1 h2
      rw [h1, h2, BeamDeflection.derivContRep_def]
    have hrep := (W1p.value_ae_eq_intervalRepresentativeL hab (wkp4ThirdDerivW1p u4)).symm
    rw [wkp4ThirdDerivW1p_value] at hrep
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (hgrad.mul hrep)
    filter_upwards [hae, volume.ae_ne b] with t ht hne htI
    rw [uIoc_of_le hab.le] at htI
    exact ht ⟨htI.1, lt_of_le_of_ne htI.2 hne⟩
  have htr1 := W1p.intervalTraceL_apply hab (W1p.restrictL hsub (Wkp.lowerOrder 1 w.toWkp))
  have htr3 := W1p.intervalTraceL_apply hab (wkp4ThirdDerivW1p u4)
  have h1b := (congrArg Prod.snd htr1).trans
    (intervalRepresentativeL_restrictL_eq P hab ha hb w ⟨b, right_mem_Icc.2 hab.le⟩)
  have h1a := (congrArg Prod.fst htr1).trans
    (intervalRepresentativeL_restrictL_eq P hab ha hb w ⟨a, left_mem_Icc.2 hab.le⟩)
  have h3b := congrArg Prod.snd htr3
  have h3a := congrArg Prod.fst htr3
  rw [← hlhs, hibp, hrhs, mul_sub_mul_comm, h1b, h1a, h3b, h3a]

private lemma integral_ibp_step2 {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ P.l)
    (u4 : Wkp volume (subInterval a b) 2 4) (w : BeamDeflection P.l) :
    ∫ x in a..b, w.derivContRep P.l_pos (projIcc 0 P.l P.l_pos.le x) * wkp4ThirdDerivLp u4 x =
      W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u4) ⟨b, right_mem_Icc.2 hab.le⟩ *
          w.derivContRep P.l_pos ⟨b, ⟨ha.trans hab.le, hb⟩⟩ -
        W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u4) ⟨a, left_mem_Icc.2 hab.le⟩ *
          w.derivContRep P.l_pos ⟨a, ⟨ha, hab.le.trans hb⟩⟩ -
        ∫ x in a..b, wkp4SecondDerivLp u4 x * w.secondDeriv x := by
  have hsub : subInterval a b ≤ beamInterval P.l := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab
    (Wkp.derivW1pL a b 2 (Wkp.restrictL hsub 2 w.toWkp)) (wkp4SecondDerivW1p u4)
  rw [wkp4SecondDerivW1p_gradient] at hibp
  have hlhs : ∫ t in a..b, W1p.intervalRepresentativeL hab
        (Wkp.derivW1pL a b 2 (Wkp.restrictL hsub 2 w.toWkp)) (projIcc a b hab.le t) *
        wkp4ThirdDerivLp u4 t =
      ∫ t in a..b, w.derivContRep P.l_pos (projIcc 0 P.l P.l_pos.le t) *
        wkp4ThirdDerivLp u4 t := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hab.le] at ht
    have htab : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have ht0l : t ∈ Icc 0 P.l := ⟨ha.trans htab.1, htab.2.trans hb⟩
    rw [projIcc_of_mem hab.le htab, projIcc_of_mem P.l_pos.le ht0l,
      ← Wkp.derivIntervalRepresentativeL_def,
      derivIntervalRepresentativeL_restrictL_eq P hab ha hb w ⟨t, htab⟩]
  have hrhs : ∫ t in a..b, W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.restrictL hsub 2 w.toWkp)) t *
        W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u4) (projIcc a b hab.le t) =
      ∫ t in a..b, wkp4SecondDerivLp u4 t * w.secondDeriv t := by
    have hgrad : (W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.restrictL hsub 2 w.toWkp)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo a b)] w.secondDeriv := by
      have hae1 := Wkp.gradient_derivW1pL_ae (Wkp.restrictL hsub 2 w.toWkp)
      have hae2 := Wkp.iteratedGradient_restrictL_ae hsub 1 w.toWkp
      filter_upwards [hae1, hae2,
        w.secondDeriv_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
        with t h1 h2 h3
      rw [h1, h2, h3]
    have hrep := (W1p.value_ae_eq_intervalRepresentativeL hab (wkp4SecondDerivW1p u4)).symm
    rw [wkp4SecondDerivW1p_value] at hrep
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (hgrad.mul hrep)
    filter_upwards [hae, volume.ae_ne b] with t ht hne htI
    rw [uIoc_of_le hab.le] at htI
    exact (ht ⟨htI.1, lt_of_le_of_ne htI.2 hne⟩).trans (mul_comm _ _)
  have htr1 := W1p.intervalTraceL_apply hab (Wkp.derivW1pL a b 2 (Wkp.restrictL hsub 2 w.toWkp))
  have htr2 := W1p.intervalTraceL_apply hab (wkp4SecondDerivW1p u4)
  have h1b : (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 (Wkp.restrictL hsub 2 w.toWkp))).2 =
      w.derivContRep P.l_pos ⟨b, ⟨ha.trans hab.le, hb⟩⟩ := by
    rw [congrArg Prod.snd htr1, ← Wkp.derivIntervalRepresentativeL_def]
    exact derivIntervalRepresentativeL_restrictL_eq P hab ha hb w ⟨b, right_mem_Icc.2 hab.le⟩
  have h1a : (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 (Wkp.restrictL hsub 2 w.toWkp))).1 =
      w.derivContRep P.l_pos ⟨a, ⟨ha, hab.le.trans hb⟩⟩ := by
    rw [congrArg Prod.fst htr1, ← Wkp.derivIntervalRepresentativeL_def]
    exact derivIntervalRepresentativeL_restrictL_eq P hab ha hb w ⟨a, left_mem_Icc.2 hab.le⟩
  have h2b := congrArg Prod.snd htr2
  have h2a := congrArg Prod.fst htr2
  rw [← hlhs, hibp, hrhs, mul_sub_mul_comm, h1b, h1a, h2b, h2a]

private lemma integral_fourthDeriv_mul_beamDeflection_sub {a b : ℝ} (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ P.l) (u4 : Wkp volume (subInterval a b) 2 4)
    (w : BeamDeflection P.l) :
    ∫ x in a..b, wkp4FourthDeriv u4 x * w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x) =
      W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u4) ⟨b, right_mem_Icc.2 hab.le⟩ *
          w.contRep P.l_pos ⟨b, ⟨ha.trans hab.le, hb⟩⟩ -
        W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u4) ⟨a, left_mem_Icc.2 hab.le⟩ *
          w.contRep P.l_pos ⟨a, ⟨ha, hab.le.trans hb⟩⟩ -
        (W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u4) ⟨b, right_mem_Icc.2 hab.le⟩ *
            w.derivContRep P.l_pos ⟨b, ⟨ha.trans hab.le, hb⟩⟩ -
          W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u4) ⟨a, left_mem_Icc.2 hab.le⟩ *
            w.derivContRep P.l_pos ⟨a, ⟨ha, hab.le.trans hb⟩⟩) +
        ∫ x in a..b, wkp4SecondDerivLp u4 x * w.secondDeriv x := by
  rw [integral_ibp_step1 P hab ha hb u4 w, integral_ibp_step2 P hab ha hb u4 w]
  generalize ∫ x in a..b, wkp4SecondDerivLp u4 x * w.secondDeriv x = I2
  generalize W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u4) ⟨b, right_mem_Icc.2 hab.le⟩ *
      w.contRep P.l_pos ⟨b, ⟨ha.trans hab.le, hb⟩⟩ = T3b
  generalize W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u4) ⟨a, left_mem_Icc.2 hab.le⟩ *
      w.contRep P.l_pos ⟨a, ⟨ha, hab.le.trans hb⟩⟩ = T3a
  generalize W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u4) ⟨b, right_mem_Icc.2 hab.le⟩ *
      w.derivContRep P.l_pos ⟨b, ⟨ha.trans hab.le, hb⟩⟩ = T2b
  generalize W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u4) ⟨a, left_mem_Icc.2 hab.le⟩ *
      w.derivContRep P.l_pos ⟨a, ⟨ha, hab.le.trans hb⟩⟩ = T2a
  ring

private lemma wkp2_value_ae_eq_contRep (w : BeamDeflection P.l) :
    (Wkp.value 2 w.toWkp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      fun x ↦ w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x) := by
  rw [← Wkp.value_lowerOrder_one, BeamDeflection.contRep_def]
  exact W1p.value_ae_eq_intervalRepresentativeL (p := 2) P.l_pos (Wkp.lowerOrder 1 w.toWkp)

private lemma integral_fourthDeriv_split_ibp
    (uL : Wkp volume (subInterval 0 P.l₀) 2 4) (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (huL0 : W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (pt0L P) = 0)
    (huRl : W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptlR P) = 0)
    (hif : W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptl0R P))
    (w : BeamDeflection P.l) :
    (∫ x in (0 : ℝ)..P.l₀, wkp4FourthDeriv uL x * w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x)) +
      (∫ x in P.l₀..P.l, wkp4FourthDeriv uR x * w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x)) =
      (W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p uL) (ptl0L P) -
        W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p uR) (ptl0R P)) *
          w.evalAt P.l_pos (ptl0Full P) +
        ((∫ x in (0 : ℝ)..P.l₀, wkp4SecondDerivLp uL x * w.secondDeriv x) +
          ∫ x in P.l₀..P.l, wkp4SecondDerivLp uR x * w.secondDeriv x) := by
  have hibpL := integral_fourthDeriv_mul_beamDeflection_sub P P.l₀_pos le_rfl P.l₀_lt_l.le uL w
  have hibpR := integral_fourthDeriv_mul_beamDeflection_sub P P.l₀_lt_l P.l₀_pos.le le_rfl uR w
  have hw0 : w.contRep P.l_pos ⟨0, ⟨le_rfl, P.l_pos.le⟩⟩ = 0 := w.contRep_zero P.l_pos
  have hwl : w.contRep P.l_pos ⟨P.l, ⟨P.l_pos.le, le_rfl⟩⟩ = 0 := w.contRep_l P.l_pos
  have hw_evalL : w.contRep P.l_pos ⟨P.l₀, ⟨le_rfl.trans P.l₀_pos.le, P.l₀_lt_l.le⟩⟩ =
      w.evalAt P.l_pos (ptl0Full P) := by
    rw [BeamDeflection.evalAt_apply]; rfl
  have hw_evalR : w.contRep P.l_pos ⟨P.l₀, ⟨P.l₀_pos.le, P.l₀_lt_l.le.trans le_rfl⟩⟩ =
      w.evalAt P.l_pos (ptl0Full P) := by
    rw [BeamDeflection.evalAt_apply]; rfl
  have hL0 : W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL)
      ⟨0, left_mem_Icc.2 P.l₀_pos.le⟩ = 0 := huL0
  have hRl : W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR)
      ⟨P.l, right_mem_Icc.2 P.l₀_lt_l.le⟩ = 0 := huRl
  have hif' : W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL)
      ⟨P.l₀, right_mem_Icc.2 P.l₀_pos.le⟩ =
      W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR)
        ⟨P.l₀, left_mem_Icc.2 P.l₀_lt_l.le⟩ := hif
  have hL' : ∫ x in (0 : ℝ)..P.l₀, wkp4FourthDeriv uL x *
        w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x) =
      W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p uL) (ptl0L P) *
          w.evalAt P.l_pos (ptl0Full P) -
        W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptl0R P) *
          w.derivContRep P.l_pos (ptl0Full P) +
        ∫ x in (0 : ℝ)..P.l₀, wkp4SecondDerivLp uL x * w.secondDeriv x := by
    rw [hibpL, hw0, hL0, mul_zero, sub_zero, zero_mul, sub_zero, hw_evalL, hif']; rfl
  have hR' : ∫ x in P.l₀..P.l, wkp4FourthDeriv uR x *
        w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x) =
      -(W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p uR) (ptl0R P) *
          w.evalAt P.l_pos (ptl0Full P)) +
        W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptl0R P) *
          w.derivContRep P.l_pos (ptl0Full P) +
        ∫ x in P.l₀..P.l, wkp4SecondDerivLp uR x * w.secondDeriv x := by
    rw [hibpR, hwl, hRl, mul_zero, zero_sub, zero_mul, zero_sub, hw_evalR, sub_neg_eq_add]; rfl
  rw [hL', hR']
  generalize W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p uL) (ptl0L P) = J3L
  generalize W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p uR) (ptl0R P) = J3R
  generalize W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptl0R P) = M2
  generalize w.evalAt P.l_pos (ptl0Full P) = wl0
  generalize w.derivContRep P.l_pos (ptl0Full P) = w'l0
  generalize ∫ x in (0 : ℝ)..P.l₀, wkp4SecondDerivLp uL x * w.secondDeriv x = IL
  generalize ∫ x in P.l₀..P.l, wkp4SecondDerivLp uR x * w.secondDeriv x = IR
  ring

/-- Global twice-iterated integration by parts on `(0, l₀) ∪ (l₀, l)` against any
`w ∈ \overset{\circ}{H}^2(0, l)` for `ξ ∈ beamDomain P`. -/
theorem integral_fourthDeriv_mul_beamDeflection {ξ : BeamStateSpace P}
    (hξ : ξ ∈ beamDomain P) (w : BeamDeflection P.l) :
    P.rho * ⟪beamUndampedAccel P hξ, Wkp.value 2 w.toWkp⟫_ℝ =
      -beamJump P hξ * w.evalAt P.l_pos (ptl0Full P) - P.E * P.I * ⟪ξ.1.u, w⟫_ℝ := by
  let uL := beamDomainUL P hξ
  let uR := beamDomainUR P hξ
  let wf : ℝ → ℝ := fun x ↦ w.contRep P.l_pos (projIcc 0 P.l P.l_pos.le x)
  have hint_prod : IntegrableOn (fun x ↦ beamUndampedAccel P hξ x * wf x) (Ioo 0 P.l) volume := by
    have hL2 : IntegrableOn (fun x ↦ (beamUndampedAccel P hξ : ℝ → ℝ) x *
        (Wkp.value 2 w.toWkp : ℝ → ℝ) x) (Ioo 0 P.l) volume := by
      rw [IntegrableOn]
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        L2.integrable_inner (𝕜 := ℝ) (beamUndampedAccel P hξ) (Wkp.value 2 w.toWkp)
    refine hL2.congr_fun_ae ?_
    filter_upwards [wkp2_value_ae_eq_contRep P w] with x hx; rw [hx]
  have hinner : ⟪beamUndampedAccel P hξ, Wkp.value 2 w.toWkp⟫_ℝ =
      (∫ x in (0 : ℝ)..P.l₀, beamUndampedAccel P hξ x * wf x) +
        ∫ x in P.l₀..P.l, beamUndampedAccel P hξ x * wf x := by
    rw [L2.inner_def, ← integral_Ioo_split P hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [wkp2_value_ae_eq_contRep P w] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hleft : ∫ x in (0 : ℝ)..P.l₀, beamUndampedAccel P hξ x * wf x =
      -(P.E * P.I / P.rho) * ∫ x in (0 : ℝ)..P.l₀, wkp4FourthDeriv uL x * wf x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (beamUndampedAccel_ae_left P hξ)
    filter_upwards [hae, volume.ae_ne P.l₀] with x hx hne hxI
    rw [uIoc_of_le P.l₀_pos.le] at hxI
    rw [hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩]; ring
  have hright : ∫ x in P.l₀..P.l, beamUndampedAccel P hξ x * wf x =
      -(P.E * P.I / P.rho) * ∫ x in P.l₀..P.l, wkp4FourthDeriv uR x * wf x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (beamUndampedAccel_ae_right P hξ)
    filter_upwards [hae, volume.ae_ne P.l] with x hx hne hxI
    rw [uIoc_of_le P.l₀_lt_l.le] at hxI
    rw [hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩]; ring
  have hsec_int : IntegrableOn (fun x ↦ ξ.1.u.secondDeriv x * w.secondDeriv x)
      (Ioo 0 P.l) volume := by
    rw [IntegrableOn]
    simpa only [RCLike.inner_apply, conj_trivial] using
      L2.integrable_inner (𝕜 := ℝ) w.secondDeriv ξ.1.u.secondDeriv
  have hsecL : ∫ x in (0 : ℝ)..P.l₀, wkp4SecondDerivLp uL x * w.secondDeriv x =
      ∫ x in (0 : ℝ)..P.l₀, ξ.1.u.secondDeriv x * w.secondDeriv x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (wkp4SecondDeriv_ae_of_eq P (beam_sub_left_le P) ξ.1.u uL (beamDomainUL_ae P hξ))
    filter_upwards [hae, volume.ae_ne P.l₀] with x hx hne hxI
    rw [uIoc_of_le P.l₀_pos.le] at hxI; rw [hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩]
  have hsecR : ∫ x in P.l₀..P.l, wkp4SecondDerivLp uR x * w.secondDeriv x =
      ∫ x in P.l₀..P.l, ξ.1.u.secondDeriv x * w.secondDeriv x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (wkp4SecondDeriv_ae_of_eq P (beam_sub_right_le P) ξ.1.u uR (beamDomainUR_ae P hξ))
    filter_upwards [hae, volume.ae_ne P.l] with x hx hne hxI
    rw [uIoc_of_le P.l₀_lt_l.le] at hxI; rw [hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩]
  have hsec_sum : (∫ x in (0 : ℝ)..P.l₀, wkp4SecondDerivLp uL x * w.secondDeriv x) +
      (∫ x in P.l₀..P.l, wkp4SecondDerivLp uR x * w.secondDeriv x) = ⟪ξ.1.u, w⟫_ℝ := by
    rw [hsecL, hsecR, ← integral_Ioo_split P hsec_int, BeamDeflection.inner_eq_setIntegral]
  have hsplit_ibp := integral_fourthDeriv_split_ibp P uL uR (beamDomainUL_secondDeriv_zero P hξ)
    (beamDomainUR_secondDeriv_l P hξ) (beamDomain_secondDeriv_interface P hξ) w
  rw [hsec_sum] at hsplit_ibp
  rw [hinner, hleft, hright, ← mul_add, hsplit_ibp, beamJump_def]
  have hrho : P.rho ≠ 0 := P.rho_pos.ne'
  field_simp; ring

/-- Inner-product identity for `undampedBeamOp P` on `D(A)`. -/
theorem inner_undampedBeamOp_formula (ξ₁ ξ₂ : (undampedBeamOp P).domain) :
    ⟪(undampedBeamOp P ξ₁ : BeamStateSpace P), (ξ₂ : BeamStateSpace P)⟫_ℝ =
      P.E * P.I *
          (⟪beamDomainVH P (mem_beamDomain_of_undamped P ξ₁), ξ₂.1.1.u⟫_ℝ -
            ⟪ξ₁.1.1.u, beamDomainVH P (mem_beamDomain_of_undamped P ξ₂)⟫_ℝ) +
        P.kappa * (ξ₁.1.1.q * ξ₂.1.1.p - ξ₁.1.1.p * ξ₂.1.1.q) := by
  let h₁ := mem_beamDomain_of_undamped P ξ₁
  let h₂ := mem_beamDomain_of_undamped P ξ₂
  rw [Submodule.coe_inner, BeamAmbientSpace.inner_def, undampedBeamOp_apply P ξ₁]
  dsimp only
  have hibp := integral_fourthDeriv_mul_beamDeflection P h₁ (beamDomainVH P h₂)
  rw [beamDomainVH_value P h₂, ← beamDomainVH_evalAt_l0 P h₂] at hibp
  have hm : P.m * (1 / P.m * (beamJump P h₁ - P.kappa * ξ₁.1.1.p) * ξ₂.1.1.q) =
      beamJump P h₁ * ξ₂.1.1.q - P.kappa * ξ₁.1.1.p * ξ₂.1.1.q := by
    have hm0 : P.m ≠ 0 := P.m_pos.ne'; field_simp
  linarith only [hibp, hm]

/-- The undamped operator `A` is skew-symmetric on `D(A)` (`⟪A ξ₁, ξ₂⟫ = -⟪ξ₁, A ξ₂⟫`). -/
theorem inner_undampedBeamOp_skew (ξ₁ ξ₂ : (undampedBeamOp P).domain) :
    ⟪(undampedBeamOp P ξ₁ : BeamStateSpace P), (ξ₂ : BeamStateSpace P)⟫_ℝ =
      -⟪(ξ₁ : BeamStateSpace P), (undampedBeamOp P ξ₂ : BeamStateSpace P)⟫_ℝ := by
  have h1 := inner_undampedBeamOp_formula P ξ₁ ξ₂
  have h2 := inner_undampedBeamOp_formula P ξ₂ ξ₁
  have hcomm : ⟪(ξ₁ : BeamStateSpace P), (undampedBeamOp P ξ₂ : BeamStateSpace P)⟫_ℝ =
      ⟪(undampedBeamOp P ξ₂ : BeamStateSpace P), (ξ₁ : BeamStateSpace P)⟫_ℝ := real_inner_comm _ _
  rw [hcomm, h1, h2,
    real_inner_comm ξ₁.1.1.u (beamDomainVH P (mem_beamDomain_of_undamped P ξ₂)),
    real_inner_comm (beamDomainVH P (mem_beamDomain_of_undamped P ξ₁)) ξ₂.1.1.u]
  ring

/-- `⟪A ξ, ξ⟫ = 0` for all `ξ ∈ D(A)`. -/
theorem inner_undampedBeamOp_self (ξ : (undampedBeamOp P).domain) :
    ⟪(undampedBeamOp P ξ : BeamStateSpace P), (ξ : BeamStateSpace P)⟫_ℝ = 0 := by
  have h := inner_undampedBeamOp_skew P ξ ξ
  have hcomm : ⟪(ξ : BeamStateSpace P), (undampedBeamOp P ξ : BeamStateSpace P)⟫_ℝ =
      ⟪(undampedBeamOp P ξ : BeamStateSpace P), (ξ : BeamStateSpace P)⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at h
  linarith only [h]

/-- The undamped operator `A : D(A) → X₀` is injective. -/
theorem undampedBeamOp_injective : Function.Injective (undampedBeamOp P) := by
  intro ξ₁ ξ₂ h
  rw [← sub_eq_zero]
  suffices hsub : ∀ ξ : (undampedBeamOp P).domain, undampedBeamOp P ξ = 0 → ξ = 0 from
    hsub (ξ₁ - ξ₂) (by rw [(undampedBeamOp P).map_sub, h, sub_self])
  intro ξ h0
  have h0' : ((undampedBeamOp P ξ : BeamStateSpace P) : BeamAmbientSpace P) = 0 :=
    congrArg (fun x : BeamStateSpace P ↦ (x : BeamAmbientSpace P)) h0
  rw [undampedBeamOp_apply] at h0'
  have hvH : beamDomainVH P (mem_beamDomain_of_undamped P ξ) = 0 := congrArg BeamAmbientSpace.u h0'
  have ha : beamUndampedAccel P (mem_beamDomain_of_undamped P ξ) = 0 :=
    congrArg BeamAmbientSpace.v h0'
  have hq : ξ.1.1.q = 0 := congrArg BeamAmbientSpace.p h0'
  have hjump : beamJump P (mem_beamDomain_of_undamped P ξ) = P.kappa * ξ.1.1.p :=
    sub_eq_zero.mp (((mul_eq_zero.mp (congrArg BeamAmbientSpace.q h0')).resolve_left
      (one_div_ne_zero P.m_pos.ne')))
  have hibp := integral_fourthDeriv_mul_beamDeflection P (mem_beamDomain_of_undamped P ξ) ξ.1.1.u
  have hp_compat : ξ.1.1.u.evalAt P.l_pos (ptl0Full P) = ξ.1.1.p :=
    ((mem_compatibilitySubmodule_iff P ξ.1.1).mp ξ.1.2).symm
  rw [ha, inner_zero_left, mul_zero, hjump, hp_compat, real_inner_self_eq_norm_sq] at hibp
  have hkp : 0 ≤ P.kappa * ξ.1.1.p ^ 2 := mul_nonneg P.kappa_pos.le (sq_nonneg _)
  have hEI : 0 ≤ P.E * P.I * ‖ξ.1.1.u‖ ^ 2 := mul_nonneg (mul_pos P.E_pos P.I_pos).le (sq_nonneg _)
  have hp0 : ξ.1.1.p = 0 := sq_eq_zero_iff.mp
    (((mul_eq_zero.mp (by linarith only [hibp, hkp, hEI])).resolve_left P.kappa_pos.ne'))
  have hu0 : ξ.1.1.u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith only [hibp, hkp, hEI])).resolve_left
      (mul_pos P.E_pos P.I_pos).ne'))
  have hv0 : ξ.1.1.v = 0 := by
    rw [← beamDomainVH_value P (mem_beamDomain_of_undamped P ξ), hvH,
      BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero]
  exact Subtype.ext (Subtype.ext (BeamAmbientSpace.ext hu0 hv0 hp0 hq))

/-- Bilinear form formula for the feedback perturbation `K = beamFeedbackCLM P`. -/
theorem inner_beamFeedbackCLM (ξ η : BeamStateSpace P) :
    ⟪beamFeedbackCLM P ξ, η⟫_ℝ =
      -(∑ j : Fin k, P.alpha j *
          (∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.v x) *
            (∫ x in Ioo 0 P.l, P.secondDeriv j x * η.1.v x)) -
        P.alpha0 * (ξ.1.q * η.1.q) := by
  rw [Submodule.coe_inner, BeamAmbientSpace.inner_def, beamFeedbackCLM_apply_u,
    beamFeedbackCLM_apply_p, beamFeedbackCLM_apply_q, beamFeedbackCLM_apply_v]
  simp only [inner_zero_left, mul_zero, zero_mul, zero_add, add_zero, sum_inner, Finset.mul_sum]
  have hrho : P.rho ≠ 0 := P.rho_pos.ne'
  have hsum : (∑ j : Fin k, P.rho *
      ⟪(-(P.alpha j / P.rho) * ∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.v x) •
          P.secondDerivLp j, η.1.v⟫_ℝ) =
      -(∑ j : Fin k, P.alpha j * (∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.v x) *
        (∫ x in Ioo 0 P.l, P.secondDeriv j x * η.1.v x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, L2.inner_def]
    have hint : ∫ x in Ioo 0 P.l, ⟪P.secondDerivLp j x, η.1.v x⟫_ℝ =
        ∫ x in Ioo 0 P.l, P.secondDeriv j x * η.1.v x := by
      refine integral_congr_ae ?_
      filter_upwards [P.secondDerivLp_ae j] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hint]; field_simp
  rw [hsum]
  have hm : P.m * (-(P.alpha0 / P.m) * ξ.1.q * η.1.q) = -(P.alpha0 * (ξ.1.q * η.1.q)) := by
    have hm0 : P.m ≠ 0 := P.m_pos.ne'; field_simp
  linarith only [hm]

/-- Symmetry of the feedback perturbation `K`. -/
theorem inner_beamFeedbackCLM_comm (ξ η : BeamStateSpace P) :
    ⟪beamFeedbackCLM P ξ, η⟫_ℝ = ⟪ξ, beamFeedbackCLM P η⟫_ℝ := by
  have h1 := inner_beamFeedbackCLM P ξ η
  have h2 := inner_beamFeedbackCLM P η ξ
  have hcomm : ⟪ξ, beamFeedbackCLM P η⟫_ℝ = ⟪beamFeedbackCLM P η, ξ⟫_ℝ := real_inner_comm _ _
  rw [hcomm, h1, h2]
  exact congrArg₂ (· - ·) (congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)) (by ring)

/-- Exact dissipation identity for `\tilde{A}`. -/
theorem inner_dampedBeamOp_self (ξ : (dampedBeamOp P).domain) :
    ⟪(dampedBeamOp P ξ : BeamStateSpace P), (ξ : BeamStateSpace P)⟫_ℝ =
      -(∑ j : Fin k, P.alpha j * (∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.1.v x) ^ 2) -
        P.alpha0 * ξ.1.1.q ^ 2 := by
  have hξeq : (ξ : BeamStateSpace P) = (toUndampedDomain P ξ : BeamStateSpace P) := rfl
  rw [dampedBeamOp_apply P ξ, inner_add_left, hξeq, inner_undampedBeamOp_self P _, add_zero,
    ← hξeq, inner_beamFeedbackCLM]
  simp only [sq, mul_assoc]

/-- Nonpositivity of `⟪\tilde{A} ξ, ξ⟫` for all `ξ ∈ D(\tilde{A})`. -/
theorem inner_dampedBeamOp_self_nonpos (ξ : (dampedBeamOp P).domain) :
    ⟪(dampedBeamOp P ξ : BeamStateSpace P), (ξ : BeamStateSpace P)⟫_ℝ ≤ 0 := by
  rw [inner_dampedBeamOp_self]
  have h1 : 0 ≤ ∑ j : Fin k, P.alpha j *
      (∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.1.v x) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
  have h2 : 0 ≤ P.alpha0 * ξ.1.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
  linarith only [h1, h2]

/-- `\tilde{A}` is dissipative on `BeamStateSpace P`. -/
theorem isDissipative_dampedBeamOp : TauCeti.Semigroups.IsDissipative (dampedBeamOp P) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).2 (inner_dampedBeamOp_self_nonpos P)

/-- `A` is dissipative on `BeamStateSpace P`. -/
theorem isDissipative_undampedBeamOp : TauCeti.Semigroups.IsDissipative (undampedBeamOp P) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).2 fun ξ ↦
    (inner_undampedBeamOp_self P ξ).le

/-- The closed-loop operator `\tilde{A} : D(\tilde{A}) → X₀` is injective. -/
theorem dampedBeamOp_injective : Function.Injective (dampedBeamOp P) := by
  intro ξ₁ ξ₂ h
  rw [← sub_eq_zero]
  suffices hsub : ∀ ξ : (dampedBeamOp P).domain, dampedBeamOp P ξ = 0 → ξ = 0 from
    hsub (ξ₁ - ξ₂) (by rw [(dampedBeamOp P).map_sub, h, sub_self])
  intro ξ h0
  have hinner := inner_dampedBeamOp_self P ξ
  rw [h0, inner_zero_left] at hinner
  let f : Fin k → ℝ := fun i ↦ P.alpha i * (∫ x in Ioo 0 P.l, P.secondDeriv i x * ξ.1.1.v x) ^ 2
  have hsum : 0 ≤ ∑ i : Fin k, f i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.alpha_pos i).le (sq_nonneg _)
  have hq_nonneg : 0 ≤ P.alpha0 * ξ.1.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
  have hq0 : ξ.1.1.q = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
    change 0 = -(∑ i : Fin k, f i) - P.alpha0 * ξ.1.1.q ^ 2 at hinner
    linarith only [hinner, hsum, hq_nonneg])).resolve_left P.alpha0_pos.ne')
  have hj0 : ∀ j : Fin k, ∫ x in Ioo 0 P.l, P.secondDeriv j x * ξ.1.1.v x = 0 := fun j ↦ by
    have hterm_le : f j ≤ ∑ i : Fin k, f i :=
      Finset.single_le_sum (f := f) (fun i _ ↦ mul_nonneg (P.alpha_pos i).le (sq_nonneg _))
        (Finset.mem_univ j)
    have hterm_ge : 0 ≤ f j := mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
    have hterm0 : f j = 0 := by
      change 0 = -(∑ i : Fin k, f i) - P.alpha0 * ξ.1.1.q ^ 2 at hinner
      linarith only [hinner, hterm_le, hterm_ge, hq_nonneg]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (P.alpha_pos j).ne')
  have hK0 : beamFeedbackCLM P ξ.1 = 0 := by
    apply Subtype.ext; apply BeamAmbientSpace.ext
    · exact beamFeedbackCLM_apply_u P ξ.1
    · rw [beamFeedbackCLM_apply_v]; simp [hj0]
    · exact beamFeedbackCLM_apply_p P ξ.1
    · rw [beamFeedbackCLM_apply_q, hq0, mul_zero]; rfl
  have hA0 : undampedBeamOp P (toUndampedDomain P ξ) = 0 := by
    have hd := dampedBeamOp_apply P ξ; rw [h0, hK0, zero_add] at hd; exact hd.symm
  exact Subtype.ext (congrArg (fun z : (undampedBeamOp P).domain ↦ (z : BeamStateSpace P))
    (undampedBeamOp_injective P (hA0.trans (undampedBeamOp P).map_zero.symm)))

end IntegrationByParts

end

end Papers.arxiv_2105_08439

end
