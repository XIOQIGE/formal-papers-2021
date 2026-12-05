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

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Papers.arxiv_2105_08439.AsymptoticStability
public import Papers.arxiv_2105_08439.CompactnessAndSemigroup
public import Papers.arxiv_2105_08439.ComplexSpectrum
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.IteratedPrimitives
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.Poincare
public import Papers.arxiv_2105_08439.Sobolev4
public import Papers.arxiv_2105_08439.StateSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational

/-!
# Non-Degenerate Strongly Stabilizing Witness (`l = 1`, `l₀ = (√2)⁻¹`)

This module constructs an explicit non-degenerate physical beam-shaker configuration
`irrationalBeamShaker : BeamShaker 1` with `l = 1`, irrational shaker coordinate `l₀ = (√2)⁻¹`,
unit mechanical parameters `E = I = ρ = m = ϰ = α₀ = α₁ = 1`, and a smooth actuator shape
supported on `[1 / 8, 3 / 8]`, and proves unconditionally under standard Lean axioms that the
closed-loop `C₀`-contraction semigroup `(dampedBeamSemigroup irrationalBeamShaker)` is strongly
asymptotically stable (`arXiv:2105.08439`, Section 5).

## Main declarations

* `Papers.arxiv_2105_08439.irrationalBeamShaker`: concrete `BeamShaker 1` witness with irrational
  shaker ratio `l₀ / l = (√2)⁻¹` disjoint from `[1 / 8, 3 / 8]`.
* `Papers.arxiv_2105_08439.irrationalBeamShaker_eigenvector_observable`: every complexified
  open-loop eigenvector of `irrationalBeamShaker` satisfies `IsObservableBeamState`.
* `Papers.arxiv_2105_08439.isStronglyStable_dampedBeamSemigroup_irrational`: strong asymptotic
  stability of the closed-loop semigroup for `irrationalBeamShaker`.

## Source correspondence

* `Asymptotic.tex`:
  * Theorem 2 (``, `lines 477–479`): `irrationalBeamShaker`,
    `irrationalBeamShaker_eigenvector_observable`,
    `isStronglyStable_dampedBeamSemigroup_irrational`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

section StabilizingWitness

private def witnessBump : ContDiffBump (1 / 4 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- Concrete non-degenerate `BeamShaker 1` configuration with `l = 1`, irrational shaker
position `l₀ = (√2)⁻¹ ∈ (0, 1)`, unit physical/feedback parameters, and an actuator bump
supported in `[1 / 8, 3 / 8]`. -/
def irrationalBeamShaker : BeamShaker 1 where
  l := 1
  l₀ := (Real.sqrt 2)⁻¹
  E := 1
  I := 1
  rho := 1
  m := 1
  kappa := 1
  alpha0 := 1
  alpha _ := 1
  psi _ := witnessBump
  l_pos := zero_lt_one
  l₀_pos := by positivity
  l₀_lt_l := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact inv_lt_one_of_one_lt₀ h1
  E_pos := zero_lt_one
  I_pos := zero_lt_one
  rho_pos := zero_lt_one
  m_pos := zero_lt_one
  kappa_pos := zero_lt_one
  alpha0_pos := zero_lt_one
  alpha_pos _ := zero_lt_one
  psi_contDiff _ := witnessBump.contDiff.contDiffOn
  psi_support _ := by
    rw [witnessBump.tsupport_eq]
    have hs2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hl₀ : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) hs2
    refine ⟨?_, ?_, ?_⟩
    · simp only [witnessBump, Metric.mem_closedBall, Real.dist_eq, not_le]
      norm_num
    · simp only [witnessBump, Metric.mem_closedBall, Real.dist_eq, not_le]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [witnessBump, Metric.mem_closedBall, Real.dist_eq, not_le]
      norm_num

@[simp] theorem irrationalBeamShaker_l : irrationalBeamShaker.l = 1 := (rfl)
@[simp] theorem irrationalBeamShaker_l0 : irrationalBeamShaker.l₀ = (Real.sqrt 2)⁻¹ := (rfl)
@[simp] theorem irrationalBeamShaker_E : irrationalBeamShaker.E = 1 := (rfl)
@[simp] theorem irrationalBeamShaker_I : irrationalBeamShaker.I = 1 := (rfl)
@[simp] theorem irrationalBeamShaker_rho : irrationalBeamShaker.rho = 1 := (rfl)
@[simp] theorem irrationalBeamShaker_m : irrationalBeamShaker.m = 1 := (rfl)
@[simp] theorem irrationalBeamShaker_kappa : irrationalBeamShaker.kappa = 1 := (rfl)

private lemma irrationalBeamShaker_l0_irrational : Irrational irrationalBeamShaker.l₀ :=
  irrational_inv_iff.mpr irrational_sqrt_two

private lemma ae_restrict_Ioo_glue_split {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (uL : W1p volume (subInterval a c) 2) (uR : W1p volume (subInterval c b) 2)
    (f : ℝ → ℝ)
    (hL : (W1p.value uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a c)] f)
    (hR : (W1p.value uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c b)] f)
    (hmatch : W1p.intervalRepresentativeL hac uL ⟨c, right_mem_Icc.2 hac.le⟩ =
      W1p.intervalRepresentativeL hcb uR ⟨c, left_mem_Icc.2 hcb.le⟩) :
    ∃ g : ℝ → ℝ,
      (g = fun x ↦ if x ≤ c then W1p.gradient uL x else W1p.gradient uR x) ∧
      MemLp g 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume (subInterval a b) f g 1 := by
  have hab : a < b := hac.trans hcb
  let gL_lp := W1p.gradient uL
  let gR_lp := W1p.gradient uR
  let indL : ℝ → ℝ := (Ioo a c).indicator (gL_lp : ℝ → ℝ)
  let indR : ℝ → ℝ := (Ioo c b).indicator (gR_lp : ℝ → ℝ)
  let g : ℝ → ℝ := fun x ↦ if x ≤ c then gL_lp x else gR_lp x
  have hnec_ae : ∀ᵐ x ∂volume.restrict (Ioo a b), x ≠ c := ae_restrict_of_ae (volume.ae_ne c)
  have hmL : MemLp indL 2 (volume.restrict (Ioo a b)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hcb.le)]
    exact Lp.memLp gL_lp
  have hmR : MemLp indR 2 (volume.restrict (Ioo a b)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hac.le)]
    exact Lp.memLp gR_lp
  have hge_ae : (fun x ↦ indL x + indR x) =ᵐ[volume.restrict (Ioo a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnec_ae] with x hx hnec
    dsimp only [indL, indR, g]
    rcases lt_or_gt_of_ne hnec with hlt | hgt
    · have hxL : x ∈ Ioo a c := ⟨hx.1, hlt⟩
      rw [indicator_of_mem hxL, indicator_of_notMem
        (fun hR' : x ∈ Ioo c b ↦ not_lt.mpr hlt.le hR'.1), add_zero]
      split_ifs with hxc
      · rfl
      · exact False.elim (hxc hlt.le)
    · have hxR : x ∈ Ioo c b := ⟨hgt, hx.2⟩
      rw [indicator_of_notMem (fun hL' : x ∈ Ioo a c ↦ not_lt.mpr hgt.le hL'.2),
        indicator_of_mem hxR, zero_add]
      split_ifs with hxc
      · exact False.elim ((not_le.mpr hgt) hxc)
      · rfl
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo a b)) := (hmL.add hmR).ae_eq hge_ae
  have hg_int : IntegrableOn g (Ioo a b) volume := hg_memLp.integrable (by norm_num)
  have hfL_rep : (W1p.value uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a c)]
      fun x ↦ W1p.intervalRepresentativeL hac uL (projIcc a c hac.le x) :=
    W1p.value_ae_eq_intervalRepresentativeL hac uL
  have hfR_rep : (W1p.value uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c b)]
      fun x ↦ W1p.intervalRepresentativeL hcb uR (projIcc c b hcb.le x) :=
    W1p.value_ae_eq_intervalRepresentativeL hcb uR
  let F : ℝ → ℝ := fun x ↦ if x ≤ c
    then W1p.intervalRepresentativeL hac uL (projIcc a c hac.le x)
    else W1p.intervalRepresentativeL hcb uR (projIcc c b hcb.le x)
  have hF_eq : ∀ x ∈ Icc a b,
      F x = W1p.intervalRepresentativeL hac uL ⟨a, left_mem_Icc.2 hac.le⟩ + ∫ s in a..x, g s := by
    intro x hx
    have hftcL : ∀ y (hy : y ∈ Icc a c), W1p.intervalRepresentativeL hac uL ⟨y, hy⟩ =
        W1p.intervalRepresentativeL hac uL ⟨a, left_mem_Icc.2 hac.le⟩ +
          ∫ s in a..y, g s := by
      intro y hy
      have h1 := W1p.integral_gradient_eq_intervalRepresentativeL_sub hac uL
        ⟨a, left_mem_Icc.2 hac.le⟩ ⟨y, hy⟩
      have h2 : ∫ s in a..y, (gL_lp : ℝ → ℝ) s = ∫ s in a..y, g s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le hy.1] at hs
        dsimp only [g]
        split_ifs with hsc
        · rfl
        · exact False.elim (hsc (hs.2.trans hy.2))
      rw [← h2]
      linarith
    rcases le_or_gt x c with hxc | hcx
    · have hxL : x ∈ Icc a c := ⟨hx.1, hxc⟩
      dsimp only [F]
      rw [projIcc_of_mem hac.le hxL]
      split_ifs with hxc'
      · exact hftcL x hxL
      · exact False.elim (hxc' hxc)
    · have hxR : x ∈ Icc c b := ⟨hcx.le, hx.2⟩
      have hcL : c ∈ Icc a c := right_mem_Icc.2 hac.le
      have h1 := W1p.integral_gradient_eq_intervalRepresentativeL_sub hcb uR
        ⟨c, left_mem_Icc.2 hcb.le⟩ ⟨x, hxR⟩
      have h2 : ∫ s in c..x, (gR_lp : ℝ → ℝ) s = ∫ s in c..x, g s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le hcx.le] at hs
        dsimp only [g]
        split_ifs with hsc
        · exact False.elim ((not_le.mpr hs.1) hsc)
        · rfl
      have hint_acx : (∫ s in a..c, g s) + ∫ s in c..x, g s = ∫ s in a..x, g s := by
        have hIab : IntervalIntegrable g volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg_int
        exact intervalIntegral.integral_add_adjacent_intervals
          (hIab.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hac.le, hcb.le⟩)))
          (hIab.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hac.le, hcb.le⟩)
            (Icc_subset_uIcc ⟨hx.1, hx.2⟩)))
      have hc_eq := hftcL c hcL
      dsimp only [F]
      rw [projIcc_of_mem hcb.le hxR]
      split_ifs with hxc'
      · exact False.elim ((not_le.mpr hcx) hxc')
      · linarith
  have hf_ae : f =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.intervalRepresentativeL hac uL ⟨a, left_mem_Icc.2 hac.le⟩ + ∫ s in a..x, g s := by
    have hf_F : F =ᵐ[volume.restrict (Ioo a b)] f := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have hL1 := (ae_restrict_iff' measurableSet_Ioo).1 (hfL_rep.symm.trans hL)
      have hR1 := (ae_restrict_iff' measurableSet_Ioo).1 (hfR_rep.symm.trans hR)
      filter_upwards [hL1, hR1, volume.ae_ne c] with x hxL hxR hnec hx
      rcases lt_or_gt_of_ne hnec with hlt | hgt
      · dsimp only [F]
        split_ifs with hxc
        · exact hxL ⟨hx.1, hlt⟩
        · exact False.elim (hxc hlt.le)
      · dsimp only [F]
        split_ifs with hxc
        · exact False.elim ((not_le.mpr hgt) hxc)
        · exact hxR ⟨hgt, hx.2⟩
    filter_upwards [hf_F.symm, ae_restrict_mem measurableSet_Ioo] with x hxf hx
    rw [hxf, hF_eq x (Ioo_subset_Icc_self hx)]
  have hderiv : HasWeakLineDerivOn volume (subInterval a b)
      (fun x ↦ W1p.intervalRepresentativeL hac uL ⟨a, left_mem_Icc.2 hac.le⟩ + ∫ s in a..x, g s)
      g 1 := by
    have h0 := (hasWeakLineDerivOn_const
      (W1p.intervalRepresentativeL hac uL ⟨a, left_mem_Icc.2 hac.le⟩)).add
      (hasWeakLineDerivOn_intervalIntegral_left hg_int)
    exact h0.congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  exact ⟨g, rfl, hg_memLp, hderiv.congr_ae hf_ae.symm⟩

private lemma beamDomain_glue_u_wkp4 {k : ℕ} (P : BeamShaker k) {ξ : BeamStateSpace P}
    (hξ : ξ ∈ beamDomain P) (hjump0 : beamJump P hξ = 0) :
    ∃ u4 : Wkp volume (beamInterval P.l) 2 4,
      (Wkp.value 4 u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] Wkp.value 2 ξ.1.u.toWkp ∧
      (wkp4SecondDerivLp u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] ξ.1.u.secondDeriv ∧
      W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        ⟨0, left_mem_Icc.2 P.l_pos.le⟩ = 0 ∧
      W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        ⟨P.l, right_mem_Icc.2 P.l_pos.le⟩ = 0 ∧
      (wkp4FourthDeriv u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
        fun x ↦ -(P.rho / (P.E * P.I)) * beamUndampedAccel P hξ x := by
  let uL := beamDomainUL P hξ
  let uR := beamDomainUR P hξ
  have hsec_match : W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptl0R P) :=
    beamDomain_secondDeriv_interface P hξ
  have hthird_match : W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p uL) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p uR) (ptl0R P) := by
    rw [beamJump_def] at hjump0
    have hEI : P.E * P.I ≠ 0 := (mul_pos P.E_pos P.I_pos).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hjump0).resolve_left hEI)
  have huL_2_ae : (W1p.value (wkp4SecondDerivW1p uL) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      ξ.1.u.secondDeriv := by
    rw [wkp4SecondDerivW1p_value]
    have hord2 : wkp4Order2 0 P.l₀ uL = Wkp.restrictL (beam_sub_left_le P) 2 ξ.1.u.toWkp := by
      apply (Wkp.restrictL_eq_of_value_ae_eq (beam_sub_left_le P) 2 _).symm
      rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
      exact (beamDomainUL_ae P hξ).symm
    have hgrad := Wkp.iteratedGradient_restrictL_ae (beam_sub_left_le P) 1 ξ.1.u.toWkp
    filter_upwards [wkp4SecondDerivLp_ae uL, hgrad,
      ξ.1.u.secondDeriv_ae.filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))] with x h1 h2 h3
    rw [h1, hord2, h2, h3]
  have huR_2_ae : (W1p.value (wkp4SecondDerivW1p uR) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      ξ.1.u.secondDeriv := by
    rw [wkp4SecondDerivW1p_value]
    have hord2 : wkp4Order2 P.l₀ P.l uR =
        Wkp.restrictL (beam_sub_right_le P) 2 ξ.1.u.toWkp := by
      apply (Wkp.restrictL_eq_of_value_ae_eq (beam_sub_right_le P) 2 _).symm
      rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
      exact (beamDomainUR_ae P hξ).symm
    have hgrad := Wkp.iteratedGradient_restrictL_ae (beam_sub_right_le P) 1 ξ.1.u.toWkp
    filter_upwards [wkp4SecondDerivLp_ae uR, hgrad,
      ξ.1.u.secondDeriv_ae.filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))] with x h1 h2 h3
    rw [h1, hord2, h2, h3]
  obtain ⟨m3_fun, hm3_eq, hm3_memLp, hm3_weak⟩ := ae_restrict_Ioo_glue_split P.l₀_pos P.l₀_lt_l
    (wkp4SecondDerivW1p uL) (wkp4SecondDerivW1p uR) ξ.1.u.secondDeriv huL_2_ae huR_2_ae hsec_match
  let m3_lp : L2Interval P.l := hm3_memLp.toLp m3_fun
  have hm3_lp_ae : (m3_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] m3_fun := hm3_memLp.coeFn_toLp
  have hm3L_ae : (W1p.value (wkp4ThirdDerivW1p uL) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      m3_fun := by
    rw [wkp4ThirdDerivW1p_value, ← wkp4SecondDerivW1p_gradient, hm3_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    split_ifs with hxc
    · rfl
    · exact False.elim (hxc hx.2.le)
  have hm3R_ae : (W1p.value (wkp4ThirdDerivW1p uR) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      m3_fun := by
    rw [wkp4ThirdDerivW1p_value, ← wkp4SecondDerivW1p_gradient, hm3_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    split_ifs with hxc
    · exact False.elim ((not_le.mpr hx.1) hxc)
    · rfl
  obtain ⟨m4_fun, hm4_eq, hm4_memLp, hm4_weak⟩ := ae_restrict_Ioo_glue_split P.l₀_pos P.l₀_lt_l
    (wkp4ThirdDerivW1p uL) (wkp4ThirdDerivW1p uR) m3_fun hm3L_ae hm3R_ae hthird_match
  let m4_lp : L2Interval P.l := hm4_memLp.toLp m4_fun
  have hm4_lp_ae : (m4_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] m4_fun := hm4_memLp.coeFn_toLp
  have hm3_weak_lp : HasWeakLineDerivOn volume (beamInterval P.l) (ξ.1.u.secondDeriv : ℝ → ℝ)
      (m3_lp : ℝ → ℝ) 1 :=
    hm3_weak.congr_ae_deriv hm3_lp_ae.symm
  have hm4_weak_lp : HasWeakLineDerivOn volume (beamInterval P.l) (m3_lp : ℝ → ℝ)
      (m4_lp : ℝ → ℝ) 1 :=
    (hm4_weak.congr_ae hm3_lp_ae.symm).congr_ae_deriv hm4_lp_ae.symm
  obtain ⟨m2, hm2_val, -, hm2_grad2⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
    (Lp.memLp ξ.1.u.secondDeriv) (Lp.memLp m3_lp) (Lp.memLp m4_lp) hm3_weak_lp hm4_weak_lp
  have hm_u : (fun x ↦ Wkp.iteratedGradient 1 ξ.1.u.toWkp x 1) =ᵐ[volume.restrict (Ioo 0 P.l)]
      Wkp.value 2 m2 := by
    filter_upwards [ξ.1.u.secondDeriv_ae, hm2_val] with x hx1 hx2
    rw [← hx1, hx2]
  obtain ⟨u4, hu4_val, hu4_secW1p, -, hu4_fourth⟩ :=
    wkp4_of_secondDeriv_mem_wkp2 ξ.1.u.toWkp m2 hm_u
  have hu4_sec_ae : (W1p.value (wkp4SecondDerivW1p u4) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      ξ.1.u.secondDeriv := by
    rw [hu4_secW1p, Wkp.value_lowerOrder_one]
    exact hm2_val
  have hu4_sec0 : W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
      ⟨0, left_mem_Icc.2 P.l_pos.le⟩ = 0 := by
    have heqL : EqOn
        (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
          (projIcc 0 P.l P.l_pos.le x))
        (fun x ↦ W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL)
          (projIcc 0 P.l₀ P.l₀_pos.le x)) (Ioo 0 P.l₀) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
        ((W1p.intervalRepresentativeL P.l_pos _).continuous.comp continuous_projIcc).continuousOn
        ((W1p.intervalRepresentativeL P.l₀_pos _).continuous.comp continuous_projIcc).continuousOn
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have h1 := (ae_restrict_iff' measurableSet_Ioo).1
        ((W1p.value_ae_eq_intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)).filter_mono
          (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl)))
      have h2 := (ae_restrict_iff' measurableSet_Ioo).1
        (W1p.value_ae_eq_intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL))
      have h3 := (ae_restrict_iff' measurableSet_Ioo).1 huL_2_ae
      have h4 := (ae_restrict_iff' measurableSet_Ioo).1 (hu4_sec_ae.filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl)))
      filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hxL hx4 hxI
      rw [← hx1 hxI, hx4 hxI, ← hxL hxI, hx2 hxI]
    have ht0 : Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        (projIcc 0 P.l P.l_pos.le x)) (𝓝 0)
        (𝓝 (W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
          ⟨0, left_mem_Icc.2 P.l_pos.le⟩)) := by
      have h0 := (((W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)).continuous.comp
        (continuous_projIcc (h := P.l_pos.le))).continuousAt (x := 0)).tendsto
      have hpt : projIcc 0 P.l P.l_pos.le 0 = ⟨0, left_mem_Icc.2 P.l_pos.le⟩ :=
        Subtype.ext (by simp)
      change Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        (projIcc 0 P.l P.l_pos.le x)) (𝓝 0)
        (𝓝 (W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
          (projIcc 0 P.l P.l_pos.le 0))) at h0
      rwa [hpt] at h0
    have htL0 : Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL)
        (projIcc 0 P.l₀ P.l₀_pos.le x)) (𝓝 0)
        (𝓝 (W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (pt0L P))) := by
      have h0 := (((W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL)).continuous.comp
        (continuous_projIcc (h := P.l₀_pos.le))).continuousAt (x := 0)).tendsto
      have hpt : projIcc 0 P.l₀ P.l₀_pos.le 0 = pt0L P := Subtype.ext (by simp)
      change Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL)
        (projIcc 0 P.l₀ P.l₀_pos.le x)) (𝓝 0)
        (𝓝 (W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL)
          (projIcc 0 P.l₀ P.l₀_pos.le 0))) at h0
      rwa [hpt] at h0
    have hlim1 := ht0.mono_left (nhdsWithin_le_nhds (s := Ioo 0 P.l₀))
    have hlim2 : Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        (projIcc 0 P.l P.l_pos.le x)) (𝓝[Ioo 0 P.l₀] 0)
        (𝓝 (W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p uL) (pt0L P))) := by
      refine (htL0.mono_left (nhdsWithin_le_nhds (s := Ioo 0 P.l₀))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (heqL hx).symm
    have hne : (𝓝[Ioo 0 P.l₀] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo P.l₀_pos.ne ▸ left_mem_Icc.2 P.l₀_pos.le)
    have heq0 := tendsto_nhds_unique hlim1 hlim2
    exact heq0.trans (beamDomainUL_secondDeriv_zero P hξ)
  have hu4_secl : W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
      ⟨P.l, right_mem_Icc.2 P.l_pos.le⟩ = 0 := by
    have heqR : EqOn
        (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
          (projIcc 0 P.l P.l_pos.le x))
        (fun x ↦ W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR)
          (projIcc P.l₀ P.l P.l₀_lt_l.le x)) (Ioo P.l₀ P.l) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
        ((W1p.intervalRepresentativeL P.l_pos _).continuous.comp continuous_projIcc).continuousOn
        ((W1p.intervalRepresentativeL P.l₀_lt_l _).continuous.comp continuous_projIcc).continuousOn
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have h1 := (ae_restrict_iff' measurableSet_Ioo).1
        ((W1p.value_ae_eq_intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)).filter_mono
          (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl)))
      have h2 := (ae_restrict_iff' measurableSet_Ioo).1
        (W1p.value_ae_eq_intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR))
      have h3 := (ae_restrict_iff' measurableSet_Ioo).1 huR_2_ae
      have h4 := (ae_restrict_iff' measurableSet_Ioo).1 (hu4_sec_ae.filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl)))
      filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hxR hx4 hxI
      rw [← hx1 hxI, hx4 hxI, ← hxR hxI, hx2 hxI]
    have htl : Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        (projIcc 0 P.l P.l_pos.le x)) (𝓝 P.l)
        (𝓝 (W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
          ⟨P.l, right_mem_Icc.2 P.l_pos.le⟩)) := by
      have hl := (((W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)).continuous.comp
        (continuous_projIcc (h := P.l_pos.le))).continuousAt (x := P.l)).tendsto
      have hpt : projIcc 0 P.l P.l_pos.le P.l = ⟨P.l, right_mem_Icc.2 P.l_pos.le⟩ :=
        Subtype.ext (by simp)
      change Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        (projIcc 0 P.l P.l_pos.le x)) (𝓝 P.l)
        (𝓝 (W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
          (projIcc 0 P.l P.l_pos.le P.l))) at hl
      rwa [hpt] at hl
    have htRl : Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR)
        (projIcc P.l₀ P.l P.l₀_lt_l.le x)) (𝓝 P.l)
        (𝓝 (W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptlR P))) := by
      have hl := (((W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR)).continuous.comp
        (continuous_projIcc (h := P.l₀_lt_l.le))).continuousAt (x := P.l)).tendsto
      have hpt : projIcc P.l₀ P.l P.l₀_lt_l.le P.l = ptlR P := Subtype.ext (by simp)
      change Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR)
        (projIcc P.l₀ P.l P.l₀_lt_l.le x)) (𝓝 P.l)
        (𝓝 (W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR)
          (projIcc P.l₀ P.l P.l₀_lt_l.le P.l))) at hl
      rwa [hpt] at hl
    have hlim1 := htl.mono_left (nhdsWithin_le_nhds (s := Ioo P.l₀ P.l))
    have hlim2 : Tendsto (fun x ↦ W1p.intervalRepresentativeL P.l_pos (wkp4SecondDerivW1p u4)
        (projIcc 0 P.l P.l_pos.le x)) (𝓝[Ioo P.l₀ P.l] P.l)
        (𝓝 (W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p uR) (ptlR P))) := by
      refine (htRl.mono_left (nhdsWithin_le_nhds (s := Ioo P.l₀ P.l))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (heqR hx).symm
    have hne : (𝓝[Ioo P.l₀ P.l] P.l).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo P.l₀_lt_l.ne ▸ right_mem_Icc.2 P.l₀_lt_l.le)
    have heql := tendsto_nhds_unique hlim1 hlim2
    exact heql.trans (beamDomainUR_secondDeriv_l P hξ)
  have hu4_fourth_ae : (wkp4FourthDeriv u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      fun x ↦ -(P.rho / (P.E * P.I)) * beamUndampedAccel P hξ x := by
    have hae1 : (wkp4FourthDeriv u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] m4_fun := by
      rw [hu4_fourth]
      have hc := (evalIG 1).coeFn_compLpL (μ := volume.restrict (Ioo 0 P.l)) (p := 2)
        (Wkp.iteratedGradient 1 m2)
      filter_upwards [hc, hm2_grad2, hm4_lp_ae] with x hxc hxg hxm
      rw [hxc, evalIG_one_apply, hxg, hxm]
    refine ae_restrict_Ioo_of_split P ?_ ?_
    · have hL4 := (hae1.filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl)))
      have haccL := beamUndampedAccel_ae_left P hξ
      have h3L : (W1p.gradient (wkp4ThirdDerivW1p uL) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
          m4_fun := by
        rw [hm4_eq]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        split_ifs with hxc
        · rfl
        · exact False.elim (hxc hx.2.le)
      have hE : P.E ≠ 0 := P.E_pos.ne'
      have hI : P.I ≠ 0 := P.I_pos.ne'
      have hrho : P.rho ≠ 0 := P.rho_pos.ne'
      filter_upwards [hL4, haccL, h3L] with x hxl hxa hx3
      rw [hxl, hxa, ← hx3, wkp4ThirdDerivW1p_gradient]
      change (wkp4FourthDeriv (beamDomainUL P hξ)) x = _
      field_simp [hE, hI, hrho]
    · have hR4 := (hae1.filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl)))
      have haccR := beamUndampedAccel_ae_right P hξ
      have h3R : (W1p.gradient (wkp4ThirdDerivW1p uR) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
          m4_fun := by
        rw [hm4_eq]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        split_ifs with hxc
        · exact False.elim ((not_le.mpr hx.1) hxc)
        · rfl
      have hE : P.E ≠ 0 := P.E_pos.ne'
      have hI : P.I ≠ 0 := P.I_pos.ne'
      have hrho : P.rho ≠ 0 := P.rho_pos.ne'
      filter_upwards [hR4, haccR, h3R] with x hxr hxa hx3
      rw [hxr, hxa, ← hx3, wkp4ThirdDerivW1p_gradient]
      change (wkp4FourthDeriv (beamDomainUR P hξ)) x = _
      field_simp [hE, hI, hrho]
  refine ⟨u4, ?_, ?_, hu4_sec0, hu4_secl, hu4_fourth_ae⟩
  · rw [hu4_val]
  · filter_upwards [wkp4SecondDerivW1p_value u4 ▸ hu4_sec_ae] with x hx
    exact hx

private lemma helmholtz_zero_of_zero_endpoints (μ : ℝ) (hμ : 0 < μ)
    (y : W1p volume (beamInterval 1) 2)
    (hy0 : W1p.intervalRepresentativeL zero_lt_one y ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0)
    (hy1 : W1p.intervalRepresentativeL zero_lt_one y ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0)
    (hy'' : HasWeakLineDerivOn volume (beamInterval 1) (W1p.gradient y : ℝ → ℝ)
      (fun x ↦ μ ^ 2 * W1p.value y x) 1) :
    y = 0 := by
  let g_lp := W1p.gradient y
  let w_lp : L2Interval 1 := μ ^ 2 • W1p.value y
  have hw_ae : (w_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ μ ^ 2 * W1p.value y x :=
    Lp.coeFn_smul (μ ^ 2) (W1p.value y)
  have hf_w1 : HasWeakFDerivOn volume (beamInterval 1) (g_lp : ℝ → ℝ)
      (fun x ↦ innerSL ℝ (w_lp x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := (hy''.congr_ae_deriv hw_ae.symm).smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine hsmul.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  let g_w1p : W1p volume (beamInterval 1) 2 := W1p.mk g_lp w_lp hf_w1
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one y g_w1p
  have hy_tr := W1p.intervalTraceL_apply zero_lt_one y
  have hibp0 : ∫ t in (0 : ℝ)..1,
      W1p.intervalRepresentativeL zero_lt_one y (projIcc 0 1 zero_le_one t) * w_lp t =
      -∫ t in (0 : ℝ)..1,
        g_lp t * W1p.intervalRepresentativeL zero_lt_one g_w1p (projIcc 0 1 zero_le_one t) := by
    rw [W1p.gradient_mk] at hibp
    rw [hy_tr, hy0, hy1] at hibp
    simpa [mul_zero, zero_mul, sub_zero] using hibp
  have hlhs : ∫ t in (0 : ℝ)..1,
      W1p.intervalRepresentativeL zero_lt_one y (projIcc 0 1 zero_le_one t) * w_lp t =
      ∫ t in (0 : ℝ)..1, μ ^ 2 * (W1p.value y t) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hrep := (ae_restrict_iff' measurableSet_Ioo).1
      (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one y)
    have hwae := (ae_restrict_iff' measurableSet_Ioo).1 hw_ae
    filter_upwards [hrep, hwae, volume.ae_ne 1] with t ht1 ht2 hne1 htI
    rw [uIoc_of_le zero_le_one] at htI
    have ht : t ∈ Ioo 0 1 := ⟨htI.1, lt_of_le_of_ne htI.2 hne1⟩
    rw [← ht1 ht, ht2 ht]
    ring
  have hrhs : ∫ t in (0 : ℝ)..1,
      g_lp t * W1p.intervalRepresentativeL zero_lt_one g_w1p (projIcc 0 1 zero_le_one t) =
      ∫ t in (0 : ℝ)..1, (g_lp t) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hrep := (ae_restrict_iff' measurableSet_Ioo).1
      (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one g_w1p)
    filter_upwards [hrep, volume.ae_ne 1] with t ht1 hne1 htI
    rw [uIoc_of_le zero_le_one] at htI
    have ht : t ∈ Ioo 0 1 := ⟨htI.1, lt_of_le_of_ne htI.2 hne1⟩
    have hval := ht1 ht
    rw [W1p.value_mk] at hval
    rw [← hval, sq]
  have hsum_int : ∫ t in (0 : ℝ)..1, ((g_lp t) ^ 2 + μ ^ 2 * (W1p.value y t) ^ 2) = 0 := by
    have hi1 : IntervalIntegrable (fun t ↦ (g_lp t) ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, IntegrableOn]
      exact (Lp.memLp g_lp).integrable_sq
    have hi2 : IntervalIntegrable (fun t ↦ μ ^ 2 * (W1p.value y t) ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, IntegrableOn]
      exact ((Lp.memLp (W1p.value y)).integrable_sq).const_mul (μ ^ 2)
    rw [intervalIntegral.integral_add hi1 hi2, ← hlhs, ← hrhs, hibp0]
    ring
  have hae0 : (fun t ↦ (g_lp t) ^ 2 + μ ^ 2 * (W1p.value y t) ^ 2) =ᵐ[
      volume.restrict (Ioc 0 1 ∪ Ioc 1 0)] 0 := by
    refine (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp hsum_int
    · exact Eventually.of_forall fun t ↦ add_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hi1 : Integrable (fun t ↦ (g_lp t) ^ 2) (volume.restrict (Ioo 0 1)) :=
        (Lp.memLp g_lp).integrable_sq
      have hi2 : Integrable (fun t ↦ μ ^ 2 * (W1p.value y t) ^ 2) (volume.restrict (Ioo 0 1)) :=
        ((Lp.memLp (W1p.value y)).integrable_sq).const_mul (μ ^ 2)
      exact hi1.add hi2
  have hy_val0 : W1p.value y = 0 := by
    apply Lp.ext
    change (W1p.value y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] (0 : L2Interval 1)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hae0' := (ae_restrict_iff' measurableSet_Ioc).1
      (hae0.filter_mono (ae_mono (Measure.restrict_mono subset_union_left le_rfl)))
    filter_upwards [hae0', (ae_restrict_iff' measurableSet_Ioo).1
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 1)))] with t ht h0 htI
    have hsum0 : (g_lp t) ^ 2 + μ ^ 2 * (W1p.value y t) ^ 2 = 0 := ht ⟨htI.1, htI.2.le⟩
    have hvsq : (W1p.value y t) ^ 2 = 0 :=
      (mul_eq_zero.mp (by nlinarith [sq_nonneg (g_lp t), sq_nonneg (W1p.value y t)])).resolve_left
        (pow_ne_zero 2 hμ.ne')
    have h0' : (0 : L2Interval 1) t = 0 := h0 htI
    exact (sq_eq_zero_iff.mp hvsq).trans h0'.symm
  exact W1p.ext_value (hy_val0.trans (by rw [← W1p.valueL_apply, map_zero]))

private lemma sinusoidal_mode_vanishes_of_irrational_node
    (u : BeamDeflection 1) (μ : ℝ) (hμ : 0 < μ)
    (u4 : Wkp volume (beamInterval 1) 2 4)
    (hu4_val : (Wkp.value 4 u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] Wkp.value 2 u.toWkp)
    (hu4_sec_ae : (wkp4SecondDerivLp u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ -(μ ^ 2 * Wkp.value 2 u.toWkp x))
    (hl₀ : u.evalAt zero_lt_one ⟨irrationalBeamShaker.l₀,
      irrationalBeamShaker.l₀_pos.le, irrationalBeamShaker.l₀_lt_l.le⟩ = 0) :
    u = 0 := by
  let F : ℝ → ℝ := fun x ↦ u.contRep zero_lt_one (projIcc 0 1 zero_le_one x)
  let G : ℝ → ℝ := fun x ↦ u.derivContRep zero_lt_one (projIcc 0 1 zero_le_one x)
  have hF_cont : Continuous F := (u.contRep zero_lt_one).continuous.comp continuous_projIcc
  have hG_cont : Continuous G := (u.derivContRep zero_lt_one).continuous.comp continuous_projIcc
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G x) x := by
    intro x hx
    have h1 := u.hasDerivAt_contRep zero_lt_one hx
    simpa only [F, G, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] using h1
  have hG_weak : HasWeakLineDerivOn volume (beamInterval 1) G (fun x ↦ -(μ ^ 2 * F x)) 1 := by
    have hrepF : (Wkp.value 2 u.toWkp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] F := by
      rw [← Wkp.value_lowerOrder_one]
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (Wkp.lowerOrder 1 u.toWkp)] with x hx
      simpa only [F, BeamDeflection.contRep_def] using hx
    have hgrad_G : (W1p.value (wkp4SecondDerivW1p u4) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ -(μ ^ 2 * F x) := by
      filter_upwards [hu4_sec_ae, hrepF] with x hx1 hx2
      rw [wkp4SecondDerivW1p_value, hx1, hx2]
    have hgrad_u1 : (W1p.gradient (Wkp.lowerOrder 1 u.toWkp) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 1)] G := by
      filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
        zero_lt_one u.toWkp] with x hx
      simpa only [G, BeamDeflection.derivContRep_def] using hx
    have hgrad_u4 : (Wkp.iteratedGradient 1 (wkp4Order2 0 1 u4) : ℝ → IteratedGradient ℝ 1) =
        Wkp.iteratedGradient 1 u.toWkp := by
      have hord : wkp4Order2 0 1 u4 = u.toWkp := by
        apply Wkp.ext 2
        rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
        exact Lp.ext hu4_val
      rw [hord]
    have hw_G : HasWeakLineDerivOn volume (beamInterval 1)
        (W1p.gradient (Wkp.lowerOrder 1 u.toWkp) : ℝ → ℝ)
        (fun x ↦ Wkp.iteratedGradient 1 (wkp4Order2 0 1 u4) x 1) 1 := by
      rw [hgrad_u4]
      exact Wkp.hasWeakLineDerivOn_gradient_lowerOrder u.toWkp
    have hsec_match : (fun x ↦ Wkp.iteratedGradient 1 (wkp4Order2 0 1 u4) x 1) =ᵐ[
        volume.restrict (Ioo 0 1)] fun x ↦ -(μ ^ 2 * F x) := by
      filter_upwards [wkp4SecondDerivLp_ae u4, wkp4SecondDerivW1p_value u4 ▸ hgrad_G] with x hx1 hx2
      rw [← hx1, hx2]
    exact (hw_G.congr_ae hgrad_u1).congr_ae_deriv hsec_match
  have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (-(μ ^ 2 * F x)) x := by
    intro x hx
    have hc : ContinuousOn (fun t ↦ -(μ ^ 2 * F t)) (Icc 0 1) :=
      (continuous_const.mul hF_cont).neg.continuousOn
    have hftc := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) ↦ hG_weak.integral_eq_sub
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hG_cont.continuousOn
      EventuallyEq.rfl (left_mem_Icc.2 zero_le_one) ht
    have h_eq : G =ᶠ[𝓝 x] fun t ↦ G 0 + ∫ s in (0 : ℝ)..t, -(μ ^ 2 * F s) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      linarith [hftc t ⟨ht.1.le, ht.2.le⟩]
    have hprim : HasDerivAt (fun t ↦ G 0 + ∫ s in (0 : ℝ)..t, -(μ ^ 2 * F s))
        (-(μ ^ 2 * F x)) x := by
      let rhs : ℝ → ℝ := fun t ↦ -(μ ^ 2 * F t)
      have hcont_rhs : Continuous rhs := (continuous_const.mul hF_cont).neg
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hcont_rhs.intervalIntegrable 0 x)
        (hcont_rhs.stronglyMeasurableAtFilter volume (𝓝 x))
        hcont_rhs.continuousAt
      simpa only [rhs] using hi.const_add (G 0)
    exact hprim.congr_of_eventuallyEq h_eq
  let A_wr : ℝ → ℝ := fun x ↦ G x * Real.cos (μ * x) + μ * F x * Real.sin (μ * x)
  let B_wr : ℝ → ℝ := fun x ↦ G x * Real.sin (μ * x) - μ * F x * Real.cos (μ * x)
  have hA_cont : Continuous A_wr :=
    (hG_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      ((continuous_const.mul hF_cont).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hB_cont : Continuous B_wr :=
    (hG_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
      ((continuous_const.mul hF_cont).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hA_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A_wr 0 x := by
    intro x hx
    have h1 := ((hG_deriv x hx).mul ((Real.hasDerivAt_cos (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ))).add
      ((((hF_deriv x hx).const_mul μ).mul ((Real.hasDerivAt_sin (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ))))
    refine h1.congr_deriv ?_
    simp only [Function.comp_def, mul_one]
    ring
  have hB_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt B_wr 0 x := by
    intro x hx
    have h1 := ((hG_deriv x hx).mul ((Real.hasDerivAt_sin (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ))).sub
      ((((hF_deriv x hx).const_mul μ).mul ((Real.hasDerivAt_cos (μ * x)).comp x
        ((hasDerivAt_id x).const_mul μ))))
    refine h1.congr_deriv ?_
    simp only [Function.comp_def, mul_one]
    ring
  have hA_const : ∀ x ∈ Icc (0 : ℝ) 1, A_wr x = A_wr 0 := by
    have hdiff : DifferentiableOn ℝ A_wr (Ioo 0 1) :=
      fun x hx ↦ (hA_deriv x hx).differentiableAt.differentiableWithinAt
    have hd0 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv A_wr x = 0 :=
      fun x hx ↦ (hA_deriv x hx).deriv
    intro x hx
    have hx_cl : x ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    have h0_cl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one
    have h_eq : ∀ y ∈ Ioo (0 : ℝ) 1, A_wr y = A_wr (1 / 2) := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hd0 hy
        ⟨by norm_num, by norm_num⟩
    have ht_x : Tendsto A_wr (𝓝[Ioo 0 1] x) (𝓝 (A_wr x)) :=
      hA_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_0 : Tendsto A_wr (𝓝[Ioo 0 1] 0) (𝓝 (A_wr 0)) :=
      hA_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnx : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hn0 : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
    have hx_val : A_wr x = A_wr (1 / 2) :=
      tendsto_nhds_unique ht_x (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
        fun y hy ↦ (h_eq y hy).symm))
    have h0_val : A_wr 0 = A_wr (1 / 2) :=
      tendsto_nhds_unique ht_0 (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
        fun y hy ↦ (h_eq y hy).symm))
    exact hx_val.trans h0_val.symm
  have hB_const : ∀ x ∈ Icc (0 : ℝ) 1, B_wr x = B_wr 0 := by
    have hdiff : DifferentiableOn ℝ B_wr (Ioo 0 1) :=
      fun x hx ↦ (hB_deriv x hx).differentiableAt.differentiableWithinAt
    have hd0 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv B_wr x = 0 :=
      fun x hx ↦ (hB_deriv x hx).deriv
    intro x hx
    have hx_cl : x ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    have h0_cl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one
    have h_eq : ∀ y ∈ Ioo (0 : ℝ) 1, B_wr y = B_wr (1 / 2) := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hd0 hy
        ⟨by norm_num, by norm_num⟩
    have ht_x : Tendsto B_wr (𝓝[Ioo 0 1] x) (𝓝 (B_wr x)) :=
      hB_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_0 : Tendsto B_wr (𝓝[Ioo 0 1] 0) (𝓝 (B_wr 0)) :=
      hB_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnx : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hn0 : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
    have hx_val : B_wr x = B_wr (1 / 2) :=
      tendsto_nhds_unique ht_x (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
        fun y hy ↦ (h_eq y hy).symm))
    have h0_val : B_wr 0 = B_wr (1 / 2) :=
      tendsto_nhds_unique ht_0 (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
        fun y hy ↦ (h_eq y hy).symm))
    exact hx_val.trans h0_val.symm
  have hF0 : F 0 = 0 := by
    dsimp only [F]; rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    exact u.contRep_zero zero_lt_one
  have hF1 : F 1 = 0 := by
    dsimp only [F]; rw [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
    exact u.contRep_l zero_lt_one
  have hFl0 : F irrationalBeamShaker.l₀ = 0 := by
    dsimp only [F]
    rw [projIcc_of_mem zero_le_one ⟨irrationalBeamShaker.l₀_pos.le,
      irrationalBeamShaker.l₀_lt_l.le⟩]
    simpa [BeamDeflection.evalAt_apply] using hl₀
  have hA0 : A_wr 0 = G 0 := by simp [A_wr]
  have hB0 : B_wr 0 = 0 := by simp [B_wr, hF0]
  have hF_formula : ∀ x ∈ Icc (0 : ℝ) 1, μ * F x = G 0 * Real.sin (μ * x) := by
    intro x hx
    have hAx := (hA_const x hx).trans hA0
    have hBx := (hB_const x hx).trans hB0
    have hsc := Real.sin_sq_add_cos_sq (μ * x)
    have h1 : Real.sin (μ * x) * A_wr x - Real.cos (μ * x) * B_wr x =
        μ * F x * (Real.sin (μ * x) ^ 2 + Real.cos (μ * x) ^ 2) := by
      dsimp only [A_wr, B_wr]; ring
    rw [hsc, mul_one, hAx, hBx, mul_zero, sub_zero] at h1
    linarith
  have hG0 : G 0 = 0 := by
    by_contra hG_ne
    have h1 := hF_formula 1 (right_mem_Icc.2 zero_le_one)
    rw [hF1, mul_zero, mul_one] at h1
    have hsin1 : Real.sin μ = 0 := (mul_eq_zero.mp h1.symm).resolve_left hG_ne
    have hl₀_formula := hF_formula irrationalBeamShaker.l₀
      ⟨irrationalBeamShaker.l₀_pos.le, irrationalBeamShaker.l₀_lt_l.le⟩
    rw [hFl0, mul_zero] at hl₀_formula
    have hsinl0 : Real.sin (μ * irrationalBeamShaker.l₀) = 0 :=
      (mul_eq_zero.mp hl₀_formula.symm).resolve_left hG_ne
    obtain ⟨n₁, hn₁⟩ := Real.sin_eq_zero_iff.mp hsin1
    obtain ⟨n₂, hn₂⟩ := Real.sin_eq_zero_iff.mp hsinl0
    have hn₁_ne : n₁ ≠ 0 := by
      intro h0
      subst h0
      simp only [Int.cast_zero, zero_mul] at hn₁
      linarith [hμ, hn₁]
    have hrat : irrationalBeamShaker.l₀ * (n₁ : ℝ) = (n₂ : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq2 : (irrationalBeamShaker.l₀ * (n₁ : ℝ)) * Real.pi = (n₂ : ℝ) * Real.pi := by
        calc (irrationalBeamShaker.l₀ * (n₁ : ℝ)) * Real.pi
            = ((n₁ : ℝ) * Real.pi) * irrationalBeamShaker.l₀ := by ring
          _ = μ * irrationalBeamShaker.l₀ := by rw [hn₁]
          _ = (n₂ : ℝ) * Real.pi := hn₂.symm
      exact mul_right_cancel₀ hpi heq2
    exact (irrationalBeamShaker_l0_irrational.mul_intCast hn₁_ne).ne_int n₂ hrat
  have hF0_all : ∀ x ∈ Icc (0 : ℝ) 1, F x = 0 := by
    intro x hx
    have h1 := hF_formula x hx
    rw [hG0, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hμ.ne'
  apply BeamDeflection.ext
  apply Wkp.ext 2
  have h0v : Wkp.value 2 (0 : Wkp volume (beamInterval 1) 2 2) = 0 := by
    rw [← Wkp.valueL_apply, map_zero]
  rw [BeamDeflection.toWkp_zero, h0v]
  apply Lp.ext
  have hrep : (Wkp.value 2 u.toWkp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] F := by
    rw [← Wkp.value_lowerOrder_one]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (Wkp.lowerOrder 1 u.toWkp)] with x hx
    simpa only [F, BeamDeflection.contRep_def] using hx
  filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 1))] with x hx hxI h0
  have h0' : (0 : L2Interval 1) x = 0 := h0
  rw [hx, hF0_all x (Ioo_subset_Icc_self hxI), ← h0']

private lemma irrational_eigenvector_component_eq_zero
    (u : BeamDeflection 1) (freq : ℝ) (hfreq : freq ≠ 0)
    (u4 : Wkp volume (beamInterval 1) 2 4)
    (hu4_val : (Wkp.value 4 u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] Wkp.value 2 u.toWkp)
    (hu4_sec0 : W1p.intervalRepresentativeL zero_lt_one (wkp4SecondDerivW1p u4)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0)
    (hu4_secl : W1p.intervalRepresentativeL zero_lt_one (wkp4SecondDerivW1p u4)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0)
    (hu4_eq : (wkp4FourthDeriv u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ freq ^ 2 * Wkp.value 2 u.toWkp x)
    (hl₀ : u.evalAt zero_lt_one ⟨irrationalBeamShaker.l₀,
      irrationalBeamShaker.l₀_pos.le, irrationalBeamShaker.l₀_lt_l.le⟩ = 0) :
    u = 0 := by
  let a : ℝ := |freq|
  have ha_pos : 0 < a := abs_pos.mpr hfreq
  let μ : ℝ := Real.sqrt a
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr ha_pos
  have hμ_sq : μ ^ 2 = a := Real.sq_sqrt ha_pos.le
  have ha_sq : a ^ 2 = freq ^ 2 := sq_abs freq
  let u2_lp : W1p volume (beamInterval 1) 2 := wkp4SecondDerivW1p u4
  let u0_lp : W1p volume (beamInterval 1) 2 := Wkp.lowerOrder 1 (wkp4Order2 0 1 u4)
  have hu0_val : W1p.value u0_lp = Wkp.value 2 u.toWkp := by
    dsimp only [u0_lp]
    rw [Wkp.value_lowerOrder_one, wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
    exact Lp.ext hu4_val
  let y : W1p volume (beamInterval 1) 2 := u2_lp + a • u0_lp
  have hy_val : W1p.value y = W1p.value u2_lp + a • W1p.value u0_lp := by
    rw [← W1p.valueL_apply, map_add, map_smul, W1p.valueL_apply, W1p.valueL_apply]
  have hy_grad : W1p.gradient y = W1p.gradient u2_lp + a • W1p.gradient u0_lp := by
    rw [← W1p.gradientL_apply, map_add, map_smul, W1p.gradientL_apply, W1p.gradientL_apply]
  have hu0_zero : W1p.intervalRepresentativeL zero_lt_one u0_lp
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
    have hrep : W1p.intervalRepresentativeL zero_lt_one u0_lp = u.contRep zero_lt_one := by
      rw [BeamDeflection.contRep_def]
      apply (W1p.intervalRepresentativeL_eq_iff zero_lt_one _ _).2
      rw [hu0_val, ← Wkp.value_lowerOrder_one]
      exact W1p.value_ae_eq_intervalRepresentativeL zero_lt_one _
    rw [hrep]
    exact u.contRep_zero zero_lt_one
  have hu0_one : W1p.intervalRepresentativeL zero_lt_one u0_lp
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
    have hrep : W1p.intervalRepresentativeL zero_lt_one u0_lp = u.contRep zero_lt_one := by
      rw [BeamDeflection.contRep_def]
      apply (W1p.intervalRepresentativeL_eq_iff zero_lt_one _ _).2
      rw [hu0_val, ← Wkp.value_lowerOrder_one]
      exact W1p.value_ae_eq_intervalRepresentativeL zero_lt_one _
    rw [hrep]
    exact u.contRep_l zero_lt_one
  have hy0 : W1p.intervalRepresentativeL zero_lt_one y ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
    dsimp only [y]
    rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      hu4_sec0, hu0_zero, mul_zero, add_zero]
  have hy1 : W1p.intervalRepresentativeL zero_lt_one y ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
    dsimp only [y]
    rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      hu4_secl, hu0_one, mul_zero, add_zero]
  have hu3_grad : HasWeakLineDerivOn volume (beamInterval 1) (W1p.gradient u2_lp : ℝ → ℝ)
      (wkp4FourthDeriv u4 : ℝ → ℝ) 1 := by
    have h1 := (W1p.hasWeakFDerivOn (wkp4ThirdDerivW1p u4)).hasWeakLineDerivOn 1
    rw [wkp4ThirdDerivW1p_value, wkp4ThirdDerivW1p_gradient, ← wkp4SecondDerivW1p_gradient] at h1
    refine h1.congr_ae_deriv ?_
    filter_upwards with x
    simp [innerSL_apply_apply]
  have hu0_grad2 : HasWeakLineDerivOn volume (beamInterval 1) (W1p.gradient u0_lp : ℝ → ℝ)
      (W1p.value u2_lp : ℝ → ℝ) 1 := by
    have h1 := Wkp.hasWeakLineDerivOn_gradient_lowerOrder (wkp4Order2 0 1 u4)
    refine h1.congr_ae_deriv ?_
    filter_upwards [wkp4SecondDerivLp_ae u4] with x hx
    rw [wkp4SecondDerivW1p_value, hx]
  have hy'' : HasWeakLineDerivOn volume (beamInterval 1) (W1p.gradient y : ℝ → ℝ)
      (fun x ↦ μ ^ 2 * W1p.value y x) 1 := by
    have hlin := hu3_grad.add (hu0_grad2.const_smul a)
    have hgrd : (fun x ↦ (W1p.gradient u2_lp : ℝ → ℝ) x + a • (W1p.gradient u0_lp : ℝ → ℝ) x) =ᵐ[
        volume.restrict (Ioo 0 1)] (W1p.gradient y : ℝ → ℝ) := by
      have h1 := Lp.coeFn_add (W1p.gradient u2_lp) (a • W1p.gradient u0_lp)
      have h2 := Lp.coeFn_smul a (W1p.gradient u0_lp)
      rw [← hy_grad] at h1
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]
      rfl
    have hval_eq : (fun x ↦ wkp4FourthDeriv u4 x + a • W1p.value u2_lp x) =ᵐ[
        volume.restrict (Ioo 0 1)] fun x ↦ μ ^ 2 * W1p.value y x := by
      have h1 := Lp.coeFn_add (W1p.value u2_lp) (a • W1p.value u0_lp)
      have h2 := Lp.coeFn_smul a (W1p.value u0_lp)
      rw [← hy_val] at h1
      filter_upwards [hu4_eq, h1, h2] with x hx4 hx1 hx2
      have h0 : W1p.value u0_lp x = Wkp.value 2 u.toWkp x := by rw [hu0_val]
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx4, smul_eq_mul, hμ_sq, h0]
      linear_combination -Wkp.value 2 u.toWkp x * ha_sq
    exact (hlin.congr_ae hgrd).congr_ae_deriv hval_eq
  have hy_zero : y = 0 := helmholtz_zero_of_zero_endpoints μ hμ_pos y hy0 hy1 hy''
  have hu2_neg : (wkp4SecondDerivLp u4 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ -(μ ^ 2 * Wkp.value 2 u.toWkp x) := by
    have hy0_val : W1p.value y = 0 := by rw [hy_zero, ← W1p.valueL_apply, map_zero]
    rw [hy_val] at hy0_val
    have hsum := Lp.coeFn_add (W1p.value u2_lp) (a • W1p.value u0_lp)
    have hsmul := Lp.coeFn_smul a (W1p.value u0_lp)
    rw [hy0_val] at hsum
    filter_upwards [hsum, hsmul, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 1))] with x hx1 hx2 hx0
    have hu0x : W1p.value u0_lp x = Wkp.value 2 u.toWkp x := by rw [hu0_val]
    have hadd0 : W1p.value u2_lp x + a * Wkp.value 2 u.toWkp x = 0 := by
      have hx0' : (0 : L2Interval 1) x = 0 := hx0
      rw [← hx0', hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hu0x]
    rw [← wkp4SecondDerivW1p_value u4]
    change W1p.value u2_lp x = -(μ ^ 2 * Wkp.value 2 u.toWkp x)
    rw [hμ_sq]
    linarith
  exact sinusoidal_mode_vanishes_of_irrational_node u μ hμ_pos u4 hu4_val hu2_neg hl₀

/-- Every nonzero eigenvector `z` of the complexified open-loop operator `A_ℂ` for
`irrationalBeamShaker` satisfies the modal observability condition `IsObservableBeamState`
(`q_re ≠ 0` or `q_im ≠ 0`, and in particular `z(l₀) ≠ 0`). -/
theorem irrationalBeamShaker_eigenvector_observable :
    ∀ z : BeamStateComplex irrationalBeamShaker,
      IsComplexBeamEigenvector irrationalBeamShaker z →
        IsObservableBeamState irrationalBeamShaker z := by
  let P := irrationalBeamShaker
  intro z hz
  rw [isComplexBeamEigenvector_iff] at hz
  rcases hz with ⟨hz_ne, hz_dom, freq, hz_eig⟩
  by_contra hnot
  have hno_obs := hnot
  rw [isObservableBeamState_iff] at hno_obs
  push Not at hno_obs
  rcases hno_obs with ⟨hq_re, hq_im, -, -⟩
  have hre_dom : z.ofLp.re ∈ (undampedBeamOp P).domain := by
    rw [undampedBeamOp_domain]
    exact ((mem_beamComplexDomain_iff P z).mp hz_dom).1
  have him_dom : z.ofLp.im ∈ (undampedBeamOp P).domain := by
    rw [undampedBeamOp_domain]
    exact ((mem_beamComplexDomain_iff P z).mp hz_dom).2
  have hre_eq : undampedBeamOp P ⟨z.ofLp.re, hre_dom⟩ = -(freq • z.ofLp.im) := by
    have h1 := congrArg (fun w : BeamStateComplex P ↦ w.ofLp.re) hz_eig
    rw [undampedBeamComplexOp_apply_re, WithLp.ofLp_smul, TauCeti.Complexification.smul_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h1
    dsimp only at h1
    simpa [neg_smul] using h1
  have him_eq : undampedBeamOp P ⟨z.ofLp.im, him_dom⟩ = freq • z.ofLp.re := by
    have h1 := congrArg (fun w : BeamStateComplex P ↦ w.ofLp.im) hz_eig
    rw [undampedBeamComplexOp_apply_im, WithLp.ofLp_smul, TauCeti.Complexification.smul_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h1
    dsimp only at h1
    simpa using h1
  have hfreq_ne : freq ≠ 0 := by
    intro h0
    subst h0
    simp only [zero_smul, neg_zero] at hre_eq him_eq
    have hre0 : (⟨z.ofLp.re, hre_dom⟩ : (undampedBeamOp P).domain) = 0 :=
      undampedBeamOp_injective P (hre_eq.trans (undampedBeamOp P).map_zero.symm)
    have him0 : (⟨z.ofLp.im, him_dom⟩ : (undampedBeamOp P).domain) = 0 :=
      undampedBeamOp_injective P (him_eq.trans (undampedBeamOp P).map_zero.symm)
    exact hz_ne (WithLp.ofLp_injective 2 (TauCeti.Complexification.ext
      (congrArg Subtype.val hre0) (congrArg Subtype.val him0)))
  have hp_re : z.ofLp.re.1.p = 0 := by
    have h1 := congrArg (fun x : BeamStateSpace P ↦ x.1.p) him_eq
    have hA1 : ((undampedBeamOp P ⟨z.ofLp.im, him_dom⟩ : BeamStateSpace P) :
        BeamAmbientSpace P).p = z.ofLp.im.1.q := by
      rw [undampedBeamOp_apply]
    rw [hA1, hq_im] at h1
    change (0 : ℝ) = freq * z.ofLp.re.1.p at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hfreq_ne
  have hp_im : z.ofLp.im.1.p = 0 := by
    have h1 := congrArg (fun x : BeamStateSpace P ↦ x.1.p) hre_eq
    have hA1 : ((undampedBeamOp P ⟨z.ofLp.re, hre_dom⟩ : BeamStateSpace P) :
        BeamAmbientSpace P).p = z.ofLp.re.1.q := by
      rw [undampedBeamOp_apply]
    rw [hA1, hq_re] at h1
    change (0 : ℝ) = -(freq * z.ofLp.im.1.p) at h1
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1.symm)).resolve_left hfreq_ne
  have hjump_re : beamJump P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) = 0 := by
    have h1 := congrArg (fun x : BeamStateSpace P ↦ x.1.q) hre_eq
    have hA1 : ((undampedBeamOp P ⟨z.ofLp.re, hre_dom⟩ : BeamStateSpace P) :
        BeamAmbientSpace P).q =
        (1 / P.m) * (beamJump P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) -
          P.kappa * z.ofLp.re.1.p) := by
      rw [undampedBeamOp_apply]
    rw [hA1, hp_re, irrationalBeamShaker_m, irrationalBeamShaker_kappa] at h1
    change (1 / 1 : ℝ) * (beamJump P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) -
      1 * 0) = -(freq * z.ofLp.im.1.q) at h1
    rw [hq_im] at h1
    linarith
  have hjump_im : beamJump P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) = 0 := by
    have h1 := congrArg (fun x : BeamStateSpace P ↦ x.1.q) him_eq
    have hA1 : ((undampedBeamOp P ⟨z.ofLp.im, him_dom⟩ : BeamStateSpace P) :
        BeamAmbientSpace P).q =
        (1 / P.m) * (beamJump P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) -
          P.kappa * z.ofLp.im.1.p) := by
      rw [undampedBeamOp_apply]
    rw [hA1, hp_im, irrationalBeamShaker_m, irrationalBeamShaker_kappa] at h1
    change (1 / 1 : ℝ) * (beamJump P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) -
      1 * 0) = freq * z.ofLp.re.1.q at h1
    rw [hq_re] at h1
    linarith
  have hv_re : z.ofLp.re.1.v = -(freq • Wkp.value 2 z.ofLp.im.1.u.toWkp) := by
    have h2 := congrArg (fun x : BeamStateSpace P ↦ x.1.u) hre_eq
    have hvh : Wkp.value 2 (beamDomainVH P (mem_beamDomain_of_undamped P
        ⟨z.ofLp.re, hre_dom⟩)).toWkp = z.ofLp.re.1.v :=
      beamDomainVH_value P _
    have hu_eq : beamDomainVH P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) =
        -(freq • z.ofLp.im.1.u) := by
      have hA1 : ((undampedBeamOp P ⟨z.ofLp.re, hre_dom⟩ : BeamStateSpace P) :
          BeamAmbientSpace P).u =
          beamDomainVH P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) := by
        rw [undampedBeamOp_apply]
      rw [← hA1]
      exact h2
    rw [hu_eq, BeamDeflection.toWkp_neg, BeamDeflection.toWkp_smul, ← Wkp.valueL_apply, map_neg,
      map_smul, Wkp.valueL_apply] at hvh
    exact hvh.symm
  have hv_im : z.ofLp.im.1.v = freq • Wkp.value 2 z.ofLp.re.1.u.toWkp := by
    have h2 := congrArg (fun x : BeamStateSpace P ↦ x.1.u) him_eq
    have hvh : Wkp.value 2 (beamDomainVH P (mem_beamDomain_of_undamped P
        ⟨z.ofLp.im, him_dom⟩)).toWkp = z.ofLp.im.1.v :=
      beamDomainVH_value P _
    have hu_eq : beamDomainVH P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) =
        freq • z.ofLp.re.1.u := by
      have hA1 : ((undampedBeamOp P ⟨z.ofLp.im, him_dom⟩ : BeamStateSpace P) :
          BeamAmbientSpace P).u =
          beamDomainVH P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) := by
        rw [undampedBeamOp_apply]
      rw [← hA1]
      exact h2
    rw [hu_eq, BeamDeflection.toWkp_smul, Wkp.value_smul] at hvh
    exact hvh.symm
  obtain ⟨u4_re, hu4_re_val, -, hu4_re_sec0, hu4_re_secl, hu4_re_fourth⟩ :=
    beamDomain_glue_u_wkp4 P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) hjump_re
  obtain ⟨u4_im, hu4_im_val, -, hu4_im_sec0, hu4_im_secl, hu4_im_fourth⟩ :=
    beamDomain_glue_u_wkp4 P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) hjump_im
  have ha_re : (beamUndampedAccel P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      fun x ↦ -(freq ^ 2 * Wkp.value 2 z.ofLp.re.1.u.toWkp x) := by
    have h1 := congrArg (fun x : BeamStateSpace P ↦ x.1.v) hre_eq
    have hA1 : ((undampedBeamOp P ⟨z.ofLp.re, hre_dom⟩ : BeamStateSpace P) :
        BeamAmbientSpace P).v =
        beamUndampedAccel P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) := by
      rw [undampedBeamOp_apply]
    have h1' : beamUndampedAccel P (mem_beamDomain_of_undamped P ⟨z.ofLp.re, hre_dom⟩) =
        -(freq • z.ofLp.im.1.v) := hA1.symm.trans h1
    rw [hv_im] at h1'
    rw [h1']
    filter_upwards [Lp.coeFn_neg (freq • (freq • Wkp.value 2 z.ofLp.re.1.u.toWkp)),
      Lp.coeFn_smul freq (freq • Wkp.value 2 z.ofLp.re.1.u.toWkp),
      Lp.coeFn_smul freq (Wkp.value 2 z.ofLp.re.1.u.toWkp)] with x hn hs1 hs2
    rw [hn, Pi.neg_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul]
    ring
  have ha_im : (beamUndampedAccel P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      fun x ↦ -(freq ^ 2 * Wkp.value 2 z.ofLp.im.1.u.toWkp x) := by
    have h1 := congrArg (fun x : BeamStateSpace P ↦ x.1.v) him_eq
    have hA1 : ((undampedBeamOp P ⟨z.ofLp.im, him_dom⟩ : BeamStateSpace P) :
        BeamAmbientSpace P).v =
        beamUndampedAccel P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) := by
      rw [undampedBeamOp_apply]
    have h1' : beamUndampedAccel P (mem_beamDomain_of_undamped P ⟨z.ofLp.im, him_dom⟩) =
        freq • z.ofLp.re.1.v := hA1.symm.trans h1
    rw [hv_re] at h1'
    rw [h1']
    filter_upwards [Lp.coeFn_smul freq (-(freq • Wkp.value 2 z.ofLp.im.1.u.toWkp)),
      Lp.coeFn_neg (freq • Wkp.value 2 z.ofLp.im.1.u.toWkp),
      Lp.coeFn_smul freq (Wkp.value 2 z.ofLp.im.1.u.toWkp)] with x hs1 hn hs2
    rw [hs1, Pi.smul_apply, smul_eq_mul, hn, Pi.neg_apply, hs2, Pi.smul_apply, smul_eq_mul]
    ring
  have hu4_re_pde : (wkp4FourthDeriv u4_re : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ freq ^ 2 * Wkp.value 2 z.ofLp.re.1.u.toWkp x := by
    filter_upwards [hu4_re_fourth, ha_re] with x h1 h2
    rw [h1, h2, irrationalBeamShaker_rho, irrationalBeamShaker_E, irrationalBeamShaker_I]
    ring
  have hu4_im_pde : (wkp4FourthDeriv u4_im : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ freq ^ 2 * Wkp.value 2 z.ofLp.im.1.u.toWkp x := by
    filter_upwards [hu4_im_fourth, ha_im] with x h1 h2
    rw [h1, h2, irrationalBeamShaker_rho, irrationalBeamShaker_E, irrationalBeamShaker_I]
    ring
  have hl0_re : z.ofLp.re.1.u.evalAt zero_lt_one ⟨irrationalBeamShaker.l₀,
      irrationalBeamShaker.l₀_pos.le, irrationalBeamShaker.l₀_lt_l.le⟩ = 0 := by
    have hc : z.ofLp.re.1.p = z.ofLp.re.1.u.evalAt zero_lt_one ⟨irrationalBeamShaker.l₀,
        irrationalBeamShaker.l₀_pos.le, irrationalBeamShaker.l₀_lt_l.le⟩ :=
      (mem_compatibilitySubmodule_iff P z.ofLp.re.1).mp z.ofLp.re.2
    rw [← hc, hp_re]
  have hl0_im : z.ofLp.im.1.u.evalAt zero_lt_one ⟨irrationalBeamShaker.l₀,
      irrationalBeamShaker.l₀_pos.le, irrationalBeamShaker.l₀_lt_l.le⟩ = 0 := by
    have hc : z.ofLp.im.1.p = z.ofLp.im.1.u.evalAt zero_lt_one ⟨irrationalBeamShaker.l₀,
        irrationalBeamShaker.l₀_pos.le, irrationalBeamShaker.l₀_lt_l.le⟩ :=
      (mem_compatibilitySubmodule_iff P z.ofLp.im.1).mp z.ofLp.im.2
    rw [← hc, hp_im]
  have hu_re0 : z.ofLp.re.1.u = 0 :=
    irrational_eigenvector_component_eq_zero z.ofLp.re.1.u freq hfreq_ne
      u4_re hu4_re_val hu4_re_sec0 hu4_re_secl hu4_re_pde hl0_re
  have hu_im0 : z.ofLp.im.1.u = 0 :=
    irrational_eigenvector_component_eq_zero z.ofLp.im.1.u freq hfreq_ne
      u4_im hu4_im_val hu4_im_sec0 hu4_im_secl hu4_im_pde hl0_im
  have hv_re0 : z.ofLp.re.1.v = 0 := by
    rw [hv_re, hu_im0, BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero, smul_zero, neg_zero]
  have hv_im0 : z.ofLp.im.1.v = 0 := by
    rw [hv_im, hu_re0, BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero, smul_zero]
  have hz_re0 : z.ofLp.re = 0 := Subtype.ext (BeamAmbientSpace.ext hu_re0 hv_re0 hp_re hq_re)
  have hz_im0 : z.ofLp.im = 0 := Subtype.ext (BeamAmbientSpace.ext hu_im0 hv_im0 hp_im hq_im)
  exact hz_ne (WithLp.ofLp_injective 2 (TauCeti.Complexification.ext hz_re0 hz_im0))

/-- Unconditional non-degenerate stabilizing witness (`arXiv:2105.08439`, Section 5,
Theorem 2 ``): for `P = irrationalBeamShaker` (`l = 1`, `l₀ = (√2)⁻¹`), the
closed-loop `C₀`-contraction semigroup `{\tilde{S}(t)}_{t ≥ 0}` is strongly asymptotically
stable on `BeamStateSpace P`. -/
theorem isStronglyStable_dampedBeamSemigroup_irrational :
    (dampedBeamSemigroup irrationalBeamShaker).toStronglyContinuousSemigroup.IsStronglyStable :=
  isStronglyStable_dampedBeamSemigroup_of_eigenvector_observable irrationalBeamShaker
    irrationalBeamShaker_eigenvector_observable

end StabilizingWitness

end

end Papers.arxiv_2105_08439

end
