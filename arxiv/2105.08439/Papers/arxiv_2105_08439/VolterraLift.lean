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
public import Papers.arxiv_2105_08439.IteratedPrimitives
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.Poincare
public import Papers.arxiv_2105_08439.Sobolev4

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Polynomial `W^{4,2}` Elements and Interface Gluing across `l₀`

This module lifts smooth `C⁴` functions (such as cubic Hermite polynomials) into `W^{4,2}(a, b)`
and glues compatible left and right `W^{4,2}` solutions across `l₀` into `BeamDeflection P.l`
(`arXiv:2105.08439`, Section 3).

## Main declarations

* `Papers.arxiv_2105_08439.polyWkp4`: smooth `C⁴` functions lifted into `W^{4,2}(a, b)`.
* `Papers.arxiv_2105_08439.glueBeamDeflection`: piecewise `W^{4,2}` gluing across `l₀` into
  `BeamDeflection P.l`.

## Source correspondence

* `Asymptotic.tex`:
  * Lemma 1 (``, `lines 253–288`): `polyWkp4`, `glueBeamDeflection`.

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 1: Smooth `C⁴` polynomial elements in `W^{4,2}(a, b)` -/

section SmoothWkp4

private lemma iteratedDeriv_comp_add :
    ∀ (m n : ℕ) (f : ℝ → ℝ), iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f
  | 0, n, f => by simp [iteratedDeriv_zero]
  | m + 1, n, f => by
    rw [iteratedDeriv_succ, iteratedDeriv_comp_add m n f, ← iteratedDeriv_succ,
      Nat.add_right_comm]

private lemma contDiff_two_iteratedDeriv_two {q : ℝ → ℝ} (hq : ContDiff ℝ 4 q) :
    ContDiff ℝ (2 : ℕ) (iteratedDeriv 2 q) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [iteratedDeriv_comp_add]
    exact hq.continuous_iteratedDeriv (m + 2) (by norm_cast; omega)
  · rw [iteratedDeriv_comp_add]
    exact hq.differentiable_iteratedDeriv (m + 2) (by norm_cast; omega)

private def polyWkp4_u2 (a b : ℝ) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    Wkp volume (subInterval a b) 2 2 :=
  (Wkp.exists_two_of_contDiffOn (a := a) (b := b) (p := 2)
    ((hq.of_le (by norm_num)).contDiffOn)
    (memLp_of_continuousOn_Icc a b hq.continuous.continuousOn)
    (memLp_of_continuousOn_Icc a b (hq.continuous_deriv (by norm_num)).continuousOn)
    (memLp_of_continuousOn_Icc a b
      (hq.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)).choose

private lemma polyWkp4_u2_spec (a b : ℝ) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    (Wkp.value 2 (polyWkp4_u2 a b q hq) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] q ∧
      (W1p.gradient (Wkp.lowerOrder 1 (polyWkp4_u2 a b q hq)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] deriv q ∧
      (fun x ↦ Wkp.iteratedGradient 1 (polyWkp4_u2 a b q hq) x 1) =ᵐ[
          volume.restrict (Ioo a b)] iteratedDeriv 2 q :=
  (Wkp.exists_two_of_contDiffOn (a := a) (b := b) (p := 2)
    ((hq.of_le (by norm_num)).contDiffOn)
    (memLp_of_continuousOn_Icc a b hq.continuous.continuousOn)
    (memLp_of_continuousOn_Icc a b (hq.continuous_deriv (by norm_num)).continuousOn)
    (memLp_of_continuousOn_Icc a b
      (hq.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)).choose_spec

private def polyWkp4_m2 (a b : ℝ) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    Wkp volume (subInterval a b) 2 2 :=
  (Wkp.exists_two_of_contDiffOn (a := a) (b := b) (p := 2)
    ((contDiff_two_iteratedDeriv_two hq).contDiffOn)
    (memLp_of_continuousOn_Icc a b (hq.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)
    (memLp_of_continuousOn_Icc a b
      ((contDiff_two_iteratedDeriv_two hq).continuous_deriv (by norm_num)).continuousOn)
    (memLp_of_continuousOn_Icc a b
      ((contDiff_two_iteratedDeriv_two hq).continuous_iteratedDeriv 2
        (by norm_num)).continuousOn)).choose

private lemma polyWkp4_m2_spec (a b : ℝ) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    (Wkp.value 2 (polyWkp4_m2 a b q hq) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDeriv 2 q ∧
      (W1p.gradient (Wkp.lowerOrder 1 (polyWkp4_m2 a b q hq)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] deriv (iteratedDeriv 2 q) ∧
      (fun x ↦ Wkp.iteratedGradient 1 (polyWkp4_m2 a b q hq) x 1) =ᵐ[
          volume.restrict (Ioo a b)] iteratedDeriv 2 (iteratedDeriv 2 q) :=
  (Wkp.exists_two_of_contDiffOn (a := a) (b := b) (p := 2)
    ((contDiff_two_iteratedDeriv_two hq).contDiffOn)
    (memLp_of_continuousOn_Icc a b (hq.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)
    (memLp_of_continuousOn_Icc a b
      ((contDiff_two_iteratedDeriv_two hq).continuous_deriv (by norm_num)).continuousOn)
    (memLp_of_continuousOn_Icc a b
      ((contDiff_two_iteratedDeriv_two hq).continuous_iteratedDeriv 2
        (by norm_num)).continuousOn)).choose_spec

/-- Lift a `C⁴` function `q : ℝ → ℝ` into `W^{4,2}(a, b)` on a bounded interval `a < b`. -/
def polyWkp4 (a b : ℝ) (_hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    Wkp volume (subInterval a b) 2 4 :=
  (wkp4_of_secondDeriv_mem_wkp2 (polyWkp4_u2 a b q hq) (polyWkp4_m2 a b q hq)
    ((polyWkp4_u2_spec a b q hq).2.2.trans (polyWkp4_m2_spec a b q hq).1.symm)).choose

private lemma polyWkp4_spec (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    Wkp.value 4 (polyWkp4 a b hab q hq) = Wkp.value 2 (polyWkp4_u2 a b q hq) ∧
      wkp4SecondDerivW1p (polyWkp4 a b hab q hq) = Wkp.lowerOrder 1 (polyWkp4_m2 a b q hq) ∧
      wkp4ThirdDerivW1p (polyWkp4 a b hab q hq) = Wkp.derivW1pL a b 2 (polyWkp4_m2 a b q hq) ∧
      wkp4FourthDeriv (polyWkp4 a b hab q hq) =
        (evalIG 1).compLpL 2 (volume.restrict (Ioo a b))
          (Wkp.iteratedGradient 1 (polyWkp4_m2 a b q hq)) :=
  (wkp4_of_secondDeriv_mem_wkp2 (polyWkp4_u2 a b q hq) (polyWkp4_m2 a b q hq)
    ((polyWkp4_u2_spec a b q hq).2.2.trans (polyWkp4_m2_spec a b q hq).1.symm)).choose_spec

theorem polyWkp4_value_ae (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    (Wkp.value 4 (polyWkp4 a b hab q hq) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] q :=
  (EventuallyEq.of_eq
    (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
      (polyWkp4_spec a b hab q hq).1)).trans
    (polyWkp4_u2_spec a b q hq).1

theorem polyWkp4_rep_apply (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) (t : Icc a b) :
    W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (wkp4Order2 a b (polyWkp4 a b hab q hq))) t = q t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab hq.continuous.continuousOn ?_ t
  rw [Wkp.value_lowerOrder_one, wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
  exact polyWkp4_value_ae a b hab q hq

theorem polyWkp4_derivRep_apply (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q)
    (t : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b (polyWkp4 a b hab q hq)) t =
      deriv q t := by
  rw [Wkp.derivIntervalRepresentativeL_def]
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (hq.continuous_deriv (by norm_num)).continuousOn ?_ t
  rw [Wkp.value_derivW1pL]
  have hord2 : wkp4Order2 a b (polyWkp4 a b hab q hq) = polyWkp4_u2 a b q hq := by
    apply Wkp.ext 2
    rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
    exact (polyWkp4_spec a b hab q hq).1
  rw [hord2]
  exact (polyWkp4_u2_spec a b q hq).2.1

theorem polyWkp4_secondRep_apply (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q)
    (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p (polyWkp4 a b hab q hq)) t =
      iteratedDeriv 2 q t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (hq.continuous_iteratedDeriv 2 (by norm_num)).continuousOn ?_ t
  rw [(polyWkp4_spec a b hab q hq).2.1, Wkp.value_lowerOrder_one]
  exact (polyWkp4_m2_spec a b q hq).1

theorem polyWkp4_thirdRep_apply (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q)
    (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p (polyWkp4 a b hab q hq)) t =
      iteratedDeriv 3 q t := by
  rw [iteratedDeriv_succ]
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    ((contDiff_two_iteratedDeriv_two hq).continuous_deriv (by norm_num)).continuousOn ?_ t
  rw [(polyWkp4_spec a b hab q hq).2.2.1, Wkp.value_derivW1pL]
  exact (polyWkp4_m2_spec a b q hq).2.1

theorem polyWkp4_fourthDeriv_ae (a b : ℝ) (hab : a < b) (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) :
    (wkp4FourthDeriv (polyWkp4 a b hab q hq) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      iteratedDeriv 4 q := by
  rw [(polyWkp4_spec a b hab q hq).2.2.2]
  have hev := (evalIG 1).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 1 (polyWkp4_m2 a b q hq))
  have h2 := (polyWkp4_m2_spec a b q hq).2.2
  filter_upwards [hev, h2] with x hx1 hx2
  rw [hx1, evalIG_one_apply, hx2, iteratedDeriv_comp_add 2 2]

end SmoothWkp4

/-! ### Section 2: Piecewise `W^{4,2}` gluing across `l₀` into `BeamDeflection P.l` -/

section Gluing

variable {k : ℕ} (P : BeamShaker k)

private def glueValFun (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4) (x : ℝ) : ℝ :=
  if x ≤ P.l₀ then
    W1p.intervalRepresentativeL P.l₀_pos (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL))
      (projIcc 0 P.l₀ P.l₀_pos.le x)
  else
    W1p.intervalRepresentativeL P.l₀_lt_l (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR))
      (projIcc P.l₀ P.l P.l₀_lt_l.le x)

private def glueDerivFun (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4) (x : ℝ) : ℝ :=
  if x ≤ P.l₀ then
    Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL)
      (projIcc 0 P.l₀ P.l₀_pos.le x)
  else
    Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR)
      (projIcc P.l₀ P.l P.l₀_lt_l.le x)

private def glueSecondFun (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4) (x : ℝ) : ℝ :=
  (Ioo 0 P.l₀).indicator (wkp4SecondDerivLp uL : ℝ → ℝ) x +
    (Ioo P.l₀ P.l).indicator (wkp4SecondDerivLp uR : ℝ → ℝ) x

private lemma glueValFun_continuous (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (hval : W1p.intervalRepresentativeL P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P)) :
    Continuous (glueValFun P uL uR) := by
  let vL := W1p.intervalRepresentativeL P.l₀_pos (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL))
  let vR := W1p.intervalRepresentativeL P.l₀_lt_l (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR))
  refine Continuous.if_le (vL.continuous.comp continuous_projIcc)
    (vR.continuous.comp continuous_projIcc) continuous_id continuous_const fun x hx ↦ ?_
  have hL : projIcc 0 P.l₀ P.l₀_pos.le x = ptl0L P := by
    ext; rw [hx, projIcc_of_mem P.l₀_pos.le (right_mem_Icc.2 P.l₀_pos.le)]; rfl
  have hR : projIcc P.l₀ P.l P.l₀_lt_l.le x = ptl0R P := by
    ext; rw [hx, projIcc_of_mem P.l₀_lt_l.le (left_mem_Icc.2 P.l₀_lt_l.le)]; rfl
  rw [hL, hR]; exact hval

private lemma glueDerivFun_continuous (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (hderiv : Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR) (ptl0R P)) :
    Continuous (glueDerivFun P uL uR) := by
  let dL := Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL)
  let dR := Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR)
  refine Continuous.if_le (dL.continuous.comp continuous_projIcc)
    (dR.continuous.comp continuous_projIcc) continuous_id continuous_const fun x hx ↦ ?_
  have hL : projIcc 0 P.l₀ P.l₀_pos.le x = ptl0L P := by
    ext; rw [hx, projIcc_of_mem P.l₀_pos.le (right_mem_Icc.2 P.l₀_pos.le)]; rfl
  have hR : projIcc P.l₀ P.l P.l₀_lt_l.le x = ptl0R P := by
    ext; rw [hx, projIcc_of_mem P.l₀_lt_l.le (left_mem_Icc.2 P.l₀_lt_l.le)]; rfl
  rw [hL, hR]; exact hderiv

private lemma glueSecondFun_memLp (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4) :
    MemLp (glueSecondFun P uL uR) 2 (volume.restrict (Ioo 0 P.l)) := by
  have hL : MemLp ((Ioo 0 P.l₀).indicator (wkp4SecondDerivLp uL : ℝ → ℝ)) 2
      (volume.restrict (Ioo 0 P.l)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right P.l₀_lt_l.le)]
    exact Lp.memLp _
  have hR : MemLp ((Ioo P.l₀ P.l).indicator (wkp4SecondDerivLp uR : ℝ → ℝ)) 2
      (volume.restrict (Ioo 0 P.l)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left P.l₀_pos.le)]
    exact Lp.memLp _
  exact hL.add hR

private lemma glue_hasWeakLineDerivOn_first (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (hval : W1p.intervalRepresentativeL P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P))
    (hderiv : Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR) (ptl0R P)) :
    HasWeakLineDerivOn volume (beamInterval P.l) (glueValFun P uL uR) (glueDerivFun P uL uR) 1 := by
  let vL := W1p.intervalRepresentativeL P.l₀_pos (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL))
  let vR := W1p.intervalRepresentativeL P.l₀_lt_l (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR))
  have hd_cont := glueDerivFun_continuous P uL uR hderiv
  have hv_int_d : ∀ x ∈ Icc 0 P.l,
      glueValFun P uL uR x = glueValFun P uL uR 0 + ∫ t in (0 : ℝ)..x, glueDerivFun P uL uR t := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxl_le : x ≤ P.l := hx.2
    by_cases hxl : x ≤ P.l₀
    · have hvx : glueValFun P uL uR x = vL ⟨x, hx0, hxl⟩ := by
        dsimp only [glueValFun]
        rw [ite_eq_left hxl, projIcc_of_mem P.l₀_pos.le ⟨hx0, hxl⟩]
      have hv0 : glueValFun P uL uR 0 = vL (pt0L P) := by
        dsimp only [glueValFun]
        rw [ite_eq_left P.l₀_pos.le, projIcc_of_mem P.l₀_pos.le (left_mem_Icc.2 P.l₀_pos.le)]
        rfl
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (pt0L P) ⟨x, hx0, hxl⟩
      change ∫ t in (0 : ℝ)..x, W1p.gradient (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) t =
        vL ⟨x, hx0, hxl⟩ - vL (pt0L P) at hftc
      have hd_eq : ∫ t in (0 : ℝ)..x, glueDerivFun P uL uR t =
          ∫ t in (0 : ℝ)..x, W1p.gradient (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL P.l₀_pos
            (wkp4Order2 0 P.l₀ uL))
        filter_upwards [hae, volume.ae_ne x] with t ht hnex hmem
        rw [uIoc_of_le hx0] at hmem
        have htx : t < x := lt_of_le_of_ne hmem.2 hnex
        have htl0 : t ≤ P.l₀ := htx.le.trans hxl
        dsimp only [glueDerivFun]
        rw [ite_eq_left htl0, ht ⟨hmem.1, htx.trans_le hxl⟩]
      rw [hvx, hv0, hd_eq, hftc]; ring
    · push Not at hxl
      have hvx : glueValFun P uL uR x = vR ⟨x, hxl.le, hxl_le⟩ := by
        dsimp only [glueValFun]
        rw [ite_eq_right (not_le.mpr hxl), projIcc_of_mem P.l₀_lt_l.le ⟨hxl.le, hxl_le⟩]
      have hv0 : glueValFun P uL uR 0 = vL (pt0L P) := by
        dsimp only [glueValFun]
        rw [ite_eq_left P.l₀_pos.le, projIcc_of_mem P.l₀_pos.le (left_mem_Icc.2 P.l₀_pos.le)]
        rfl
      have hftc1 := W1p.integral_gradient_eq_intervalRepresentativeL_sub P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (pt0L P) (ptl0L P)
      change ∫ t in (0 : ℝ)..P.l₀, W1p.gradient (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) t =
        vL (ptl0L P) - vL (pt0L P) at hftc1
      have hftc2 := W1p.integral_gradient_eq_intervalRepresentativeL_sub P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P) ⟨x, hxl.le, hxl_le⟩
      change ∫ t in P.l₀..x, W1p.gradient (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) t =
        vR ⟨x, hxl.le, hxl_le⟩ - vR (ptl0R P) at hftc2
      have hd_int : IntervalIntegrable (glueDerivFun P uL uR) volume 0 x :=
        hd_cont.intervalIntegrable 0 x
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hd_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, hxl.le⟩)))
        (hd_int.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, hxl.le⟩) right_mem_uIcc))
      have hd_eq1 : ∫ t in (0 : ℝ)..P.l₀, glueDerivFun P uL uR t =
          ∫ t in (0 : ℝ)..P.l₀, W1p.gradient (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL P.l₀_pos
            (wkp4Order2 0 P.l₀ uL))
        filter_upwards [hae, volume.ae_ne P.l₀] with t ht hnel hmem
        rw [uIoc_of_le P.l₀_pos.le] at hmem
        have htl0 : t < P.l₀ := lt_of_le_of_ne hmem.2 hnel
        dsimp only [glueDerivFun]
        rw [ite_eq_left htl0.le, ht ⟨hmem.1, htl0⟩]
      have hd_eq2 : ∫ t in P.l₀..x, glueDerivFun P uL uR t =
          ∫ t in P.l₀..x, W1p.gradient (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL P.l₀_lt_l
            (wkp4Order2 P.l₀ P.l uR))
        filter_upwards [hae, volume.ae_ne x] with t ht hnex hmem
        rw [uIoc_of_le hxl.le] at hmem
        have htx : t < x := lt_of_le_of_ne hmem.2 hnex
        dsimp only [glueDerivFun]
        rw [ite_eq_right (not_le.mpr hmem.1), ht ⟨hmem.1, htx.trans_le hxl_le⟩]
      rw [← hsplit, hd_eq1, hd_eq2, hftc1, hftc2, hvx, hv0]
      change vR ⟨x, hxl.le, hxl_le⟩ = vL (pt0L P) +
        ((vL (ptl0L P) - vL (pt0L P)) + (vR ⟨x, hxl.le, hxl_le⟩ - vR (ptl0R P)))
      rw [hval]; ring
  have hbase : HasWeakLineDerivOn volume (beamInterval P.l)
      (fun x ↦ glueValFun P uL uR 0 + ∫ t in (0 : ℝ)..x, glueDerivFun P uL uR t)
      (glueDerivFun P uL uR) 1 :=
    ((hasWeakLineDerivOn_const (glueValFun P uL uR 0)).add
      (hasWeakLineDerivOn_intervalIntegral_left
        (hd_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self))).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add _))
  refine hbase.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (hv_int_d x (Ioo_subset_Icc_self hx)).symm

private lemma glue_hasWeakLineDerivOn_second (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (hderiv : Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR) (ptl0R P)) :
    HasWeakLineDerivOn volume (beamInterval P.l)
      (glueDerivFun P uL uR) (glueSecondFun P uL uR) 1 := by
  let dL := Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL)
  let dR := Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR)
  have hs_memLp := glueSecondFun_memLp P uL uR
  have hd_int_s : ∀ x ∈ Icc 0 P.l, glueDerivFun P uL uR x =
      glueDerivFun P uL uR 0 + ∫ t in (0 : ℝ)..x, glueSecondFun P uL uR t := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxl_le : x ≤ P.l := hx.2
    have hs_int : IntervalIntegrable (glueSecondFun P uL uR) volume 0 P.l :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le).2
        (hs_memLp.integrable (by norm_num))
    by_cases hxl : x ≤ P.l₀
    · have hdx : glueDerivFun P uL uR x = dL ⟨x, hx0, hxl⟩ := by
        dsimp only [glueDerivFun]
        rw [ite_eq_left hxl, projIcc_of_mem P.l₀_pos.le ⟨hx0, hxl⟩]
      have hd0 : glueDerivFun P uL uR 0 = dL (pt0L P) := by
        dsimp only [glueDerivFun]
        rw [ite_eq_left P.l₀_pos.le, projIcc_of_mem P.l₀_pos.le (left_mem_Icc.2 P.l₀_pos.le)]
        rfl
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub P.l₀_pos
        (Wkp.derivW1pL 0 P.l₀ 2 (wkp4Order2 0 P.l₀ uL)) (pt0L P) ⟨x, hx0, hxl⟩
      simp only [pt0L_val] at hftc
      have hs_eq : ∫ t in (0 : ℝ)..x, glueSecondFun P uL uR t =
          ∫ t in (0 : ℝ)..x, W1p.gradient (Wkp.derivW1pL 0 P.l₀ 2 (wkp4Order2 0 P.l₀ uL)) t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.gradient_derivW1pL_ae (wkp4Order2 0 P.l₀ uL))
        have hae2 := (ae_restrict_iff' measurableSet_Ioo).1 (wkp4SecondDerivLp_ae uL)
        filter_upwards [hae, hae2, volume.ae_ne x] with t ht1 ht2 hnex hmem
        rw [uIoc_of_le hx0] at hmem
        have htx : t < x := lt_of_le_of_ne hmem.2 hnex
        have htl0 : t < P.l₀ := htx.trans_le hxl
        have ht_inL : t ∈ Ioo 0 P.l₀ := ⟨hmem.1, htl0⟩
        dsimp only [glueSecondFun]
        rw [indicator_of_mem ht_inL,
          indicator_of_notMem (fun h : t ∈ Ioo P.l₀ P.l ↦ not_lt.mpr htl0.le h.1),
          add_zero, ht1 ht_inL, ht2 ht_inL]
      rw [hdx, hd0, hs_eq]
      dsimp only [dL]
      rw [Wkp.derivIntervalRepresentativeL_def, hftc]
      ring
    · push Not at hxl
      have hdx : glueDerivFun P uL uR x = dR ⟨x, hxl.le, hxl_le⟩ := by
        dsimp only [glueDerivFun]
        rw [ite_eq_right (not_le.mpr hxl), projIcc_of_mem P.l₀_lt_l.le ⟨hxl.le, hxl_le⟩]
      have hd0 : glueDerivFun P uL uR 0 = dL (pt0L P) := by
        dsimp only [glueDerivFun]
        rw [ite_eq_left P.l₀_pos.le, projIcc_of_mem P.l₀_pos.le (left_mem_Icc.2 P.l₀_pos.le)]
        rfl
      have hftc1 := W1p.integral_gradient_eq_intervalRepresentativeL_sub P.l₀_pos
        (Wkp.derivW1pL 0 P.l₀ 2 (wkp4Order2 0 P.l₀ uL)) (pt0L P) (ptl0L P)
      simp only [pt0L_val, ptl0L_val] at hftc1
      have hftc2 := W1p.integral_gradient_eq_intervalRepresentativeL_sub P.l₀_lt_l
        (Wkp.derivW1pL P.l₀ P.l 2 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P) ⟨x, hxl.le, hxl_le⟩
      simp only [ptl0R_val] at hftc2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hs_int.mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩)))
        (hs_int.mono_set
          (uIcc_subset_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩) (Icc_subset_uIcc hx)))
      have hs_eq1 : ∫ t in (0 : ℝ)..P.l₀, glueSecondFun P uL uR t =
          ∫ t in (0 : ℝ)..P.l₀, W1p.gradient (Wkp.derivW1pL 0 P.l₀ 2 (wkp4Order2 0 P.l₀ uL)) t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.gradient_derivW1pL_ae (wkp4Order2 0 P.l₀ uL))
        have hae2 := (ae_restrict_iff' measurableSet_Ioo).1 (wkp4SecondDerivLp_ae uL)
        filter_upwards [hae, hae2, volume.ae_ne P.l₀] with t ht1 ht2 hnel hmem
        rw [uIoc_of_le P.l₀_pos.le] at hmem
        have htl0 : t < P.l₀ := lt_of_le_of_ne hmem.2 hnel
        have ht_inL : t ∈ Ioo 0 P.l₀ := ⟨hmem.1, htl0⟩
        dsimp only [glueSecondFun]
        rw [indicator_of_mem ht_inL,
          indicator_of_notMem (fun h : t ∈ Ioo P.l₀ P.l ↦ not_lt.mpr htl0.le h.1),
          add_zero, ht1 ht_inL, ht2 ht_inL]
      have hs_eq2 : ∫ t in P.l₀..x, glueSecondFun P uL uR t =
          ∫ t in P.l₀..x, W1p.gradient (Wkp.derivW1pL P.l₀ P.l 2 (wkp4Order2 P.l₀ P.l uR)) t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.gradient_derivW1pL_ae (wkp4Order2 P.l₀ P.l uR))
        have hae2 := (ae_restrict_iff' measurableSet_Ioo).1 (wkp4SecondDerivLp_ae uR)
        filter_upwards [hae, hae2, volume.ae_ne x] with t ht1 ht2 hnex hmem
        rw [uIoc_of_le hxl.le] at hmem
        have htx : t < x := lt_of_le_of_ne hmem.2 hnex
        have ht_inR : t ∈ Ioo P.l₀ P.l := ⟨hmem.1, htx.trans_le hxl_le⟩
        dsimp only [glueSecondFun]
        rw [indicator_of_notMem (fun h : t ∈ Ioo 0 P.l₀ ↦ not_lt.mpr hmem.1.le h.2),
          indicator_of_mem ht_inR, zero_add, ht1 ht_inR, ht2 ht_inR]
      rw [← hsplit, hs_eq1, hs_eq2, hdx, hd0]
      dsimp only [dL, dR]
      have hderiv' := hderiv
      rw [Wkp.derivIntervalRepresentativeL_def, Wkp.derivIntervalRepresentativeL_def] at hderiv'
      rw [Wkp.derivIntervalRepresentativeL_def, Wkp.derivIntervalRepresentativeL_def, hftc1, hftc2]
      rw [hderiv']; ring
  have hbase : HasWeakLineDerivOn volume (beamInterval P.l)
      (fun x ↦ glueDerivFun P uL uR 0 + ∫ t in (0 : ℝ)..x, glueSecondFun P uL uR t)
      (glueSecondFun P uL uR) 1 :=
    ((hasWeakLineDerivOn_const (glueDerivFun P uL uR 0)).add
      (hasWeakLineDerivOn_intervalIntegral_left
        (hs_memLp.integrable (by norm_num)))).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add _))
  refine hbase.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (hd_int_s x (Ioo_subset_Icc_self hx)).symm

/-- Glue compatible left and right `W^{4,2}` pieces across `l₀` into `BeamDeflection P.l`. -/
def glueBeamDeflection (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (h0 : W1p.intervalRepresentativeL P.l₀_pos
      (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (pt0L P) = 0)
    (hl : W1p.intervalRepresentativeL P.l₀_lt_l
      (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptlR P) = 0)
    (hval : W1p.intervalRepresentativeL P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P))
    (hderiv : Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR) (ptl0R P)) :
    BeamDeflection P.l :=
  let hv_cont := glueValFun_continuous P uL uR hval
  let hd_cont := glueDerivFun_continuous P uL uR hderiv
  let hex := Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc 0 P.l hv_cont.continuousOn)
    (memLp_of_continuousOn_Icc 0 P.l hd_cont.continuousOn)
    (glueSecondFun_memLp P uL uR)
    (glue_hasWeakLineDerivOn_first P uL uR hval hderiv)
    (glue_hasWeakLineDerivOn_second P uL uR hderiv)
  let u : W1p volume (beamInterval P.l) 2 := Wkp.lowerOrder 1 hex.choose
  ⟨hex.choose, by
    change u ∈ w1p0Submodule volume (beamInterval P.l) 2
    rw [← sub_zero u]
    refine (W1p.intervalTraceL_eq_iff_sub_mem_w1p0Submodule (by norm_num) P.l_pos u 0).1 ?_
    rw [map_zero]
    have hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] glueValFun P uL uR := by
      dsimp only [u]; rw [Wkp.value_lowerOrder_one]; exact hex.choose_spec.1
    ext
    · rw [W1p.intervalTraceL_apply P.l_pos]
      dsimp only
      rw [intervalRepresentativeL_eq_of_continuousOn 0 P.l P.l_pos hv_cont.continuousOn hae]
      dsimp only [glueValFun]
      rw [ite_eq_left P.l₀_pos.le, projIcc_of_mem P.l₀_pos.le (left_mem_Icc.2 P.l₀_pos.le)]
      exact h0
    · rw [W1p.intervalTraceL_apply P.l_pos]
      dsimp only
      rw [intervalRepresentativeL_eq_of_continuousOn 0 P.l P.l_pos hv_cont.continuousOn hae]
      dsimp only [glueValFun]
      rw [ite_eq_right (not_le.mpr P.l₀_lt_l),
        projIcc_of_mem P.l₀_lt_l.le (right_mem_Icc.2 P.l₀_lt_l.le)]
      exact hl⟩

private lemma glueBeamDeflection_value_ae (uL : Wkp volume (subInterval 0 P.l₀) 2 4)
    (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (h0 : W1p.intervalRepresentativeL P.l₀_pos
      (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (pt0L P) = 0)
    (hl : W1p.intervalRepresentativeL P.l₀_lt_l
      (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptlR P) = 0)
    (hval : W1p.intervalRepresentativeL P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P))
    (hderiv : Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR) (ptl0R P)) :
    (Wkp.value 2 (glueBeamDeflection P uL uR h0 hl hval hderiv).toWkp : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 P.l)] glueValFun P uL uR :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc 0 P.l (glueValFun_continuous P uL uR hval).continuousOn)
    (memLp_of_continuousOn_Icc 0 P.l (glueDerivFun_continuous P uL uR hderiv).continuousOn)
    (glueSecondFun_memLp P uL uR)
    (glue_hasWeakLineDerivOn_first P uL uR hval hderiv)
    (glue_hasWeakLineDerivOn_second P uL uR hderiv)).choose_spec.1

theorem glueBeamDeflection_left_ae {k : ℕ} (P : BeamShaker k)
    (uL : Wkp volume (subInterval 0 P.l₀) 2 4) (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (h0 : W1p.intervalRepresentativeL P.l₀_pos
      (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (pt0L P) = 0)
    (hl : W1p.intervalRepresentativeL P.l₀_lt_l
      (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptlR P) = 0)
    (hval : W1p.intervalRepresentativeL P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P))
    (hderiv : Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR) (ptl0R P)) :
    (Wkp.value 4 uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      Wkp.value 2 (glueBeamDeflection P uL uR h0 hl hval hderiv).toWkp := by
  have hw := (glueBeamDeflection_value_ae P uL uR h0 hl hval hderiv).filter_mono
    (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))
  have hvL := W1p.value_ae_eq_intervalRepresentativeL P.l₀_pos
    (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL))
  rw [Wkp.value_lowerOrder_one] at hvL
  filter_upwards [hw, hvL, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
  dsimp only [glueValFun] at hx1
  rw [Wkp.value_succ 3, Wkp.value_succ 2, ← wkp4Order2_def, hx1, hx2, ite_eq_left hxI.2.le]

theorem glueBeamDeflection_right_ae {k : ℕ} (P : BeamShaker k)
    (uL : Wkp volume (subInterval 0 P.l₀) 2 4) (uR : Wkp volume (subInterval P.l₀ P.l) 2 4)
    (h0 : W1p.intervalRepresentativeL P.l₀_pos
      (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (pt0L P) = 0)
    (hl : W1p.intervalRepresentativeL P.l₀_lt_l
      (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptlR P) = 0)
    (hval : W1p.intervalRepresentativeL P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ uL)) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR)) (ptl0R P))
    (hderiv : Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ uL) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l uR) (ptl0R P)) :
    (Wkp.value 4 uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      Wkp.value 2 (glueBeamDeflection P uL uR h0 hl hval hderiv).toWkp := by
  have hw := (glueBeamDeflection_value_ae P uL uR h0 hl hval hderiv).filter_mono
    (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))
  have hvR := W1p.value_ae_eq_intervalRepresentativeL P.l₀_lt_l
    (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l uR))
  rw [Wkp.value_lowerOrder_one] at hvR
  filter_upwards [hw, hvR, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
  dsimp only [glueValFun] at hx1
  rw [Wkp.value_succ 3, Wkp.value_succ 2, ← wkp4Order2_def, hx1, hx2,
    ite_eq_right (not_le.mpr hxI.1)]

end Gluing

end

end Papers.arxiv_2105_08439

end
