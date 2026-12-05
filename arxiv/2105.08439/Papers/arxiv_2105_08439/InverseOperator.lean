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
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.Poincare
public import Papers.arxiv_2105_08439.Sobolev4
public import Papers.arxiv_2105_08439.StateSpace
public import Papers.arxiv_2105_08439.VolterraLift

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Exact `4 × 4` Interface Matrix, Bounded Open-Loop Inverse `A⁻¹`, and Closedness

This module constructs the exact `4 × 4` interface matrix `K_exact` (`det K_exact = -6 E I l² -
2 ϰ l l₀² (l - l₀)² < 0`) and the bounded linear inverse `undampedBeamInvCLM : X₀ →L[ℝ] X₀`
(`A⁻¹`) mapping into `D(A) = D(\tilde{A})`, establishing closedness of `A` (`arXiv:2105.08439`,
Lemma 1 proof machinery; see `DampedInverse.lean` for `\tilde{A}⁻¹ = dampedBeamInvCLM` and
`isClosed_graph_dampedBeamOp`).

## Main declarations

* `Papers.arxiv_2105_08439.interfaceMatrix`, `Papers.arxiv_2105_08439.det_interfaceMatrix`,
  `Papers.arxiv_2105_08439.det_interfaceMatrix_ne_zero`: exact `4 × 4` interface linear system.
* `Papers.arxiv_2105_08439.undampedBeamInvUL`, `Papers.arxiv_2105_08439.undampedBeamInvUR`,
  `Papers.arxiv_2105_08439.undampedBeamInvU`, `Papers.arxiv_2105_08439.undampedBeamInvCLM`,
  `Papers.arxiv_2105_08439.undampedBeamOp_bijective`,
  `Papers.arxiv_2105_08439.isClosed_graph_undampedBeamOp`: bounded inverse and closedness of `A`.

## Source correspondence

* `Asymptotic.tex`:
  * Lemma 1 (``, `lines 230–319`): `interfaceMatrix`, `det_interfaceMatrix`,
    `undampedBeamInvCLM`, `undampedBeamOp_bijective`, `isClosed_graph_undampedBeamOp` (and
    `DampedInverse.lean` for `dampedBeamInvCLM`, `dampedBeamOp_bijective`,
    `isClosed_graph_dampedBeamOp`).

## Formalization Notes

In `Asymptotic.tex` (lines 281–289), row 3 of the `4 × 4` interface
matrix `K` omits the factor `l₀` in entry `(3, 2)` (writing `(0, 1, 0, l - l₀)` instead of
`(0, l₀, 0, l - l₀)` from `u''(l₀-) = u''(l₀+)`), and the reported determinant formula at line 289
disagrees algebraically with both `det K` and the exact `C²`-interface matrix determinant
`det (interfaceMatrix P) = -6 E I l² - 2 ϰ l l₀² (l - l₀)² < 0`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Matrix Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 1: Continuous `W^{4,2}` lift operators -/

section ContinuityHelpers

private lemma norm_iteratedGradient_le_evalIG :
    ∀ (j : ℕ) (M : IteratedGradient ℝ j), ‖M‖ ≤ |evalIG j M|
  | 0, M => by rw [evalIG_zero_apply, Real.norm_eq_abs]
  | d + 1, M => by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
    have hv : M v = v • M 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul M v (1 : ℝ)
    rw [hv, norm_smul, Real.norm_eq_abs, evalIG_succ_apply, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_iteratedGradient_le_evalIG d (M 1)) (abs_nonneg v)

private lemma norm_iteratedGradient_one_dim_le {a b : ℝ} (j : ℕ)
    (u : Wkp volume (subInterval a b) 2 (j + 1)) :
    ‖Wkp.iteratedGradient j u‖ ≤
      ‖(evalIG j).compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient j u)‖ := by
  have hae := (evalIG j).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient j u)
  rw [Lp.norm_def, Lp.norm_def]
  have hbound : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖(Wkp.iteratedGradient j u : ℝ → IteratedGradient ℝ j) x‖ ≤
        ‖((evalIG j).compLpL 2 (volume.restrict (Ioo a b))
          (Wkp.iteratedGradient j u) : ℝ → ℝ) x‖ := by
    filter_upwards [hae] with x hx
    rw [hx, Real.norm_eq_abs]
    exact norm_iteratedGradient_le_evalIG j (Wkp.iteratedGradient j u x)
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hbound)

private lemma norm_wkp4_le_sum {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    ‖u‖ ≤ ‖Wkp.value 4 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp4Order2 a b u))‖ +
      ‖wkp4SecondDerivLp u‖ + ‖wkp4ThirdDerivLp u‖ + ‖wkp4FourthDeriv u‖ := by
  have h3 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 3 u
  have h2 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 2 (Wkp.lowerOrder 3 u)
  rw [← wkp4Order2_def] at h2
  have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (wkp4Order2 a b u)
  have h0 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0
    (Wkp.lowerOrder 1 (wkp4Order2 a b u))
  have hval : ‖Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (wkp4Order2 a b u))‖ = ‖Wkp.value 4 u‖ := by
    rw [Wkp.lowerOrder_zero, Wkp.value_lowerOrder_one, wkp4Order2_def,
      ← Wkp.value_succ 2, ← Wkp.value_succ 3]
  have hg1 : ‖Wkp.iteratedGradient 1 (wkp4Order2 a b u)‖ ≤ ‖wkp4SecondDerivLp u‖ := by
    rw [wkp4SecondDerivLp_def]; exact norm_iteratedGradient_one_dim_le 1 (wkp4Order2 a b u)
  have hg2 : ‖Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u)‖ ≤ ‖wkp4ThirdDerivLp u‖ := by
    rw [wkp4ThirdDerivLp_def]; exact norm_iteratedGradient_one_dim_le 2 (Wkp.lowerOrder 3 u)
  have hg3 : ‖Wkp.iteratedGradient 3 u‖ ≤ ‖wkp4FourthDeriv u‖ := by
    rw [wkp4FourthDeriv_def]; exact norm_iteratedGradient_one_dim_le 3 u
  linarith

private lemma norm_toLp_primitive_le {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    {F f : ℝ → ℝ} (hF : ∀ t, F t = ∫ s in t₀..t, f s)
    (hf : IntegrableOn f (Ioo a b) volume)
    (hmem : MemLp F 2 (volume.restrict (Ioo a b)))
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hfg : f =ᵐ[volume.restrict (Ioo a b)] (g : ℝ → ℝ)) :
    ‖hmem.toLp F‖ ≤ (b - a) * ‖g‖ := by
  have heq_F : F = fun t ↦ ∫ s in t₀..t, f s := funext hF
  subst heq_F
  have heq_f : eLpNorm f 2 (volume.restrict (Ioo a b)) = eLpNorm (g : ℝ → ℝ) 2
      (volume.restrict (Ioo a b)) := eLpNorm_congr_ae hfg
  have hprim := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (a := a) (b := b)
    (p := 2) (by norm_num) hf ht₀
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp, ← heq_f]
  have hfin : eLpNorm f 2 (volume.restrict (Ioo a b)) ≠ ⊤ := by
    rw [heq_f]; exact Lp.eLpNorm_ne_top g
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hprim
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h1
  exact h1

private lemma norm_wkp4_of_prim_reps {a b : ℝ} (hab : a < b)
    (u : Wkp volume (subInterval a b) 2 4) (f1 f2 f3 f4 : ℝ → ℝ)
    (hc1 : ContinuousOn f1 (Icc a b)) (hc2 : ContinuousOn f2 (Icc a b))
    (hc3 : ContinuousOn f3 (Icc a b)) (hc4 : ContinuousOn f4 (Icc a b))
    (hv4 : (Wkp.value 4 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f4)
    (hr3 : ∀ t : Icc a b, Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b u) t = f3 t)
    (hr2 : ∀ t : Icc a b, W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u) t = f2 t)
    (hr1 : ∀ t : Icc a b, W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u) t = f1 t)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) (hg : wkp4FourthDeriv u = g)
    (hb1 : ‖(hc1.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).toLp f1‖ ≤ (b - a) * ‖g‖)
    (hb2 : ‖(hc2.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).toLp f2‖ ≤ (b - a) *
      ‖(hc1.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).toLp f1‖)
    (hb3 : ‖(hc3.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).toLp f3‖ ≤ (b - a) *
      ‖(hc2.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).toLp f2‖)
    (hb4 : ‖(hc4.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).toLp f4‖ ≤ (b - a) *
      ‖(hc3.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).toLp f3‖) :
    ‖u‖ ≤ (1 + (b - a) + (b - a) ^ 2 + (b - a) ^ 3 + (b - a) ^ 4) * ‖g‖ := by
  let m1 := hc1.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2
  let m2 := hc2.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2
  let m3 := hc3.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2
  let m4 := hc4.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2
  have hv4_eq : Wkp.value 4 u = m4.toLp f4 := Lp.ext (hv4.trans m4.coeFn_toLp.symm)
  have hv3_le : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp4Order2 a b u))‖ ≤ ‖m3.toLp f3‖ := by
    have hle := norm_iteratedGradient_one_dim_le 0 (Wkp.lowerOrder 1 (wkp4Order2 a b u))
    have heq : (evalIG 0).compLpL 2 (volume.restrict (Ioo a b))
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp4Order2 a b u))) = m3.toLp f3 := by
      apply Lp.ext
      have hae1 := (evalIG 0).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp4Order2 a b u)))
      have hae2 := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab (wkp4Order2 a b u)
      filter_upwards [hae1, hae2, m3.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with
        x h1 h2 h3 hxI
      rw [h1, Wkp.iteratedGradient_zero, h2, hr3,
        projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI), h3, evalIG_zero_apply]
    rw [heq] at hle; exact hle
  have hv2_eq : wkp4SecondDerivLp u = m2.toLp f2 := by
    apply Lp.ext
    have hae2 := W1p.value_ae_eq_intervalRepresentativeL hab (wkp4SecondDerivW1p u)
    rw [wkp4SecondDerivW1p_value] at hae2
    filter_upwards [hae2, m2.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hxI
    rw [h1, hr2, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI), h2]
  have hv1_eq : wkp4ThirdDerivLp u = m1.toLp f1 := by
    apply Lp.ext
    have hae1 := W1p.value_ae_eq_intervalRepresentativeL hab (wkp4ThirdDerivW1p u)
    rw [wkp4ThirdDerivW1p_value] at hae1
    filter_upwards [hae1, m1.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hxI
    rw [h1, hr1, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI), h2]
  have hsum := norm_wkp4_le_sum u
  rw [hv4_eq, hv2_eq, hv1_eq, hg] at hsum
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hb2' : ‖m2.toLp f2‖ ≤ (b - a) ^ 2 * ‖g‖ := by
    calc ‖m2.toLp f2‖ ≤ (b - a) * ‖m1.toLp f1‖ := hb2
      _ ≤ (b - a) * ((b - a) * ‖g‖) := mul_le_mul_of_nonneg_left hb1 hba
      _ = (b - a) ^ 2 * ‖g‖ := by ring
  have hb3' : ‖m3.toLp f3‖ ≤ (b - a) ^ 3 * ‖g‖ := by
    calc ‖m3.toLp f3‖ ≤ (b - a) * ‖m2.toLp f2‖ := hb3
      _ ≤ (b - a) * ((b - a) ^ 2 * ‖g‖) := mul_le_mul_of_nonneg_left hb2' hba
      _ = (b - a) ^ 3 * ‖g‖ := by ring
  have hb4' : ‖m4.toLp f4‖ ≤ (b - a) ^ 4 * ‖g‖ := by
    calc ‖m4.toLp f4‖ ≤ (b - a) * ‖m3.toLp f3‖ := hb4
      _ ≤ (b - a) * ((b - a) ^ 3 * ‖g‖) := mul_le_mul_of_nonneg_left hb3' hba
      _ = (b - a) ^ 4 * ‖g‖ := by ring
  linarith

/-- Continuous linear lift of the four-fold left primitive into `W^{4,2}(a, b)`. -/
def prim4Wkp4LeftL {a b : ℝ} (hab : a < b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Wkp volume (subInterval a b) 2 4 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ prim4Wkp4Left a b g hab
      map_add' := fun g₁ g₂ ↦ by
        apply Wkp.ext 4; apply Lp.ext
        filter_upwards [prim4Wkp4Left_value_ae a b (g₁ + g₂) hab,
          prim4Wkp4Left_value_ae a b g₁ hab, prim4Wkp4Left_value_ae a b g₂ hab,
          Wkp.value_add 4 (prim4Wkp4Left a b g₁ hab) (prim4Wkp4Left a b g₂ hab) ▸
            Lp.coeFn_add (Wkp.value 4 (prim4Wkp4Left a b g₁ hab))
              (Wkp.value 4 (prim4Wkp4Left a b g₂ hab)),
          ae_restrict_mem measurableSet_Ioo] with x hx12 hx1 hx2 hadd hxI
        rw [hx12, hadd, Pi.add_apply, hx1, hx2,
          prim4Left_add a b hab.le g₁ g₂ (Ioo_subset_Icc_self hxI)]
      map_smul' := fun c g ↦ by
        apply Wkp.ext 4; apply Lp.ext
        filter_upwards [prim4Wkp4Left_value_ae a b (c • g) hab,
          prim4Wkp4Left_value_ae a b g hab,
          Wkp.value_smul 4 c (prim4Wkp4Left a b g hab) ▸
            Lp.coeFn_smul c (Wkp.value 4 (prim4Wkp4Left a b g hab)),
          ae_restrict_mem measurableSet_Ioo] with x hxc hx1 hsmul hxI
        rw [hxc, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx1,
          prim4Left_smul a b hab.le c g (Ioo_subset_Icc_self hxI)] }
    (1 + (b - a) + (b - a) ^ 2 + (b - a) ^ 3 + (b - a) ^ 4)
    fun g ↦ norm_wkp4_of_prim_reps hab (prim4Wkp4Left a b g hab)
      (prim1Left a b g) (prim2Left a b g) (prim3Left a b g) (prim4Left a b g)
      (continuousOn_prim1Left a b g hab.le) (continuousOn_prim2Left a b g hab.le)
      (continuousOn_prim3Left a b g hab.le) (continuousOn_prim4Left a b g hab.le)
      (prim4Wkp4Left_value_ae a b g hab) (prim4Wkp4Left_derivRep_apply a b g hab)
      (prim4Wkp4Left_secondRep_apply a b g hab) (prim4Wkp4Left_thirdRep_apply a b g hab)
      g (prim4Wkp4Left_fourthDeriv a b g hab)
      (norm_toLp_primitive_le (f := (g : ℝ → ℝ)) hab.le (left_mem_Icc.2 hab.le)
        (prim1Left_def a b g) ((Lp.memLp g).integrable (by norm_num)) _ g EventuallyEq.rfl)
      (norm_toLp_primitive_le (f := prim1Left a b g) hab.le (left_mem_Icc.2 hab.le)
        (prim2Left_def a b g)
        ((continuousOn_prim1Left a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self) _ _
        ((continuousOn_prim1Left a b g hab.le).memLp_restrict_of_subset_isCompact (μ := volume)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp.symm)
      (norm_toLp_primitive_le (f := prim2Left a b g) hab.le (left_mem_Icc.2 hab.le)
        (prim3Left_def a b g)
        ((continuousOn_prim2Left a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self) _ _
        ((continuousOn_prim2Left a b g hab.le).memLp_restrict_of_subset_isCompact (μ := volume)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp.symm)
      (norm_toLp_primitive_le (f := prim3Left a b g) hab.le (left_mem_Icc.2 hab.le)
        (prim4Left_def a b g)
        ((continuousOn_prim3Left a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self) _ _
        ((continuousOn_prim3Left a b g hab.le).memLp_restrict_of_subset_isCompact (μ := volume)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp.symm)

theorem prim4Wkp4LeftL_apply {a b : ℝ} (hab : a < b) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    prim4Wkp4LeftL hab g = prim4Wkp4Left a b g hab := (rfl)

/-- Continuous linear lift of the four-fold right primitive into `W^{4,2}(a, b)`. -/
def prim4Wkp4RightL {a b : ℝ} (hab : a < b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Wkp volume (subInterval a b) 2 4 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ prim4Wkp4Right a b g hab
      map_add' := fun g₁ g₂ ↦ by
        apply Wkp.ext 4; apply Lp.ext
        filter_upwards [prim4Wkp4Right_value_ae a b (g₁ + g₂) hab,
          prim4Wkp4Right_value_ae a b g₁ hab, prim4Wkp4Right_value_ae a b g₂ hab,
          Wkp.value_add 4 (prim4Wkp4Right a b g₁ hab) (prim4Wkp4Right a b g₂ hab) ▸
            Lp.coeFn_add (Wkp.value 4 (prim4Wkp4Right a b g₁ hab))
              (Wkp.value 4 (prim4Wkp4Right a b g₂ hab)),
          ae_restrict_mem measurableSet_Ioo] with x hx12 hx1 hx2 hadd hxI
        rw [hx12, hadd, Pi.add_apply, hx1, hx2,
          prim4Right_add a b hab.le g₁ g₂ (Ioo_subset_Icc_self hxI)]
      map_smul' := fun c g ↦ by
        apply Wkp.ext 4; apply Lp.ext
        filter_upwards [prim4Wkp4Right_value_ae a b (c • g) hab,
          prim4Wkp4Right_value_ae a b g hab,
          Wkp.value_smul 4 c (prim4Wkp4Right a b g hab) ▸
            Lp.coeFn_smul c (Wkp.value 4 (prim4Wkp4Right a b g hab)),
          ae_restrict_mem measurableSet_Ioo] with x hxc hx1 hsmul hxI
        rw [hxc, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx1,
          prim4Right_smul a b hab.le c g (Ioo_subset_Icc_self hxI)] }
    (1 + (b - a) + (b - a) ^ 2 + (b - a) ^ 3 + (b - a) ^ 4)
    fun g ↦ norm_wkp4_of_prim_reps hab (prim4Wkp4Right a b g hab)
      (prim1Right a b g) (prim2Right a b g) (prim3Right a b g) (prim4Right a b g)
      (continuousOn_prim1Right a b g hab.le) (continuousOn_prim2Right a b g hab.le)
      (continuousOn_prim3Right a b g hab.le) (continuousOn_prim4Right a b g hab.le)
      (prim4Wkp4Right_value_ae a b g hab) (prim4Wkp4Right_derivRep_apply a b g hab)
      (prim4Wkp4Right_secondRep_apply a b g hab) (prim4Wkp4Right_thirdRep_apply a b g hab)
      g (prim4Wkp4Right_fourthDeriv a b g hab)
      (norm_toLp_primitive_le (f := (g : ℝ → ℝ)) hab.le (right_mem_Icc.2 hab.le)
        (prim1Right_def a b g) ((Lp.memLp g).integrable (by norm_num)) _ g EventuallyEq.rfl)
      (norm_toLp_primitive_le (f := prim1Right a b g) hab.le (right_mem_Icc.2 hab.le)
        (prim2Right_def a b g)
        ((continuousOn_prim1Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self) _ _
        ((continuousOn_prim1Right a b g hab.le).memLp_restrict_of_subset_isCompact (μ := volume)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp.symm)
      (norm_toLp_primitive_le (f := prim2Right a b g) hab.le (right_mem_Icc.2 hab.le)
        (prim3Right_def a b g)
        ((continuousOn_prim2Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self) _ _
        ((continuousOn_prim2Right a b g hab.le).memLp_restrict_of_subset_isCompact (μ := volume)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp.symm)
      (norm_toLp_primitive_le (f := prim3Right a b g) hab.le (right_mem_Icc.2 hab.le)
        (prim4Right_def a b g)
        ((continuousOn_prim3Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self) _ _
        ((continuousOn_prim3Right a b g hab.le).memLp_restrict_of_subset_isCompact (μ := volume)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp.symm)

theorem prim4Wkp4RightL_apply {a b : ℝ} (hab : a < b) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    prim4Wkp4RightL hab g = prim4Wkp4Right a b g hab := (rfl)

end ContinuityHelpers

/-! ### Section 2: Exact `4 × 4` interface matrix `K_exact` -/

section InterfaceSystem

variable {k : ℕ} (P : BeamShaker k)

/-- Exact `4 × 4` interface matrix encoding `C²` continuity and the shaker shear-jump balance at
`x = l₀` (`Asymptotic.tex`, line 281, corrected row 3). -/
def interfaceMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i with
    | 0 => ![P.l₀, P.l₀ ^ 3, P.l - P.l₀, (P.l - P.l₀) ^ 3] j
    | 1 => ![1, 3 * P.l₀ ^ 2, -1, -3 * (P.l - P.l₀) ^ 2] j
    | 2 => ![0, P.l₀, 0, P.l - P.l₀] j
    | 3 => ![-P.kappa * P.l₀, 6 * P.E * P.I - P.kappa * P.l₀ ^ 3, 0, -6 * P.E * P.I] j

/-- Definitional formula for `interfaceMatrix`. -/
theorem interfaceMatrix_def :
    interfaceMatrix P =
      Matrix.of fun i j ↦ match i with
        | 0 => ![P.l₀, P.l₀ ^ 3, P.l - P.l₀, (P.l - P.l₀) ^ 3] j
        | 1 => ![1, 3 * P.l₀ ^ 2, -1, -3 * (P.l - P.l₀) ^ 2] j
        | 2 => ![0, P.l₀, 0, P.l - P.l₀] j
        | 3 => ![-P.kappa * P.l₀, 6 * P.E * P.I - P.kappa * P.l₀ ^ 3, 0, -6 * P.E * P.I] j :=
  (rfl)

/-- Exact determinant formula `det K_exact = -6 E I l² - 2 ϰ l l₀² (l - l₀)²`. -/
theorem det_interfaceMatrix :
    (interfaceMatrix P).det =
      -6 * P.E * P.I * P.l ^ 2 - 2 * P.kappa * P.l * P.l₀ ^ 2 * (P.l - P.l₀) ^ 2 := by
  rw [interfaceMatrix, Matrix.det_fin_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

/-- The determinant of `interfaceMatrix P` is strictly negative, hence nonzero. -/
theorem det_interfaceMatrix_ne_zero : (interfaceMatrix P).det ≠ 0 := by
  rw [det_interfaceMatrix]
  have h1 : 0 < 6 * P.E * P.I * P.l ^ 2 := by
    have := P.E_pos; have := P.I_pos; have := P.l_pos; positivity
  have h2 : 0 < 2 * P.kappa * P.l * P.l₀ ^ 2 * (P.l - P.l₀) ^ 2 := by
    have := P.kappa_pos; have := P.l_pos; have := P.l₀_pos
    have := sub_pos.mpr P.l₀_lt_l; positivity
  linarith

end InterfaceSystem

/-! ### Section 3: Bounded inverse `A⁻¹` and closedness of `A` -/

section InverseOperators

variable {k : ℕ} (P : BeamShaker k)

private def lpRestrictCLM {s t : Set ℝ} (hst : s ⊆ t) :
    Lp ℝ 2 (volume.restrict t) →L[ℝ] Lp ℝ 2 (volume.restrict s) :=
  Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa using Measure.restrict_mono hst (le_rfl : volume ≤ volume))

private lemma lpRestrictCLM_ae {s t : Set ℝ} (hst : s ⊆ t) (f : Lp ℝ 2 (volume.restrict t)) :
    (lpRestrictCLM hst f : ℝ → ℝ) =ᵐ[volume.restrict s] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa using Measure.restrict_mono hst (le_rfl : volume ≤ volume)) f

private def sourceG : BeamStateSpace P →L[ℝ] L2Interval P.l :=
  (-(P.rho / (P.E * P.I))) • ((BeamAmbientSpace.projV P).comp (compatibilitySubmodule P).subtypeL)

private def sourceGL : BeamStateSpace P →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 P.l₀)) :=
  (lpRestrictCLM (Ioo_subset_Ioo_right P.l₀_lt_l.le)).comp (sourceG P)

private def sourceGR : BeamStateSpace P →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo P.l₀ P.l)) :=
  (lpRestrictCLM (Ioo_subset_Ioo_left P.l₀_pos.le)).comp (sourceG P)

private def momentFullCLM (w : ℝ → ℝ) (hw : Continuous w) : BeamStateSpace P →L[ℝ] ℝ :=
  let wLp : L2Interval P.l :=
    (hw.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
      (isCompact_Icc (a := 0) (b := P.l)) measurableSet_Ioo Ioo_subset_Icc_self 2).toLp w
  (innerSL ℝ wLp).comp (sourceG P)

private theorem momentFullCLM_apply (w : ℝ → ℝ) (hw : Continuous w) (η : BeamStateSpace P) :
    momentFullCLM P w hw η = ∫ s in (0 : ℝ)..P.l, w s * (sourceG P η) s := by
  dsimp only [momentFullCLM]
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def,
    intervalIntegral.integral_of_le P.l_pos.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  let m := hw.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
    (isCompact_Icc (a := 0) (b := P.l)) measurableSet_Ioo Ioo_subset_Icc_self 2
  filter_upwards [m.coeFn_toLp] with s hs
  rw [hs, RCLike.inner_apply, conj_trivial, mul_comm]

private def momentLeftCLM (w : ℝ → ℝ) (hw : Continuous w) : BeamStateSpace P →L[ℝ] ℝ :=
  let wLp : Lp ℝ 2 (volume.restrict (Ioo 0 P.l₀)) :=
    (hw.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
      (isCompact_Icc (a := 0) (b := P.l₀)) measurableSet_Ioo Ioo_subset_Icc_self 2).toLp w
  (innerSL ℝ wLp).comp (sourceGL P)

private theorem momentLeftCLM_apply (w : ℝ → ℝ) (hw : Continuous w) (η : BeamStateSpace P) :
    momentLeftCLM P w hw η = ∫ s in (0 : ℝ)..P.l₀, w s * (sourceGL P η) s := by
  dsimp only [momentLeftCLM]
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def,
    intervalIntegral.integral_of_le P.l₀_pos.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  let m := hw.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
    (isCompact_Icc (a := 0) (b := P.l₀)) measurableSet_Ioo Ioo_subset_Icc_self 2
  filter_upwards [m.coeFn_toLp] with s hs
  rw [hs, RCLike.inner_apply, conj_trivial, mul_comm]

private def rhsCoordCLM : Fin 4 → (BeamStateSpace P →L[ℝ] ℝ)
  | 0 => (-(1 / 6 : ℝ)) • momentFullCLM P (fun s ↦ (P.l₀ - s) ^ 3)
      ((continuous_const.sub continuous_id).pow 3)
  | 1 => (-(1 / 2 : ℝ)) • momentFullCLM P (fun s ↦ (P.l₀ - s) ^ 2)
      ((continuous_const.sub continuous_id).pow 2)
  | 2 => (-(1 / 6 : ℝ)) • momentFullCLM P (fun s ↦ P.l₀ - s)
      (continuous_const.sub continuous_id)
  | 3 => P.m • ((BeamAmbientSpace.projQ P).comp (compatibilitySubmodule P).subtypeL) -
      (P.E * P.I) • momentFullCLM P (fun _ ↦ 1) continuous_const +
      (P.kappa / 6) • momentLeftCLM P (fun s ↦ (P.l₀ - s) ^ 3)
        ((continuous_const.sub continuous_id).pow 3)

private def coeffCLM (i : Fin 4) : BeamStateSpace P →L[ℝ] ℝ :=
  ∑ j : Fin 4, ((interfaceMatrix P)⁻¹ i j) • rhsCoordCLM P j

private theorem interfaceMatrix_mulVec_coeffCLM (η : BeamStateSpace P) :
    (interfaceMatrix P) *ᵥ (fun j : Fin 4 ↦ coeffCLM P j η) =
      fun i : Fin 4 ↦ rhsCoordCLM P i η := by
  have heq : (fun j : Fin 4 ↦ coeffCLM P j η) =
      (interfaceMatrix P)⁻¹ *ᵥ (fun i : Fin 4 ↦ rhsCoordCLM P i η) := by
    ext j; simp [coeffCLM, Matrix.mulVec, dotProduct]
  rw [heq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_interfaceMatrix_ne_zero P).isUnit,
    Matrix.one_mulVec]

private def basisU1L : Wkp volume (subInterval 0 P.l₀) 2 4 :=
  polyWkp4 0 P.l₀ P.l₀_pos (fun x ↦ x) contDiff_id

private def basisU2L : Wkp volume (subInterval 0 P.l₀) 2 4 :=
  polyWkp4 0 P.l₀ P.l₀_pos (fun x ↦ x ^ 3) (contDiff_id.pow 3)

private def basisU3R : Wkp volume (subInterval P.l₀ P.l) 2 4 :=
  polyWkp4 P.l₀ P.l P.l₀_lt_l (fun x ↦ x - P.l) (contDiff_id.sub contDiff_const)

private def basisU4R : Wkp volume (subInterval P.l₀ P.l) 2 4 :=
  polyWkp4 P.l₀ P.l P.l₀_lt_l (fun x ↦ (x - P.l) ^ 3) ((contDiff_id.sub contDiff_const).pow 3)

/-- Left `W^{4,2}(0, l₀)` component of `A⁻¹ η`. -/
def undampedBeamInvUL : BeamStateSpace P →L[ℝ] Wkp volume (subInterval 0 P.l₀) 2 4 :=
  (coeffCLM P 0).smulRight (basisU1L P) + (coeffCLM P 1).smulRight (basisU2L P) +
    (prim4Wkp4LeftL P.l₀_pos).comp (sourceGL P)

/-- Right `W^{4,2}(l₀, l)` component of `A⁻¹ η`. -/
def undampedBeamInvUR : BeamStateSpace P →L[ℝ] Wkp volume (subInterval P.l₀ P.l) 2 4 :=
  (coeffCLM P 2).smulRight (basisU3R P) + (coeffCLM P 3).smulRight (basisU4R P) +
    (prim4Wkp4RightL P.l₀_lt_l).comp (sourceGR P)

private theorem deriv_x_eq : deriv (fun x : ℝ ↦ x) = fun _ ↦ (1 : ℝ) := by
  ext x; exact (hasDerivAt_id x).deriv

private theorem deriv_x_sub_eq (c : ℝ) : deriv (fun x : ℝ ↦ x - c) = fun _ ↦ (1 : ℝ) := by
  ext x; exact ((hasDerivAt_id x).sub_const c).deriv

private theorem deriv_x_pow3_eq : deriv (fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ 3 * x ^ 2 := by
  ext x
  change deriv (id ^ 3) x = 3 * x ^ 2
  rw [((hasDerivAt_id x).pow 3).deriv]
  simp

private theorem deriv_x_sub_pow3_eq (c : ℝ) :
    deriv (fun x : ℝ ↦ (x - c) ^ 3) = fun x : ℝ ↦ 3 * (x - c) ^ 2 := by
  ext x
  change deriv ((fun x ↦ id x - c) ^ 3) x = 3 * (x - c) ^ 2
  rw [(((hasDerivAt_id x).sub_const c).pow 3).deriv]
  simp

private theorem iteratedDeriv2_x_eq : iteratedDeriv 2 (fun x : ℝ ↦ x) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_x_eq]; ext x; exact deriv_const x 1

private theorem iteratedDeriv2_x_sub_eq (c : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ x - c) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_x_sub_eq]; ext x; exact deriv_const x 1

private theorem iteratedDeriv2_x_pow3_eq :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ 6 * x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_x_pow3_eq]
  ext x
  change deriv (fun y ↦ 3 * (id ^ 2) y) x = 6 * x
  rw [(((hasDerivAt_id x).pow 2).const_mul (3 : ℝ)).deriv]
  simp; ring

private theorem iteratedDeriv2_x_sub_pow3_eq (c : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ (x - c) ^ 3) = fun x : ℝ ↦ 6 * (x - c) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_x_sub_pow3_eq]
  ext x
  change deriv (fun y ↦ 3 * ((fun x ↦ id x - c) ^ 2) y) x = 6 * (x - c)
  rw [((((hasDerivAt_id x).sub_const c).pow 2).const_mul (3 : ℝ)).deriv]
  simp; ring

private theorem iteratedDeriv3_x_eq : iteratedDeriv 3 (fun x : ℝ ↦ x) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv2_x_eq]; ext x; exact deriv_const x 0

private theorem iteratedDeriv3_x_sub_eq (c : ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ x - c) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv2_x_sub_eq]; ext x; exact deriv_const x 0

private theorem iteratedDeriv3_x_pow3_eq :
    iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3) = fun _ ↦ (6 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv2_x_pow3_eq]
  ext x
  change deriv (fun y ↦ 6 * id y) x = 6
  rw [((hasDerivAt_id x).const_mul (6 : ℝ)).deriv]
  simp

private theorem iteratedDeriv3_x_sub_pow3_eq (c : ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ (x - c) ^ 3) = fun _ ↦ (6 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv2_x_sub_pow3_eq]
  ext x
  change deriv (fun y ↦ 6 * (id y - c)) x = 6
  rw [(((hasDerivAt_id x).sub_const c).const_mul (6 : ℝ)).deriv]
  simp

private theorem iteratedDeriv4_x_eq : iteratedDeriv 4 (fun x : ℝ ↦ x) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv3_x_eq]; ext x; exact deriv_const x 0

private theorem iteratedDeriv4_x_sub_eq (c : ℝ) :
    iteratedDeriv 4 (fun x : ℝ ↦ x - c) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv3_x_sub_eq]; ext x; exact deriv_const x 0

private theorem iteratedDeriv4_x_pow3_eq :
    iteratedDeriv 4 (fun x : ℝ ↦ x ^ 3) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv3_x_pow3_eq]; ext x; exact deriv_const x 6

private theorem iteratedDeriv4_x_sub_pow3_eq (c : ℝ) :
    iteratedDeriv 4 (fun x : ℝ ↦ (x - c) ^ 3) = fun _ ↦ (0 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv3_x_sub_pow3_eq]; ext x; exact deriv_const x 6

private lemma integral_full_eq_left_add_right (w : ℝ → ℝ) (hw : Continuous w)
    (η : BeamStateSpace P) :
    (∫ s in (0 : ℝ)..P.l, w s * (sourceG P η) s) =
      (∫ s in (0 : ℝ)..P.l₀, w s * (sourceGL P η) s) +
      (∫ s in P.l₀..P.l, w s * (sourceGR P η) s) := by
  have hint : IntervalIntegrable (fun s ↦ w s * (sourceG P η) s) volume 0 P.l :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le).2
      ((Lp.memLp (sourceG P η)).integrable (by norm_num))).continuousOn_mul hw.continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩)))
    (hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩) right_mem_uIcc))
  have hL : ∫ s in (0 : ℝ)..P.l₀, w s * (sourceG P η) s =
      ∫ s in (0 : ℝ)..P.l₀, w s * (sourceGL P η) s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (lpRestrictCLM_ae (Ioo_subset_Ioo_right P.l₀_lt_l.le) (sourceG P η))
    filter_upwards [hae, volume.ae_ne P.l₀] with s hs hnel hmem
    rw [uIoc_of_le P.l₀_pos.le] at hmem
    dsimp only [sourceGL]
    rw [ContinuousLinearMap.comp_apply, hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hnel⟩]
  have hR : ∫ s in P.l₀..P.l, w s * (sourceG P η) s =
      ∫ s in P.l₀..P.l, w s * (sourceGR P η) s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (lpRestrictCLM_ae (Ioo_subset_Ioo_left P.l₀_pos.le) (sourceG P η))
    filter_upwards [hae, volume.ae_ne P.l] with s hs hne hmem
    rw [uIoc_of_le P.l₀_lt_l.le] at hmem
    dsimp only [sourceGR]
    rw [ContinuousLinearMap.comp_apply, hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
  rw [← hsplit, hL, hR]

private lemma rep_linComb {a b : ℝ} (hab : a < b) (c₁ c₂ : ℝ)
    (u₁ u₂ u₃ : Wkp volume (subInterval a b) 2 4) (t : Icc a b) :
    W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (wkp4Order2 a b (c₁ • u₁ + c₂ • u₂ + u₃))) t =
      c₁ * W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (wkp4Order2 a b u₁)) t +
      c₂ * W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (wkp4Order2 a b u₂)) t +
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (wkp4Order2 a b u₃)) t := by
  let L : Wkp volume (subInterval a b) 2 2 →L[ℝ] C(Icc a b, ℝ) :=
    (W1p.intervalRepresentativeL hab).comp (Wkp.lowerOrderL 1)
  have hL : ∀ v, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) = L v := fun v ↦ by
    rw [← Wkp.lowerOrderL_apply 1]; rfl
  rw [hL, hL, hL, hL, wkp4Order2_add, wkp4Order2_add, wkp4Order2_smul, wkp4Order2_smul,
    map_add, map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma derivRep_linComb {a b : ℝ} (hab : a < b) (c₁ c₂ : ℝ)
    (u₁ u₂ u₃ : Wkp volume (subInterval a b) 2 4) (t : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b (c₁ • u₁ + c₂ • u₂ + u₃)) t =
      c₁ * Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b u₁) t +
      c₂ * Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b u₂) t +
      Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b u₃) t := by
  rw [wkp4Order2_add, wkp4Order2_add, wkp4Order2_smul, wkp4Order2_smul,
    map_add, map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma secondRep_linComb {a b : ℝ} (hab : a < b) (c₁ c₂ : ℝ)
    (u₁ u₂ u₃ : Wkp volume (subInterval a b) 2 4) (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p (c₁ • u₁ + c₂ • u₂ + u₃)) t =
      c₁ * W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u₁) t +
      c₂ * W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u₂) t +
      W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p u₃) t := by
  rw [wkp4SecondDerivW1p_add, wkp4SecondDerivW1p_add, wkp4SecondDerivW1p_smul,
    wkp4SecondDerivW1p_smul, map_add, map_add, map_smul, map_smul,
    ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma thirdRep_linComb {a b : ℝ} (hab : a < b) (c₁ c₂ : ℝ)
    (u₁ u₂ u₃ : Wkp volume (subInterval a b) 2 4) (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p (c₁ • u₁ + c₂ • u₂ + u₃)) t =
      c₁ * W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u₁) t +
      c₂ * W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u₂) t +
      W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p u₃) t := by
  rw [wkp4ThirdDerivW1p_add, wkp4ThirdDerivW1p_add, wkp4ThirdDerivW1p_smul,
    wkp4ThirdDerivW1p_smul, map_add, map_add, map_smul, map_smul,
    ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma invUL_rep_eval (η : BeamStateSpace P) (t : Icc 0 P.l₀) :
    W1p.intervalRepresentativeL P.l₀_pos
      (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ (undampedBeamInvUL P η))) t =
      coeffCLM P 0 η * t.1 + coeffCLM P 1 η * t.1 ^ 3 +
        prim4Left 0 P.l₀ (sourceGL P η) t.1 := by
  dsimp only [undampedBeamInvUL]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [rep_linComb]
  dsimp only [basisU1L, basisU2L]
  rw [polyWkp4_rep_apply, polyWkp4_rep_apply, ContinuousLinearMap.comp_apply,
    prim4Wkp4LeftL_apply, prim4Wkp4Left_rep_apply]

private lemma invUR_rep_eval (η : BeamStateSpace P) (t : Icc P.l₀ P.l) :
    W1p.intervalRepresentativeL P.l₀_lt_l
      (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η))) t =
      coeffCLM P 2 η * (t.1 - P.l) + coeffCLM P 3 η * (t.1 - P.l) ^ 3 +
        prim4Right P.l₀ P.l (sourceGR P η) t.1 := by
  dsimp only [undampedBeamInvUR]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [rep_linComb]
  dsimp only [basisU3R, basisU4R]
  rw [polyWkp4_rep_apply, polyWkp4_rep_apply, ContinuousLinearMap.comp_apply,
    prim4Wkp4RightL_apply, prim4Wkp4Right_rep_apply]

private lemma invUL_derivRep_eval (η : BeamStateSpace P) (t : Icc 0 P.l₀) :
    Wkp.derivIntervalRepresentativeL P.l₀_pos (wkp4Order2 0 P.l₀ (undampedBeamInvUL P η)) t =
      coeffCLM P 0 η + coeffCLM P 1 η * (3 * t.1 ^ 2) +
        prim3Left 0 P.l₀ (sourceGL P η) t.1 := by
  dsimp only [undampedBeamInvUL]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [derivRep_linComb]
  dsimp only [basisU1L, basisU2L]
  rw [polyWkp4_derivRep_apply, polyWkp4_derivRep_apply, ContinuousLinearMap.comp_apply,
    prim4Wkp4LeftL_apply, prim4Wkp4Left_derivRep_apply, deriv_x_eq, deriv_x_pow3_eq]
  dsimp only; ring

private lemma invUR_derivRep_eval (η : BeamStateSpace P) (t : Icc P.l₀ P.l) :
    Wkp.derivIntervalRepresentativeL P.l₀_lt_l (wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η)) t =
      coeffCLM P 2 η + coeffCLM P 3 η * (3 * (t.1 - P.l) ^ 2) +
        prim3Right P.l₀ P.l (sourceGR P η) t.1 := by
  dsimp only [undampedBeamInvUR]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [derivRep_linComb]
  dsimp only [basisU3R, basisU4R]
  rw [polyWkp4_derivRep_apply, polyWkp4_derivRep_apply, ContinuousLinearMap.comp_apply,
    prim4Wkp4RightL_apply, prim4Wkp4Right_derivRep_apply, deriv_x_sub_eq, deriv_x_sub_pow3_eq]
  dsimp only; ring

private lemma basisU1L_secondRep (t : Icc 0 P.l₀) :
    W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p (basisU1L P)) t = 0 := by
  dsimp only [basisU1L]
  rw [polyWkp4_secondRep_apply, iteratedDeriv2_x_eq]

private lemma basisU2L_secondRep (t : Icc 0 P.l₀) :
    W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p (basisU2L P)) t = 6 * t.1 := by
  dsimp only [basisU2L]
  rw [polyWkp4_secondRep_apply, iteratedDeriv2_x_pow3_eq]

private lemma basisU3R_secondRep (t : Icc P.l₀ P.l) :
    W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p (basisU3R P)) t = 0 := by
  dsimp only [basisU3R]
  rw [polyWkp4_secondRep_apply, iteratedDeriv2_x_sub_eq]

private lemma basisU4R_secondRep (t : Icc P.l₀ P.l) :
    W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p (basisU4R P)) t =
      6 * (t.1 - P.l) := by
  dsimp only [basisU4R]
  rw [polyWkp4_secondRep_apply, iteratedDeriv2_x_sub_pow3_eq]

private lemma basisU1L_thirdRep (t : Icc 0 P.l₀) :
    W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p (basisU1L P)) t = 0 := by
  dsimp only [basisU1L]
  rw [polyWkp4_thirdRep_apply, iteratedDeriv3_x_eq]

private lemma basisU2L_thirdRep (t : Icc 0 P.l₀) :
    W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p (basisU2L P)) t = 6 := by
  dsimp only [basisU2L]
  rw [polyWkp4_thirdRep_apply, iteratedDeriv3_x_pow3_eq]

private lemma basisU3R_thirdRep (t : Icc P.l₀ P.l) :
    W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p (basisU3R P)) t = 0 := by
  dsimp only [basisU3R]
  rw [polyWkp4_thirdRep_apply, iteratedDeriv3_x_sub_eq]

private lemma basisU4R_thirdRep (t : Icc P.l₀ P.l) :
    W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p (basisU4R P)) t = 6 := by
  dsimp only [basisU4R]
  rw [polyWkp4_thirdRep_apply, iteratedDeriv3_x_sub_pow3_eq]

private lemma invUL_secondRep_eval (η : BeamStateSpace P) (t : Icc 0 P.l₀) :
    W1p.intervalRepresentativeL P.l₀_pos (wkp4SecondDerivW1p (undampedBeamInvUL P η)) t =
      coeffCLM P 1 η * (6 * t.1) + prim2Left 0 P.l₀ (sourceGL P η) t.1 := by
  dsimp only [undampedBeamInvUL]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [secondRep_linComb, basisU1L_secondRep, basisU2L_secondRep, ContinuousLinearMap.comp_apply,
    prim4Wkp4LeftL_apply, prim4Wkp4Left_secondRep_apply]
  ring

private lemma invUR_secondRep_eval (η : BeamStateSpace P) (t : Icc P.l₀ P.l) :
    W1p.intervalRepresentativeL P.l₀_lt_l (wkp4SecondDerivW1p (undampedBeamInvUR P η)) t =
      coeffCLM P 3 η * (6 * (t.1 - P.l)) + prim2Right P.l₀ P.l (sourceGR P η) t.1 := by
  dsimp only [undampedBeamInvUR]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [secondRep_linComb, basisU3R_secondRep, basisU4R_secondRep, ContinuousLinearMap.comp_apply,
    prim4Wkp4RightL_apply, prim4Wkp4Right_secondRep_apply]
  ring

private lemma invUL_thirdRep_eval (η : BeamStateSpace P) (t : Icc 0 P.l₀) :
    W1p.intervalRepresentativeL P.l₀_pos (wkp4ThirdDerivW1p (undampedBeamInvUL P η)) t =
      coeffCLM P 1 η * 6 + prim1Left 0 P.l₀ (sourceGL P η) t.1 := by
  dsimp only [undampedBeamInvUL]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [thirdRep_linComb, basisU1L_thirdRep, basisU2L_thirdRep, ContinuousLinearMap.comp_apply,
    prim4Wkp4LeftL_apply, prim4Wkp4Left_thirdRep_apply]
  ring

private lemma invUR_thirdRep_eval (η : BeamStateSpace P) (t : Icc P.l₀ P.l) :
    W1p.intervalRepresentativeL P.l₀_lt_l (wkp4ThirdDerivW1p (undampedBeamInvUR P η)) t =
      coeffCLM P 3 η * 6 + prim1Right P.l₀ P.l (sourceGR P η) t.1 := by
  dsimp only [undampedBeamInvUR]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [thirdRep_linComb, basisU3R_thirdRep, basisU4R_thirdRep, ContinuousLinearMap.comp_apply,
    prim4Wkp4RightL_apply, prim4Wkp4Right_thirdRep_apply]
  ring

private lemma invUL_bc_zero (η : BeamStateSpace P) :
    W1p.intervalRepresentativeL P.l₀_pos
      (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ (undampedBeamInvUL P η))) (pt0L P) = 0 := by
  rw [invUL_rep_eval, pt0L_val, prim4Left_left]; ring

private lemma invUR_bc_l (η : BeamStateSpace P) :
    W1p.intervalRepresentativeL P.l₀_lt_l
      (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η))) (ptlR P) = 0 := by
  rw [invUR_rep_eval, ptlR_val, prim4Right_right]; ring

private lemma inv_interface_val (η : BeamStateSpace P) :
    W1p.intervalRepresentativeL P.l₀_pos
        (Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ (undampedBeamInvUL P η))) (ptl0L P) =
      W1p.intervalRepresentativeL P.l₀_lt_l
        (Wkp.lowerOrder 1 (wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η))) (ptl0R P) := by
  rw [invUL_rep_eval, invUR_rep_eval]
  change coeffCLM P 0 η * P.l₀ + coeffCLM P 1 η * P.l₀ ^ 3 +
      prim4Left 0 P.l₀ (sourceGL P η) P.l₀ =
    coeffCLM P 2 η * (P.l₀ - P.l) + coeffCLM P 3 η * (P.l₀ - P.l) ^ 3 +
      prim4Right P.l₀ P.l (sourceGR P η) P.l₀
  rw [prim4Left_end_b 0 P.l₀ (sourceGL P η) P.l₀_pos.le,
    prim4Right_end_a P.l₀ P.l (sourceGR P η) P.l₀_lt_l.le]
  have heq0 := congrFun (interfaceMatrix_mulVec_coeffCLM P η) 0
  simp only [interfaceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, rhsCoordCLM, smul_apply, smul_eq_mul, momentFullCLM_apply] at heq0
  have hsplit := integral_full_eq_left_add_right P (fun s ↦ (P.l₀ - s) ^ 3)
    ((continuous_const.sub continuous_id).pow 3) η
  have hflip : ∫ s in P.l₀..P.l, (s - P.l₀) ^ 3 * (sourceGR P η) s =
      -(∫ s in P.l₀..P.l, (P.l₀ - s) ^ 3 * (sourceGR P η) s) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hflip]; linarith

private lemma inv_interface_deriv (η : BeamStateSpace P) :
    Wkp.derivIntervalRepresentativeL P.l₀_pos
        (wkp4Order2 0 P.l₀ (undampedBeamInvUL P η)) (ptl0L P) =
      Wkp.derivIntervalRepresentativeL P.l₀_lt_l
        (wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η)) (ptl0R P) := by
  rw [invUL_derivRep_eval, invUR_derivRep_eval]
  change coeffCLM P 0 η + coeffCLM P 1 η * (3 * P.l₀ ^ 2) +
      prim3Left 0 P.l₀ (sourceGL P η) P.l₀ =
    coeffCLM P 2 η + coeffCLM P 3 η * (3 * (P.l₀ - P.l) ^ 2) +
      prim3Right P.l₀ P.l (sourceGR P η) P.l₀
  rw [prim3Left_end_b 0 P.l₀ (sourceGL P η) P.l₀_pos.le,
    prim3Right_end_a P.l₀ P.l (sourceGR P η) P.l₀_lt_l.le]
  have heq1 := congrFun (interfaceMatrix_mulVec_coeffCLM P η) 1
  simp only [interfaceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, rhsCoordCLM, smul_apply, smul_eq_mul, momentFullCLM_apply] at heq1
  have hsplit := integral_full_eq_left_add_right P (fun s ↦ (P.l₀ - s) ^ 2)
    ((continuous_const.sub continuous_id).pow 2) η
  have hflip : ∫ s in P.l₀..P.l, (s - P.l₀) ^ 2 * (sourceGR P η) s =
      ∫ s in P.l₀..P.l, (P.l₀ - s) ^ 2 * (sourceGR P η) s :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hflip]; linarith

private lemma lp2_norm_sq_eq_integral {s : Set ℝ} (f : Lp ℝ 2 (volume.restrict s)) :
    ‖f‖ ^ 2 = ∫ x in s, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [sq]

private lemma norm_wkp4SecondDerivLp_le {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    ‖wkp4SecondDerivLp u‖ ≤ ‖Wkp.iteratedGradient 1 (wkp4Order2 a b u)‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hbound : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖(wkp4SecondDerivLp u : ℝ → ℝ) x‖ ≤
        ‖(Wkp.iteratedGradient 1 (wkp4Order2 a b u) : ℝ → IteratedGradient ℝ 1) x‖ := by
    filter_upwards [wkp4SecondDerivLp_ae u] with x hx
    rw [hx]
    simpa only [ContinuousLinearMap.apply_apply, norm_one, mul_one] using
      (Wkp.iteratedGradient 1 (wkp4Order2 a b u) x).le_opNorm (1 : ℝ)
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hbound)

/-- Deflection component `u ∈ \overset{\circ}{H}^2(0, l)` of `A⁻¹ η`. -/
def undampedBeamInvU : BeamStateSpace P →L[ℝ] BeamDeflection P.l :=
  LinearMap.mkContinuous
    { toFun := fun η ↦
        glueBeamDeflection P (undampedBeamInvUL P η) (undampedBeamInvUR P η)
          (invUL_bc_zero P η) (invUR_bc_l P η) (inv_interface_val P η) (inv_interface_deriv P η)
      map_add' := fun η₁ η₂ ↦ by
        let u₁ := glueBeamDeflection P (undampedBeamInvUL P η₁) (undampedBeamInvUR P η₁)
          (invUL_bc_zero P η₁) (invUR_bc_l P η₁) (inv_interface_val P η₁) (inv_interface_deriv P η₁)
        let u₂ := glueBeamDeflection P (undampedBeamInvUL P η₂) (undampedBeamInvUR P η₂)
          (invUL_bc_zero P η₂) (invUR_bc_l P η₂) (inv_interface_val P η₂) (inv_interface_deriv P η₂)
        change glueBeamDeflection P (undampedBeamInvUL P (η₁ + η₂))
          (undampedBeamInvUR P (η₁ + η₂)) (invUL_bc_zero P _) (invUR_bc_l P _)
          (inv_interface_val P _) (inv_interface_deriv P _) = u₁ + u₂
        apply BeamDeflection.ext; apply Wkp.ext 2; apply Lp.ext
        refine ae_restrict_Ioo_of_split P ?_ ?_
        · have hae12 := glueBeamDeflection_left_ae P (undampedBeamInvUL P (η₁ + η₂))
            (undampedBeamInvUR P (η₁ + η₂)) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hae1 := glueBeamDeflection_left_ae P (undampedBeamInvUL P η₁)
            (undampedBeamInvUR P η₁) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hae2 := glueBeamDeflection_left_ae P (undampedBeamInvUL P η₂)
            (undampedBeamInvUR P η₂) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hadd_u := (BeamDeflection.toWkp_add u₁ u₂ ▸ Wkp.value_add 2 u₁.toWkp u₂.toWkp ▸
            Lp.coeFn_add (Wkp.value 2 u₁.toWkp) (Wkp.value 2 u₂.toWkp)).filter_mono
            (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))
          have hadd_L := (map_add (undampedBeamInvUL P) η₁ η₂ ▸ Wkp.value_add 4
            (undampedBeamInvUL P η₁) (undampedBeamInvUL P η₂) ▸
            Lp.coeFn_add (Wkp.value 4 (undampedBeamInvUL P η₁))
              (Wkp.value 4 (undampedBeamInvUL P η₂)))
          filter_upwards [hae12, hae1, hae2, hadd_u, hadd_L] with x h12 h1 h2 hu hL
          rw [hu, Pi.add_apply, ← h12, hL, Pi.add_apply, h1, h2]
        · have hae12 := glueBeamDeflection_right_ae P (undampedBeamInvUL P (η₁ + η₂))
            (undampedBeamInvUR P (η₁ + η₂)) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hae1 := glueBeamDeflection_right_ae P (undampedBeamInvUL P η₁)
            (undampedBeamInvUR P η₁) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hae2 := glueBeamDeflection_right_ae P (undampedBeamInvUL P η₂)
            (undampedBeamInvUR P η₂) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hadd_u := (BeamDeflection.toWkp_add u₁ u₂ ▸ Wkp.value_add 2 u₁.toWkp u₂.toWkp ▸
            Lp.coeFn_add (Wkp.value 2 u₁.toWkp) (Wkp.value 2 u₂.toWkp)).filter_mono
            (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))
          have hadd_R := (map_add (undampedBeamInvUR P) η₁ η₂ ▸ Wkp.value_add 4
            (undampedBeamInvUR P η₁) (undampedBeamInvUR P η₂) ▸
            Lp.coeFn_add (Wkp.value 4 (undampedBeamInvUR P η₁))
              (Wkp.value 4 (undampedBeamInvUR P η₂)))
          filter_upwards [hae12, hae1, hae2, hadd_u, hadd_R] with x h12 h1 h2 hu hR
          rw [hu, Pi.add_apply, ← h12, hR, Pi.add_apply, h1, h2]
      map_smul' := fun c η ↦ by
        let u₁ := glueBeamDeflection P (undampedBeamInvUL P η) (undampedBeamInvUR P η)
          (invUL_bc_zero P η) (invUR_bc_l P η) (inv_interface_val P η) (inv_interface_deriv P η)
        change glueBeamDeflection P (undampedBeamInvUL P (c • η))
          (undampedBeamInvUR P (c • η)) (invUL_bc_zero P _) (invUR_bc_l P _)
          (inv_interface_val P _) (inv_interface_deriv P _) = c • u₁
        apply BeamDeflection.ext; apply Wkp.ext 2; apply Lp.ext
        refine ae_restrict_Ioo_of_split P ?_ ?_
        · have haec := glueBeamDeflection_left_ae P (undampedBeamInvUL P (c • η))
            (undampedBeamInvUR P (c • η)) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hae1 := glueBeamDeflection_left_ae P (undampedBeamInvUL P η)
            (undampedBeamInvUR P η) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hsmul_u := (BeamDeflection.toWkp_smul c u₁ ▸ Wkp.value_smul 2 c u₁.toWkp ▸
            Lp.coeFn_smul c (Wkp.value 2 u₁.toWkp)).filter_mono
            (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))
          have hsmul_L := (map_smul (undampedBeamInvUL P) c η ▸ Wkp.value_smul 4 c
            (undampedBeamInvUL P η) ▸ Lp.coeFn_smul c (Wkp.value 4 (undampedBeamInvUL P η)))
          filter_upwards [haec, hae1, hsmul_u, hsmul_L] with x hc h1 hu hL
          rw [hu, Pi.smul_apply, ← hc, hL, Pi.smul_apply, h1]
        · have haec := glueBeamDeflection_right_ae P (undampedBeamInvUL P (c • η))
            (undampedBeamInvUR P (c • η)) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hae1 := glueBeamDeflection_right_ae P (undampedBeamInvUL P η)
            (undampedBeamInvUR P η) (invUL_bc_zero P _) (invUR_bc_l P _)
            (inv_interface_val P _) (inv_interface_deriv P _)
          have hsmul_u := (BeamDeflection.toWkp_smul c u₁ ▸ Wkp.value_smul 2 c u₁.toWkp ▸
            Lp.coeFn_smul c (Wkp.value 2 u₁.toWkp)).filter_mono
            (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))
          have hsmul_R := (map_smul (undampedBeamInvUR P) c η ▸ Wkp.value_smul 4 c
            (undampedBeamInvUR P η) ▸ Lp.coeFn_smul c (Wkp.value 4 (undampedBeamInvUR P η)))
          filter_upwards [haec, hae1, hsmul_u, hsmul_R] with x hc h1 hu hR
          rw [hu, Pi.smul_apply, ← hc, hR, Pi.smul_apply, h1] }
    (‖undampedBeamInvUL P‖ + ‖undampedBeamInvUR P‖)
    fun η ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let u := glueBeamDeflection P (undampedBeamInvUL P η) (undampedBeamInvUR P η)
        (invUL_bc_zero P η) (invUR_bc_l P η) (inv_interface_val P η) (inv_interface_deriv P η)
      change ‖u‖ ≤ (‖undampedBeamInvUL P‖ + ‖undampedBeamInvUR P‖) * ‖η‖
      have hsq : ‖u‖ ^ 2 ≤
          ‖wkp4SecondDerivLp (undampedBeamInvUL P η)‖ ^ 2 +
            ‖wkp4SecondDerivLp (undampedBeamInvUR P η)‖ ^ 2 := by
        rw [BeamDeflection.norm_def, lp2_norm_sq_eq_integral, lp2_norm_sq_eq_integral,
          lp2_norm_sq_eq_integral]
        have hint : IntegrableOn (fun x ↦ u.secondDeriv x ^ 2) (Ioo 0 P.l) volume :=
          (Lp.memLp u.secondDeriv).integrable_sq
        have hL_ae := glueBeamDeflection_left_ae P (undampedBeamInvUL P η)
          (undampedBeamInvUR P η) (invUL_bc_zero P η) (invUR_bc_l P η)
          (inv_interface_val P η) (inv_interface_deriv P η)
        have hR_ae := glueBeamDeflection_right_ae P (undampedBeamInvUL P η)
          (undampedBeamInvUR P η) (invUL_bc_zero P η) (invUR_bc_l P η)
          (inv_interface_val P η) (inv_interface_deriv P η)
        have h2L : (wkp4SecondDerivLp (undampedBeamInvUL P η) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo 0 P.l₀)] u.secondDeriv := by
          have hord2 : wkp4Order2 0 P.l₀ (undampedBeamInvUL P η) =
              Wkp.restrictL (beam_sub_left_le P) 2 u.toWkp := by
            apply (Wkp.restrictL_eq_of_value_ae_eq (beam_sub_left_le P) 2 _).symm
            rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
            exact hL_ae.symm
          have hmono : volume.restrict (Ioo 0 P.l₀) ≤ volume.restrict (Ioo 0 P.l) :=
            Measure.restrict_mono (beam_sub_left_le P) (le_rfl : volume ≤ volume)
          filter_upwards [wkp4SecondDerivLp_ae (undampedBeamInvUL P η),
            Wkp.iteratedGradient_restrictL_ae (beam_sub_left_le P) 1 u.toWkp,
            u.secondDeriv_ae.filter_mono (ae_mono hmono)] with x h1 h2 h3
          rw [h1, hord2, h2, h3]
        have h2R : (wkp4SecondDerivLp (undampedBeamInvUR P η) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo P.l₀ P.l)] u.secondDeriv := by
          have hord2 : wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η) =
              Wkp.restrictL (beam_sub_right_le P) 2 u.toWkp := by
            apply (Wkp.restrictL_eq_of_value_ae_eq (beam_sub_right_le P) 2 _).symm
            rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
            exact hR_ae.symm
          have hmono : volume.restrict (Ioo P.l₀ P.l) ≤ volume.restrict (Ioo 0 P.l) :=
            Measure.restrict_mono (beam_sub_right_le P) (le_rfl : volume ≤ volume)
          filter_upwards [wkp4SecondDerivLp_ae (undampedBeamInvUR P η),
            Wkp.iteratedGradient_restrictL_ae (beam_sub_right_le P) 1 u.toWkp,
            u.secondDeriv_ae.filter_mono (ae_mono hmono)] with x h1 h2 h3
          rw [h1, hord2, h2, h3]
        rw [MeasureTheory.integral_congr_ae (h2L.mono fun x hx ↦ by rw [hx]),
          MeasureTheory.integral_congr_ae (h2R.mono fun x hx ↦ by rw [hx])]
        have hi0l : ∫ x in Ioo 0 P.l, u.secondDeriv x ^ 2 =
            ∫ x in (0 : ℝ)..P.l, u.secondDeriv x ^ 2 := by
          rw [intervalIntegral.integral_of_le P.l_pos.le, integral_Ioc_eq_integral_Ioo]
        have hi0l0 : ∫ x in Ioo 0 P.l₀, u.secondDeriv x ^ 2 =
            ∫ x in (0 : ℝ)..P.l₀, u.secondDeriv x ^ 2 := by
          rw [intervalIntegral.integral_of_le P.l₀_pos.le, integral_Ioc_eq_integral_Ioo]
        have hil0l : ∫ x in Ioo P.l₀ P.l, u.secondDeriv x ^ 2 =
            ∫ x in P.l₀..P.l, u.secondDeriv x ^ 2 := by
          rw [intervalIntegral.integral_of_le P.l₀_lt_l.le, integral_Ioc_eq_integral_Ioo]
        rw [hi0l, hi0l0, hil0l]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le).2 hint).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩)))
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le).2 hint).mono_set
            (uIcc_subset_uIcc (Icc_subset_uIcc ⟨P.l₀_pos.le, P.l₀_lt_l.le⟩) right_mem_uIcc))
        rw [← hsplit]
      have hL_le : ‖wkp4SecondDerivLp (undampedBeamInvUL P η)‖ ≤ ‖undampedBeamInvUL P‖ * ‖η‖ := by
        have h1 : ‖wkp4SecondDerivLp (undampedBeamInvUL P η)‖ ≤ ‖undampedBeamInvUL P η‖ := by
          have hg1 := norm_wkp4SecondDerivLp_le (undampedBeamInvUL P η)
          have hlo := Wkp.norm_lowerOrder_le 2 (Wkp.lowerOrder 3 (undampedBeamInvUL P η))
          have hlo3 := Wkp.norm_lowerOrder_le 3 (undampedBeamInvUL P η)
          have hig := Wkp.norm_iteratedGradient_le 1 (wkp4Order2 0 P.l₀ (undampedBeamInvUL P η))
          rw [← wkp4Order2_def] at hlo
          exact hg1.trans (hig.trans (hlo.trans hlo3))
        exact h1.trans ((undampedBeamInvUL P).le_opNorm η)
      have hR_le : ‖wkp4SecondDerivLp (undampedBeamInvUR P η)‖ ≤ ‖undampedBeamInvUR P‖ * ‖η‖ := by
        have h1 : ‖wkp4SecondDerivLp (undampedBeamInvUR P η)‖ ≤ ‖undampedBeamInvUR P η‖ := by
          have hg1 := norm_wkp4SecondDerivLp_le (undampedBeamInvUR P η)
          have hlo := Wkp.norm_lowerOrder_le 2 (Wkp.lowerOrder 3 (undampedBeamInvUR P η))
          have hlo3 := Wkp.norm_lowerOrder_le 3 (undampedBeamInvUR P η)
          have hig := Wkp.norm_iteratedGradient_le 1 (wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η))
          rw [← wkp4Order2_def] at hlo
          exact hg1.trans (hig.trans (hlo.trans hlo3))
        exact h1.trans ((undampedBeamInvUR P).le_opNorm η)
      have hsq2 : ‖u‖ ^ 2 ≤ ((‖undampedBeamInvUL P‖ + ‖undampedBeamInvUR P‖) * ‖η‖) ^ 2 := by
        have ha : 0 ≤ ‖wkp4SecondDerivLp (undampedBeamInvUL P η)‖ := norm_nonneg _
        have hb : 0 ≤ ‖wkp4SecondDerivLp (undampedBeamInvUR P η)‖ := norm_nonneg _
        nlinarith [norm_nonneg η, norm_nonneg (undampedBeamInvUL P),
          norm_nonneg (undampedBeamInvUR P)]
      have hbd_nn : 0 ≤ (‖undampedBeamInvUL P‖ + ‖undampedBeamInvUR P‖) * ‖η‖ :=
        mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg η)
      nlinarith [norm_nonneg u]

/-- On `(0, l₀)`, `undampedBeamInvU P η` agrees a.e. with `undampedBeamInvUL P η`. -/
theorem undampedBeamInvU_left_ae (η : BeamStateSpace P) :
    (Wkp.value 4 (undampedBeamInvUL P η) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      Wkp.value 2 (undampedBeamInvU P η).toWkp :=
  glueBeamDeflection_left_ae P (undampedBeamInvUL P η) (undampedBeamInvUR P η)
    (invUL_bc_zero P η) (invUR_bc_l P η) (inv_interface_val P η) (inv_interface_deriv P η)

/-- On `(l₀, l)`, `undampedBeamInvU P η` agrees a.e. with `undampedBeamInvUR P η`. -/
theorem undampedBeamInvU_right_ae (η : BeamStateSpace P) :
    (Wkp.value 4 (undampedBeamInvUR P η) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      Wkp.value 2 (undampedBeamInvU P η).toWkp :=
  glueBeamDeflection_right_ae P (undampedBeamInvUL P η) (undampedBeamInvUR P η)
    (invUL_bc_zero P η) (invUR_bc_l P η) (inv_interface_val P η) (inv_interface_deriv P η)

/-- Bounded linear inverse `A⁻¹ : X₀ →L[ℝ] X₀` of the undamped beam-shaker operator `A`. -/
def undampedBeamInvCLM : BeamStateSpace P →L[ℝ] BeamStateSpace P :=
  (mkAmbientCLM P (undampedBeamInvU P)
    ((Wkp.valueL 2).comp
      ((BeamDeflection.toWkpL P.l).comp
        ((BeamAmbientSpace.projU P).comp (compatibilitySubmodule P).subtypeL)))
    ((BeamDeflection.evalAt P.l_pos (ptl0Full P)).comp (undampedBeamInvU P))
    ((BeamAmbientSpace.projP P).comp (compatibilitySubmodule P).subtypeL)).codRestrict
    (compatibilitySubmodule P) fun η ↦ by
      rw [mem_compatibilitySubmodule_iff, mkAmbientCLM_apply]
      rfl

theorem undampedBeamInvCLM_apply_u (η : BeamStateSpace P) :
    (undampedBeamInvCLM P η).1.u = undampedBeamInvU P η := by
  change (mkAmbientCLM P _ _ _ _ η).u = _; rw [mkAmbientCLM_apply]

theorem undampedBeamInvCLM_apply_v (η : BeamStateSpace P) :
    (undampedBeamInvCLM P η).1.v = Wkp.value 2 η.1.u.toWkp := by
  change (mkAmbientCLM P _ _ _ _ η).v = _
  simp only [mkAmbientCLM_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.subtype_apply, BeamAmbientSpace.projU_apply]
  rw [Wkp.valueL_apply, BeamDeflection.toWkpL_apply]

theorem undampedBeamInvCLM_apply_p (η : BeamStateSpace P) :
    (undampedBeamInvCLM P η).1.p = (undampedBeamInvU P η).evalAt P.l_pos (ptl0Full P) := by
  change (mkAmbientCLM P _ _ _ _ η).p = _; rw [mkAmbientCLM_apply]; rfl

theorem undampedBeamInvCLM_apply_q (η : BeamStateSpace P) :
    (undampedBeamInvCLM P η).1.q = η.1.p := by
  change (mkAmbientCLM P _ _ _ _ η).q = _
  simp [mkAmbientCLM_apply, BeamAmbientSpace.projP_apply]

/-- Every vector `A⁻¹ η` lies in the operator domain `beamDomain P = D(A) = D(\tilde{A})`. -/
theorem undampedBeamInvCLM_mem_domain (η : BeamStateSpace P) :
    undampedBeamInvCLM P η ∈ beamDomain P := by
  rw [mem_beamDomain_iff, isInBeamDomain_iff]
  refine ⟨⟨undampedBeamInvUL P η, ?_, ?_, undampedBeamInvUR P η, ?_, ?_, ?_⟩, ⟨η.1.u, ?_, ?_⟩⟩
  · rw [undampedBeamInvCLM_apply_u]
    exact glueBeamDeflection_left_ae P _ _ _ _ _ _
  · rw [invUL_secondRep_eval, pt0L_val]; simp
  · rw [undampedBeamInvCLM_apply_u]
    exact glueBeamDeflection_right_ae P _ _ _ _ _ _
  · rw [invUR_secondRep_eval, ptlR_val]; simp
  · rw [invUL_secondRep_eval, invUR_secondRep_eval]
    change coeffCLM P 1 η * (6 * P.l₀) + prim2Left 0 P.l₀ (sourceGL P η) P.l₀ =
      coeffCLM P 3 η * (6 * (P.l₀ - P.l)) + prim2Right P.l₀ P.l (sourceGR P η) P.l₀
    rw [prim2Left_end_b 0 P.l₀ (sourceGL P η) P.l₀_pos.le,
      prim2Right_end_a P.l₀ P.l (sourceGR P η) P.l₀_lt_l.le]
    have heq2 := congrFun (interfaceMatrix_mulVec_coeffCLM P η) 2
    simp only [interfaceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, rhsCoordCLM, smul_apply, smul_eq_mul, momentFullCLM_apply] at heq2
    have hsplit := integral_full_eq_left_add_right P (fun s ↦ P.l₀ - s)
      (continuous_const.sub continuous_id) η
    have hflip : ∫ s in P.l₀..P.l, (s - P.l₀) * (sourceGR P η) s =
        -(∫ s in P.l₀..P.l, (P.l₀ - s) * (sourceGR P η) s) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hflip]; linarith
  · rw [undampedBeamInvCLM_apply_v]
  · rw [undampedBeamInvCLM_apply_q]
    exact (mem_compatibilitySubmodule_iff P η.1).mp η.2

private lemma invUL_fourthDeriv (η : BeamStateSpace P) :
    wkp4FourthDeriv (undampedBeamInvUL P η) = sourceGL P η := by
  dsimp only [undampedBeamInvUL]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [wkp4FourthDeriv_add, wkp4FourthDeriv_add, wkp4FourthDeriv_smul, wkp4FourthDeriv_smul,
    ContinuousLinearMap.comp_apply, prim4Wkp4LeftL_apply, prim4Wkp4Left_fourthDeriv]
  apply Lp.ext
  have hadd1 := Lp.coeFn_add
    (coeffCLM P 0 η • wkp4FourthDeriv (basisU1L P) +
      coeffCLM P 1 η • wkp4FourthDeriv (basisU2L P)) (sourceGL P η)
  have hadd2 := Lp.coeFn_add
    (coeffCLM P 0 η • wkp4FourthDeriv (basisU1L P))
    (coeffCLM P 1 η • wkp4FourthDeriv (basisU2L P))
  have hsm1 := Lp.coeFn_smul (coeffCLM P 0 η) (wkp4FourthDeriv (basisU1L P))
  have hsm2 := Lp.coeFn_smul (coeffCLM P 1 η) (wkp4FourthDeriv (basisU2L P))
  filter_upwards [hadd1, hadd2, hsm1, hsm2,
    polyWkp4_fourthDeriv_ae 0 P.l₀ P.l₀_pos (fun x ↦ x) contDiff_id,
    polyWkp4_fourthDeriv_ae 0 P.l₀ P.l₀_pos (fun x ↦ x ^ 3) (contDiff_id.pow 3)]
    with x ha1 ha2 hs1 hs2 hp1 hp3
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul,
    hs2, Pi.smul_apply, smul_eq_mul]
  change coeffCLM P 0 η * wkp4FourthDeriv (polyWkp4 0 P.l₀ P.l₀_pos (fun x ↦ x) contDiff_id) x +
    coeffCLM P 1 η * wkp4FourthDeriv (polyWkp4 0 P.l₀ P.l₀_pos (fun x ↦ x ^ 3)
      (contDiff_id.pow 3)) x + sourceGL P η x = sourceGL P η x
  rw [hp1, hp3, iteratedDeriv4_x_eq, iteratedDeriv4_x_pow3_eq]
  ring

private lemma invUR_fourthDeriv (η : BeamStateSpace P) :
    wkp4FourthDeriv (undampedBeamInvUR P η) = sourceGR P η := by
  dsimp only [undampedBeamInvUR]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  rw [wkp4FourthDeriv_add, wkp4FourthDeriv_add, wkp4FourthDeriv_smul, wkp4FourthDeriv_smul,
    ContinuousLinearMap.comp_apply, prim4Wkp4RightL_apply, prim4Wkp4Right_fourthDeriv]
  apply Lp.ext
  have hadd1 := Lp.coeFn_add
    (coeffCLM P 2 η • wkp4FourthDeriv (basisU3R P) +
      coeffCLM P 3 η • wkp4FourthDeriv (basisU4R P)) (sourceGR P η)
  have hadd2 := Lp.coeFn_add
    (coeffCLM P 2 η • wkp4FourthDeriv (basisU3R P))
    (coeffCLM P 3 η • wkp4FourthDeriv (basisU4R P))
  have hsm1 := Lp.coeFn_smul (coeffCLM P 2 η) (wkp4FourthDeriv (basisU3R P))
  have hsm2 := Lp.coeFn_smul (coeffCLM P 3 η) (wkp4FourthDeriv (basisU4R P))
  filter_upwards [hadd1, hadd2, hsm1, hsm2,
    polyWkp4_fourthDeriv_ae P.l₀ P.l P.l₀_lt_l (fun x ↦ x - P.l) (contDiff_id.sub contDiff_const),
    polyWkp4_fourthDeriv_ae P.l₀ P.l P.l₀_lt_l (fun x ↦ (x - P.l) ^ 3)
      ((contDiff_id.sub contDiff_const).pow 3)]
    with x ha1 ha2 hs1 hs2 hp1 hp3
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul,
    hs2, Pi.smul_apply, smul_eq_mul]
  change coeffCLM P 2 η * wkp4FourthDeriv (polyWkp4 P.l₀ P.l P.l₀_lt_l (fun x ↦ x - P.l)
      (contDiff_id.sub contDiff_const)) x +
    coeffCLM P 3 η * wkp4FourthDeriv (polyWkp4 P.l₀ P.l P.l₀_lt_l (fun x ↦ (x - P.l) ^ 3)
      ((contDiff_id.sub contDiff_const).pow 3)) x + sourceGR P η x = sourceGR P η x
  rw [hp1, hp3, iteratedDeriv4_x_sub_eq, iteratedDeriv4_x_sub_pow3_eq]
  ring

private lemma inv_sourceGL_ae (η : BeamStateSpace P) :
    (sourceGL P η : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      fun x ↦ -(P.rho / (P.E * P.I)) * η.1.v x := by
  dsimp only [sourceGL]
  have hmono : volume.restrict (Ioo 0 P.l₀) ≤ volume.restrict (Ioo 0 P.l) :=
    Measure.restrict_mono (beam_sub_left_le P) (le_rfl : volume ≤ volume)
  filter_upwards [lpRestrictCLM_ae (Ioo_subset_Ioo_right P.l₀_lt_l.le) (sourceG P η),
    (Lp.coeFn_smul (-(P.rho / (P.E * P.I))) η.1.v).filter_mono (ae_mono hmono)] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1]
  dsimp only [sourceG]
  rw [smul_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply, BeamAmbientSpace.projV_apply, h2]; rfl

private lemma inv_sourceGR_ae (η : BeamStateSpace P) :
    (sourceGR P η : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      fun x ↦ -(P.rho / (P.E * P.I)) * η.1.v x := by
  dsimp only [sourceGR]
  have hmono : volume.restrict (Ioo P.l₀ P.l) ≤ volume.restrict (Ioo 0 P.l) :=
    Measure.restrict_mono (beam_sub_right_le P) (le_rfl : volume ≤ volume)
  filter_upwards [lpRestrictCLM_ae (Ioo_subset_Ioo_left P.l₀_pos.le) (sourceG P η),
    (Lp.coeFn_smul (-(P.rho / (P.E * P.I))) η.1.v).filter_mono (ae_mono hmono)] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1]
  dsimp only [sourceG]
  rw [smul_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply, BeamAmbientSpace.projV_apply, h2]; rfl

/-- Right-inverse property `A (A⁻¹ η) = η` for all `η ∈ X₀`. -/
theorem undampedBeamOp_undampedBeamInvCLM (η : BeamStateSpace P) :
    undampedBeamOp P ⟨undampedBeamInvCLM P η,
      (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P η⟩ = η := by
  apply Subtype.ext
  apply BeamAmbientSpace.ext
  · rw [undampedBeamOp_apply]
    have hmem := mem_beamDomain_of_undamped P ⟨undampedBeamInvCLM P η,
      (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P η⟩
    exact beamDomainVH_eq P hmem (undampedBeamInvCLM_apply_v P η).symm
  · rw [undampedBeamOp_apply]
    have hmem := mem_beamDomain_of_undamped P ⟨undampedBeamInvCLM P η,
      (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P η⟩
    change beamUndampedAccel P hmem = η.1.v
    apply Lp.ext
    refine ae_restrict_Ioo_of_split P ?_ ?_
    · have h4L : wkp4FourthDeriv (beamDomainUL P hmem) = sourceGL P η := by
        rw [beamDomainUL_eq P hmem (by
          rw [undampedBeamInvCLM_apply_u]; exact glueBeamDeflection_left_ae P _ _ _ _ _ _)]
        exact invUL_fourthDeriv P η
      have h4L_ae : (wkp4FourthDeriv (beamDomainUL P hmem) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 P.l₀)] (sourceGL P η : ℝ → ℝ) := by rw [h4L]
      filter_upwards [beamUndampedAccel_ae_left P hmem, h4L_ae, inv_sourceGL_ae P η]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      have hE : P.E ≠ 0 := P.E_pos.ne'
      have hI : P.I ≠ 0 := P.I_pos.ne'
      have hrho : P.rho ≠ 0 := P.rho_pos.ne'
      field_simp [hE, hI, hrho]
    · have h4R : wkp4FourthDeriv (beamDomainUR P hmem) = sourceGR P η := by
        rw [beamDomainUR_eq P hmem (by
          rw [undampedBeamInvCLM_apply_u]; exact glueBeamDeflection_right_ae P _ _ _ _ _ _)]
        exact invUR_fourthDeriv P η
      have h4R_ae : (wkp4FourthDeriv (beamDomainUR P hmem) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo P.l₀ P.l)] (sourceGR P η : ℝ → ℝ) := by rw [h4R]
      filter_upwards [beamUndampedAccel_ae_right P hmem, h4R_ae, inv_sourceGR_ae P η]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      have hE : P.E ≠ 0 := P.E_pos.ne'
      have hI : P.I ≠ 0 := P.I_pos.ne'
      have hrho : P.rho ≠ 0 := P.rho_pos.ne'
      field_simp [hE, hI, hrho]
  · rw [undampedBeamOp_apply, undampedBeamInvCLM_apply_q]
  · rw [undampedBeamOp_apply]
    have hmem := mem_beamDomain_of_undamped P ⟨undampedBeamInvCLM P η,
      (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P η⟩
    change (1 / P.m) * (beamJump P hmem - P.kappa * (undampedBeamInvCLM P η).1.p) = η.1.q
    have hul : beamDomainUL P hmem = undampedBeamInvUL P η :=
      beamDomainUL_eq P hmem (by
        rw [undampedBeamInvCLM_apply_u]
        exact glueBeamDeflection_left_ae P _ _ _ _ _ _)
    have hur : beamDomainUR P hmem = undampedBeamInvUR P η :=
      beamDomainUR_eq P hmem (by
        rw [undampedBeamInvCLM_apply_u]
        exact glueBeamDeflection_right_ae P _ _ _ _ _ _)
    have hp_val : (undampedBeamInvCLM P η).1.p =
        coeffCLM P 0 η * P.l₀ + coeffCLM P 1 η * P.l₀ ^ 3 +
          prim4Left 0 P.l₀ (sourceGL P η) P.l₀ := by
      have hpt : (⟨(ptl0L P).1, le_rfl.trans (ptl0L P).2.1, (ptl0L P).2.2.trans P.l₀_lt_l.le⟩ :
          Icc 0 P.l) = ptl0Full P := Subtype.ext rfl
      rw [undampedBeamInvCLM_apply_p, BeamDeflection.evalAt_apply, ← hpt,
        ← intervalRepresentativeL_restrictL_eq P P.l₀_pos le_rfl P.l₀_lt_l.le
          (undampedBeamInvU P η) (ptl0L P)]
      let w1 : W1p volume (beamInterval P.l) 2 := Wkp.lowerOrder 1 (undampedBeamInvU P η).toWkp
      have hrest : W1p.restrictL (beam_sub_left_le P) w1 =
          Wkp.lowerOrder 1 (wkp4Order2 0 P.l₀ (undampedBeamInvUL P η)) := by
        apply W1p.ext_value
        apply Lp.ext
        filter_upwards [W1p.value_restrictL_ae (beam_sub_left_le P) w1,
          (glueBeamDeflection_left_ae P (undampedBeamInvUL P η)
            (undampedBeamInvUR P η) (invUL_bc_zero P η) (invUR_bc_l P η)
            (inv_interface_val P η) (inv_interface_deriv P η)).symm] with x h1 h2
        rw [h1]
        dsimp only [w1]
        rw [Wkp.value_lowerOrder_one, Wkp.value_lowerOrder_one,
          wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
        exact h2
      rw [hrest, invUL_rep_eval]; rfl
    rw [beamJump_def, hul, hur, invUL_thirdRep_eval, invUR_thirdRep_eval, hp_val]
    simp only [ptl0L_val, ptl0R_val]
    rw [prim1Left_end_b, prim1Right_end_a, prim4Left_end_b 0 P.l₀ (sourceGL P η) P.l₀_pos.le]
    have heq3 := congrFun (interfaceMatrix_mulVec_coeffCLM P η) 3
    simp only [interfaceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, rhsCoordCLM, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
      BeamAmbientSpace.projQ_apply, smul_eq_mul, momentFullCLM_apply,
      momentLeftCLM_apply, one_mul] at heq3
    have hsplit := integral_full_eq_left_add_right P (fun _ ↦ 1) continuous_const η
    simp only [one_mul] at hsplit
    have hm0 : P.m ≠ 0 := P.m_pos.ne'
    have hbal : P.E * P.I * ((coeffCLM P 1 η * 6 + ∫ s in (0 : ℝ)..P.l₀, (sourceGL P η) s) -
        (coeffCLM P 3 η * 6 + -∫ s in P.l₀..P.l, (sourceGR P η) s)) -
        P.kappa * (coeffCLM P 0 η * P.l₀ + coeffCLM P 1 η * P.l₀ ^ 3 +
          1 / 6 * ∫ s in (0 : ℝ)..P.l₀, (P.l₀ - s) ^ 3 * (sourceGL P η) s) = P.m * η.1.q := by
      linear_combination heq3 - (P.E * P.I) * hsplit
    rw [hbal]; field_simp [hm0]

/-- Left-inverse property `A⁻¹ (A ξ) = ξ` for all `ξ ∈ D(A)`. -/
theorem undampedBeamInvCLM_undampedBeamOp (ξ : (undampedBeamOp P).domain) :
    undampedBeamInvCLM P (undampedBeamOp P ξ) = (ξ : BeamStateSpace P) := by
  have hright := undampedBeamOp_undampedBeamInvCLM P (undampedBeamOp P ξ)
  exact congrArg Subtype.val (undampedBeamOp_injective P hright)

/-- `undampedBeamOp P : D(A) → X₀` is bijective. -/
theorem undampedBeamOp_bijective : Function.Bijective (undampedBeamOp P) :=
  ⟨undampedBeamOp_injective P, fun η ↦ ⟨⟨undampedBeamInvCLM P η,
    (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P η⟩,
    undampedBeamOp_undampedBeamInvCLM P η⟩⟩

/-- The graph of `undampedBeamOp P` is closed in `X₀ × X₀`. -/
theorem isClosed_graph_undampedBeamOp :
    IsClosed {p : BeamStateSpace P × BeamStateSpace P |
      ∃ h : p.1 ∈ (undampedBeamOp P).domain, undampedBeamOp P ⟨p.1, h⟩ = p.2} := by
  have heq : {p : BeamStateSpace P × BeamStateSpace P |
      ∃ h : p.1 ∈ (undampedBeamOp P).domain, undampedBeamOp P ⟨p.1, h⟩ = p.2} =
      {p : BeamStateSpace P × BeamStateSpace P | undampedBeamInvCLM P p.2 = p.1} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxy⟩
      rw [← hxy]
      exact undampedBeamInvCLM_undampedBeamOp P ⟨x, hx⟩
    · intro hxy
      refine ⟨(undampedBeamOp_domain P).symm ▸ hxy ▸ undampedBeamInvCLM_mem_domain P y, ?_⟩
      have h := undampedBeamOp_undampedBeamInvCLM P y
      have hdom : (⟨x, (undampedBeamOp_domain P).symm ▸ hxy ▸ undampedBeamInvCLM_mem_domain P y⟩ :
          (undampedBeamOp P).domain) =
          ⟨undampedBeamInvCLM P y, (undampedBeamOp_domain P).symm ▸
            undampedBeamInvCLM_mem_domain P y⟩ := Subtype.ext hxy.symm
      rw [hdom]; exact h
  rw [heq]
  exact isClosed_eq ((undampedBeamInvCLM P).continuous.comp continuous_snd) continuous_fst

end InverseOperators

end

end Papers.arxiv_2105_08439

end

