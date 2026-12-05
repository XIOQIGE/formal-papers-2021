module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12590.Preliminaries

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Poincaré Inequalities, Antiderivative Operator, and Small-`l` Energy Coercivity

This module formalizes the 1D Poincaré inequalities (`main.tex:421-424`), the spatial
antiderivative operator `primH1 : SpaceL2 L →L[ℝ] SpaceH1 L`, and uniform small-`l` energy
coercivity for the viscoelastic Bresse system (`arXiv:2102.12590v1`, Sections 2–5).
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-! ### 1. Poincaré Inequalities on `H¹_0(0, L)` and `H¹_*(0, L)` -/

/-- Explicit Poincaré constant `c₀ = L²` on `(0, L)` (`main.tex:423`). -/
def poincareConst (L : ℝ) : ℝ := L ^ 2

lemma poincareConst_def (L : ℝ) : poincareConst L = L ^ 2 := by rfl

/-- Positivity `0 < poincareConst L` for `L > 0`. -/
theorem poincareConst_pos {L : ℝ} (hL : 0 < L) : 0 < poincareConst L := sq_pos_of_pos hL

/-- Linear Dirichlet Poincaré bound `‖v‖_{L²} ≤ L ‖v_x‖_{L²}` for `v ∈ H¹_0(0, L)`. -/
theorem norm_h1ValL_le_mul_h1DerivL_of_mem_dirichletH1 {L : ℝ} (hL : 0 < L)
    {v : SpaceH1 L} (hv : v ∈ DirichletH1 L) :
    ‖h1ValL L v‖ ≤ L * ‖h1DerivL L v‖ := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  have hae := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule
    (mem_dirichletH1_iff.mp hv)
  have hint := (Lp.memLp (TauCeti.W1p.gradient v)).integrable one_le_two
  have he : eLpNorm (TauCeti.W1p.value v : ℝ → ℝ) 2 (volume.restrict (Ioo 0 L)) ≤
      ENNReal.ofReal L *
        eLpNorm (TauCeti.W1p.gradient v : ℝ → ℝ) 2 (volume.restrict (Ioo 0 L)) := by
    rw [eLpNorm_congr_ae hae]
    simpa only [sub_zero] using TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2)
      one_le_two hint (left_mem_Icc.mpr hL.le)
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le] at htr
  simpa only [h1ValL_apply, h1DerivL_apply, Lp.norm_def, Opens.coe_mk] using htr

/-- **Dirichlet Poincaré Inequality**: `‖v‖_{L²}² ≤ L² ‖v_x‖_{L²}²` for `v ∈ H¹_0(0, L)`. -/
theorem norm_h1ValL_sq_le_poincare_dirichlet {L : ℝ} (hL : 0 < L)
    {v : SpaceH1 L} (hv : v ∈ DirichletH1 L) :
    ‖h1ValL L v‖ ^ 2 ≤ poincareConst L * ‖h1DerivL L v‖ ^ 2 := by
  simpa only [poincareConst_def, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_h1ValL_le_mul_h1DerivL_of_mem_dirichletH1 hL hv) 2

private lemma abs_intervalIntegral_le_setIntegral_Ioo {L : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 L) volume) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    |∫ r in a..b, f r| ≤ ∫ r in Ioo 0 L, ‖f r‖ := by
  have hsub : ∀ {u v : ℝ}, u ∈ Icc 0 L → v ∈ Icc 0 L → u ≤ v →
      |∫ r in u..v, f r| ≤ ∫ r in Ioo 0 L, ‖f r‖ := fun hu hv huv ↦ by
    rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
    exact (norm_integral_le_integral_norm f).trans
      (setIntegral_mono_set hf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall (Ioo_subset_Ioo hu.1 hv.2)))
  rcases le_total a b with hab | hba
  · exact hsub ha hb hab
  · rw [intervalIntegral.integral_symm b a, abs_neg]; exact hsub hb ha hba

/-- **Mean-Zero Poincaré Inequality** (`main.tex:423`):
`‖v‖_{L²}² ≤ L² ‖v_x‖_{L²}²` for `v ∈ H¹_*(0, L)`. -/
theorem norm_h1ValL_sq_le_poincare_meanZero {L : ℝ} (hL : 0 < L)
    {v : SpaceH1 L} (hv : v ∈ MeanZeroH1 L) :
    ‖h1ValL L v‖ ^ 2 ≤ poincareConst L * ‖h1DerivL L v‖ ^ 2 := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  let v_rep : C(Icc 0 L, ℝ) := TauCeti.W1p.intervalRepresentativeL hL v
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL v
  have hmean0 : ∫ y in (0 : ℝ)..L, v_rep (projIcc 0 L hL.le y) = 0 := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
      ← integral_congr_ae hae, ← h1ValL_apply]
    exact mem_meanZeroL2_iff.mp (mem_meanZeroH1_iff.mp hv)
  have hint_g : IntegrableOn (TauCeti.W1p.gradient v : ℝ → ℝ) (Ioo 0 L) volume :=
    (Lp.memLp (TauCeti.W1p.gradient v)).integrable one_le_two
  have hL1_le : ∫ r in Ioo 0 L, ‖(TauCeti.W1p.gradient v : ℝ → ℝ) r‖ ≤
      Real.sqrt L * ‖h1DerivL L v‖ := by
    have hcs := MeasureTheory.Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient v)
    simp only [Opens.coe_mk, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcs
    have hpow : (ENNReal.ofReal L ^ (1 / 2 : ℝ)).toReal = Real.sqrt L := by
      rw [ENNReal.ofReal_rpow_of_nonneg hL.le (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le _), Real.sqrt_eq_rpow]
    rw [h1DerivL_apply]; rwa [hpow] at hcs
  have hsup : ∀ x : Icc 0 L, |v_rep x| ≤ Real.sqrt L * ‖h1DerivL L v‖ := fun x ↦ by
    have hrc : ContinuousOn (fun y ↦ v_rep (projIcc 0 L hL.le y)) (Icc 0 L) :=
      (v_rep.continuous.comp continuous_projIcc).continuousOn
    have hid : L * v_rep x = ∫ y in (0 : ℝ)..L, (v_rep x - v_rep (projIcc 0 L hL.le y)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hrc.intervalIntegrable_of_Icc hL.le), hmean0, sub_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    have hsub_int : IntervalIntegrable (fun y ↦ v_rep x - v_rep (projIcc 0 L hL.le y))
        volume 0 L := (continuousOn_const.sub hrc).intervalIntegrable_of_Icc hL.le
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ Real.sqrt L * ‖h1DerivL L v‖)
        volume 0 L := intervalIntegrable_const
    have habs : |L * v_rep x| ≤ L * (Real.sqrt L * ‖h1DerivL L v‖) := by
      rw [hid, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hL.le).trans
        ((intervalIntegral.integral_mono_on hL.le hsub_int.norm hconst_int
          fun y hy ↦ ?_).trans_eq ?_)
      · have hdiff : v_rep x - v_rep (projIcc 0 L hL.le y) =
            ∫ r in y..x.val, TauCeti.W1p.gradient v r := by
          rw [projIcc_of_mem hL.le hy]
          exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hL v ⟨y, hy⟩ x).symm
        rw [Real.norm_eq_abs, hdiff]
        exact (abs_intervalIntegral_le_setIntegral_Ioo hint_g hy x.2).trans hL1_le
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [abs_mul, abs_of_pos hL] at habs; exact le_of_mul_le_mul_left habs hL
  have hval_sq : ‖h1ValL L v‖ ^ 2 = ∫ x in Ioo (0 : ℝ) L, (v_rep (projIcc 0 L hL.le x)) ^ 2 := by
    rw [h1ValL_apply, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact integral_congr_ae (hae.mono fun x hx ↦ congrArg (fun z ↦ z ^ 2) hx)
  rw [hval_sq, poincareConst_def]
  have hsq_int : IntegrableOn (fun x ↦ (v_rep (projIcc 0 L hL.le x)) ^ 2) (Ioo 0 L) volume := by
    have hi : IntervalIntegrable (fun x ↦ (v_rep (projIcc 0 L hL.le x)) ^ 2) volume 0 L :=
      (((v_rep.continuous.comp (continuous_projIcc (a := 0) (b := L) (h := hL.le))).pow 2
        ).continuousOn).intervalIntegrable_of_Icc (μ := volume) hL.le
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hi).mono_set Ioo_subset_Ioc_self
  refine (setIntegral_mono_on hsq_int
    (integrableOn_const (C := L * ‖h1DerivL L v‖ ^ 2) (hs := by simp)) measurableSet_Ioo
    fun x _ ↦ ?_).trans_eq ?_
  · have h := pow_le_pow_left₀ (abs_nonneg _) (hsup (projIcc 0 L hL.le x)) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hL.le] at h
  · rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le,
      smul_eq_mul]; ring

/-- Linear Mean-Zero Poincaré bound `‖v‖_{L²} ≤ L ‖v_x‖_{L²}` for `v ∈ H¹_*(0, L)`. -/
theorem norm_h1ValL_le_mul_h1DerivL_of_mem_meanZeroH1 {L : ℝ} (hL : 0 < L)
    {v : SpaceH1 L} (hv : v ∈ MeanZeroH1 L) :
    ‖h1ValL L v‖ ≤ L * ‖h1DerivL L v‖ := by
  have hsq := norm_h1ValL_sq_le_poincare_meanZero hL hv
  rw [poincareConst_def, ← mul_pow] at hsq
  nlinarith [norm_nonneg (h1ValL L v), mul_nonneg hL.le (norm_nonneg (h1DerivL L v))]

/-- Existential form of the Mean-Zero Poincaré Inequality (`main.tex:423`). -/
theorem exists_poincare_meanZeroH1 {L : ℝ} (hL : 0 < L) :
    ∃ c₀ > 0, ∀ v ∈ MeanZeroH1 L, ‖h1ValL L v‖ ^ 2 ≤ c₀ * ‖h1DerivL L v‖ ^ 2 :=
  ⟨poincareConst L, poincareConst_pos hL, fun _ hv ↦ norm_h1ValL_sq_le_poincare_meanZero hL hv⟩

/-! ### 2. Spatial Antiderivative Operator `primH1 : SpaceL2 L →L[ℝ] SpaceH1 L` -/

private lemma memLp_primitive_of_spaceL2 {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    MemLp (fun x ↦ ∫ y in (0 : ℝ)..x, (f : ℝ → ℝ) y) 2 (volume.restrict (Ioo (0 : ℝ) L)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  exact lt_of_le_of_lt (TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2)
    one_le_two ((Lp.memLp f).integrable one_le_two) (left_mem_Icc.mpr hL.le))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))

private lemma norm_toLp_primitive_le {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    ‖(memLp_primitive_of_spaceL2 hL f).toLp (fun x ↦ ∫ y in (0 : ℝ)..x, (f : ℝ → ℝ) y)‖ ≤
      L * ‖f‖ := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  have hmem := memLp_primitive_of_spaceL2 hL f
  have he : eLpNorm (hmem.toLp (fun x ↦ ∫ y in (0 : ℝ)..x, (f : ℝ → ℝ) y) : ℝ → ℝ) 2
      (volume.restrict (Ioo (0 : ℝ) L)) ≤
      ENNReal.ofReal L * eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L)) := by
    rw [eLpNorm_congr_ae hmem.coeFn_toLp]
    simpa only [sub_zero] using TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2)
      one_le_two ((Lp.memLp f).integrable one_le_two) (left_mem_Icc.mpr hL.le)
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le] at htr
  simpa only [Lp.norm_def] using htr

/-- Continuous `L²(0, L) →L[ℝ] L²(0, L)` spatial antiderivative `f ↦ (x ↦ ∫_0^x f(y) dy)`. -/
noncomputable def primL2 {L : ℝ} (hL : 0 < L) : SpaceL2 L →L[ℝ] SpaceL2 L :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_primitive_of_spaceL2 hL f).toLp
        (fun x ↦ ∫ y in (0 : ℝ)..x, (f : ℝ → ℝ) y)
      map_add' := fun f g ↦ by
        let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
          Real.isFiniteMeasure_restrict_Ioo 0 L
        have hfi : IntegrableOn (f : ℝ → ℝ) (Ioo 0 L) volume := (Lp.memLp f).integrable one_le_two
        have hgi : IntegrableOn (g : ℝ → ℝ) (Ioo 0 L) volume := (Lp.memLp g).integrable one_le_two
        apply Lp.ext
        filter_upwards [(memLp_primitive_of_spaceL2 hL (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_primitive_of_spaceL2 hL f).toLp _)
            ((memLp_primitive_of_spaceL2 hL g).toLp _),
          (memLp_primitive_of_spaceL2 hL f).coeFn_toLp,
          (memLp_primitive_of_spaceL2 hL g).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hfg hadd hf hg hx
        have hae_x : ((f + g : SpaceL2 L) : ℝ → ℝ) =ᵐ[volume.restrict (uIoc 0 x)]
            fun y ↦ (f : ℝ → ℝ) y + (g : ℝ → ℝ) y := by
          rw [uIoc_of_le hx.1.le, ← restrict_Ioo_eq_restrict_Ioc]
          exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)
            (Lp.coeFn_add f g)
        rw [hfg, hadd, Pi.add_apply, hf, hg, intervalIntegral.integral_congr_ae_restrict hae_x,
          intervalIntegral.integral_add
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr
              (hfi.mono_set (Ioo_subset_Ioo_right hx.2.le)))
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr
              (hgi.mono_set (Ioo_subset_Ioo_right hx.2.le)))]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_primitive_of_spaceL2 hL (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_primitive_of_spaceL2 hL f).toLp _),
          (memLp_primitive_of_spaceL2 hL f).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hcf hsmul hf hx
        have hae_x : ((c • f : SpaceL2 L) : ℝ → ℝ) =ᵐ[volume.restrict (uIoc 0 x)]
            fun y ↦ c * (f : ℝ → ℝ) y := by
          rw [uIoc_of_le hx.1.le, ← restrict_Ioo_eq_restrict_Ioc]
          exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)
            (Lp.coeFn_smul c f)
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf,
          intervalIntegral.integral_congr_ae_restrict hae_x, intervalIntegral.integral_const_mul] }
    L (fun f ↦ norm_toLp_primitive_le hL f)

lemma primL2_coeFn_ae {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    (primL2 hL f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ ∫ y in (0 : ℝ)..x, (f : ℝ → ℝ) y :=
  (memLp_primitive_of_spaceL2 hL f).coeFn_toLp

private lemma hasWeakFDerivOn_primL2 {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    TauCeti.HasWeakFDerivOn volume (intervalOpens L) (primL2 hL f) (fun x ↦ innerSL ℝ (f x)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  have hw1 := (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
    ((Lp.memLp f).integrable one_le_two)).congr_ae (primL2_coeFn_ae hL f).symm
  rw [TauCeti.hasWeakFDerivOn_iff]; intro v
  have hv := hw1.smul_direction v; rw [smul_eq_mul, mul_one] at hv
  exact hv.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by
    simp [Pi.smul_apply, innerSL_apply_apply, RCLike.inner_apply])

private noncomputable def primH1Raw {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) : SpaceH1 L :=
  TauCeti.W1p.mk (primL2 hL f) f (hasWeakFDerivOn_primL2 hL f)

private lemma value_primH1Raw {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    TauCeti.W1p.value (primH1Raw hL f) = primL2 hL f := TauCeti.W1p.value_mk _ _ _

private lemma gradient_primH1Raw {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    TauCeti.W1p.gradient (primH1Raw hL f) = f := TauCeti.W1p.gradient_mk _ _ _

/-- Continuous `L²(0, L) →L[ℝ] H¹(0, L)` spatial antiderivative `f ↦ (x ↦ ∫_0^x f(y) dy)`. -/
noncomputable def primH1 {L : ℝ} (hL : 0 < L) : SpaceL2 L →L[ℝ] SpaceH1 L :=
  LinearMap.mkContinuous
    { toFun := primH1Raw hL
      map_add' := fun f g ↦ by
        apply TauCeti.W1p.ext_value
        rw [← TauCeti.W1p.valueL_apply (primH1Raw hL f + primH1Raw hL g), map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_primH1Raw, value_primH1Raw,
          value_primH1Raw, map_add]
      map_smul' := fun c f ↦ by
        apply TauCeti.W1p.ext_value
        rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply (c • primH1Raw hL f), map_smul,
          TauCeti.W1p.valueL_apply, value_primH1Raw, value_primH1Raw, map_smul] }
    (L + 1)
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hn : ‖primL2 hL f‖ ≤ L * ‖f‖ := by
        rw [primL2, LinearMap.mkContinuous_apply]; exact norm_toLp_primitive_le hL f
      have h1 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (primH1Raw hL f)
      rw [value_primH1Raw, gradient_primH1Raw] at h1; linarith)

/-- `h1ValL L (primH1 hL f)` equals `primL2 hL f`. -/
@[simp]
theorem h1ValL_primH1 {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    h1ValL L (primH1 hL f) = primL2 hL f := by
  rw [h1ValL_apply, primH1, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    value_primH1Raw]

/-- Weak derivative of `primH1 hL f` is `f`. -/
@[simp]
theorem h1DerivL_primH1 {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    h1DerivL L (primH1 hL f) = f := by
  rw [h1DerivL_apply, primH1, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    gradient_primH1Raw]

/-- Continuous representative of `primH1 hL f` on `[0, L]` is `t ↦ ∫_0^t f(y) dy`. -/
theorem intervalRepresentativeL_primH1_apply {L : ℝ} (hL : 0 < L) (f : SpaceL2 L)
    (t : Icc (0 : ℝ) L) :
    TauCeti.W1p.intervalRepresentativeL hL (primH1 hL f) t =
      ∫ y in (0 : ℝ)..t.val, (f : ℝ → ℝ) y := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  have hcont := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((Lp.memLp f).integrable one_le_two) (left_mem_Icc.mpr hL.le)
  let w : C(Icc 0 L, ℝ) := ⟨fun s ↦ ∫ y in (0 : ℝ)..s.val, (f : ℝ → ℝ) y,
    continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have heq : TauCeti.W1p.intervalRepresentativeL hL (primH1 hL f) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, ← h1ValL_apply, h1ValL_primH1]
    filter_upwards [primL2_coeFn_ae hL f, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI)]; rfl
  exact congrArg (fun g : C(Icc 0 L, ℝ) ↦ g t) heq

/-- Left endpoint trace of `primH1 hL f` vanishes: `(primH1 hL f)(0) = 0`. -/
theorem intervalTraceL_primH1_fst {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    (TauCeti.W1p.intervalTraceL hL (primH1 hL f)).1 = 0 := by
  rw [TauCeti.W1p.intervalTraceL_apply]; dsimp only
  rw [intervalRepresentativeL_primH1_apply, intervalIntegral.integral_same]

/-- Right endpoint trace of `primH1 hL f` is `spatialMeanLinear L f = ∫_0^L f(y) dy`. -/
theorem intervalTraceL_primH1_snd {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    (TauCeti.W1p.intervalTraceL hL (primH1 hL f)).2 = spatialMeanLinear L f := by
  rw [TauCeti.W1p.intervalTraceL_apply]; dsimp only
  rw [intervalRepresentativeL_primH1_apply, spatialMeanLinear_eq_intervalIntegral hL.le]

/-- Whenever `f ∈ L²_*(0, L)` has zero spatial mean, `primH1 hL f ∈ H¹_0(0, L)`. -/
theorem primH1_mem_dirichletH1 {L : ℝ} (hL : 0 < L) {f : SpaceL2 L}
    (hf : f ∈ MeanZeroL2 L) : primH1 hL f ∈ DirichletH1 L := by
  rw [mem_dirichletH1_iff_trace hL]; ext
  · exact intervalTraceL_primH1_fst hL f
  · exact (intervalTraceL_primH1_snd hL f).trans
      (by rw [spatialMeanLinear_apply]; exact mem_meanZeroL2_iff.mp hf)

/-- Linear `L²` bound `‖h1ValL L (primH1 hL f)‖ ≤ L ‖f‖`. -/
theorem norm_h1ValL_primH1_le {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    ‖h1ValL L (primH1 hL f)‖ ≤ L * ‖f‖ := by
  rw [h1ValL_primH1, primL2, LinearMap.mkContinuous_apply]; exact norm_toLp_primitive_le hL f

/-- Quadratic `L²` bound `‖h1ValL L (primH1 hL f)‖² ≤ poincareConst L * ‖f‖²`. -/
theorem norm_h1ValL_primH1_sq_le {L : ℝ} (hL : 0 < L) (f : SpaceL2 L) :
    ‖h1ValL L (primH1 hL f)‖ ^ 2 ≤ poincareConst L * ‖f‖ ^ 2 := by
  simpa only [poincareConst_def, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_h1ValL_primH1_le hL f) 2

/-! ### 3. Small-`l` Energy Coercivity -/

/-- Equivalence `l * L < 1 ↔ l² * poincareConst L < 1` for `P : BresseParams`. -/
theorem mul_lt_one_iff_sq_mul_poincareConst_lt_one (P : BresseParams) :
    P.l * P.L < 1 ↔ P.l ^ 2 * poincareConst P.L < 1 := by
  rw [poincareConst_def, ← mul_pow]
  have hlL_pos : 0 < P.l * P.L := mul_pos P.hl P.hL
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Explicit positive coercivity constant bounding all velocity, gradient, displacement, and memory
norms by `energy P g φ ψ w t` when `P.l * P.L < 1`. -/
noncomputable def energyCoercivityConst (P : BresseParams) (g : ℝ → ℝ) : ℝ :=
  (22 * (1 + P.L ^ 2) ^ 2) /
    ((1 - (P.l * P.L) ^ 2) ^ 2 *
      min P.ρ₁ (min P.ρ₂ (min (P.k₂ - kernelMass g) (min P.k₃ (min P.k₁ 1)))))

/-- Strict positivity of `energyCoercivityConst P g` under `(A1)` and `P.l * P.L < 1`. -/
theorem energyCoercivityConst_pos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hl : P.l * P.L < 1) :
    0 < energyCoercivityConst P g := by
  unfold energyCoercivityConst
  have hm_pos : 0 < min P.ρ₁ (min P.ρ₂ (min (P.k₂ - kernelMass g) (min P.k₃ (min P.k₁ 1)))) :=
    lt_min P.hρ₁ (lt_min P.hρ₂ (lt_min (sub_pos.mpr hA1.kernelMass_lt)
      (lt_min P.hk₃ (lt_min P.hk₁ zero_lt_one))))
  have hll : (P.l * P.L) ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ hl (mul_pos P.hl P.hL).le two_ne_zero
  have hδ_pos : 0 < 1 - (P.l * P.L) ^ 2 := sub_pos.mpr hll
  positivity

private lemma sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  linarith [sq_nonneg (a - b)]

private lemma sq_add3_le_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma coercivity_alg {L l kt A B D φx wx φv ψv wv M : ℝ}
    (hL : 0 < L) (hl0 : 0 < l) (hlL : l * L < 1)
    (hφx : 0 ≤ φx) (hwx : 0 ≤ wx) (hφv : 0 ≤ φv) (hψv : 0 ≤ ψv) (hwv0 : 0 ≤ wv)
    (hkt : 0 ≤ kt) (hM : 0 ≤ M)
    (hp_φ : φv ≤ L * φx) (hp_ψ : ψv ≤ L * A) (hp_w : wv ≤ L * wx)
    (hwx_tri : wx ≤ B + l * φv) (hφx_tri : φx ≤ D + ψv + l * wv) :
    kt + φx ^ 2 + A ^ 2 + wx ^ 2 + φv ^ 2 + ψv ^ 2 + wv ^ 2 + M ≤
      (11 * (1 + L ^ 2) ^ 2 / (1 - (l * L) ^ 2) ^ 2) * (kt + (A ^ 2 + B ^ 2 + D ^ 2) + M) := by
  have hll_sq : (l * L) ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ hlL (mul_pos hl0 hL).le two_ne_zero
  set δ := 1 - (l * L) ^ 2
  have hδ : 0 < δ := sub_pos.mpr hll_sq
  have hδ_le1 : δ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hδ.le (sub_le_self 1 (sq_nonneg _)) 2
  have hwx_lin : wx ≤ B + l * L * φx := by linarith [mul_le_mul_of_nonneg_left hp_φ hl0.le]
  have hφx_lin : δ * φx ≤ D + L * A + l * L * B := by
    have h1 := mul_le_mul_of_nonneg_left hp_w hl0.le
    have h2 := mul_le_mul_of_nonneg_left hwx_lin (mul_nonneg hl0.le hL.le)
    dsimp only [δ]; linarith
  set S := A ^ 2 + B ^ 2 + D ^ 2
  have hS_nn : 0 ≤ S := by positivity
  have hφx_sq : δ ^ 2 * φx ^ 2 ≤ 3 * (1 + L ^ 2) * S := by
    have h1 := (pow_le_pow_left₀ (mul_nonneg hδ.le hφx) hφx_lin 2).trans
      (sq_add3_le_three D (L * A) (l * L * B))
    have h2 : (l * L * B) ^ 2 ≤ B ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg B) hll_sq.le
    have h3 : D ^ 2 + (L * A) ^ 2 + B ^ 2 ≤ (1 + L ^ 2) * S := by
      have hid : (1 + L ^ 2) * S - (D ^ 2 + (L * A) ^ 2 + B ^ 2) =
          A ^ 2 + (L * B) ^ 2 + (L * D) ^ 2 := by dsimp only [S]; ring
      linarith [sq_nonneg A, sq_nonneg (L * B), sq_nonneg (L * D)]
    rw [← mul_pow]; linarith
  have hwx_sq : wx ^ 2 ≤ 2 * B ^ 2 + 2 * φx ^ 2 := by
    have h1 := (pow_le_pow_left₀ hwx hwx_lin 2).trans (sq_add_le_two B (l * L * φx))
    have h2 : (l * L * φx) ^ 2 ≤ φx ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg φx) hll_sq.le
    linarith
  have hφv_sq : φv ^ 2 ≤ L ^ 2 * φx ^ 2 := by simpa [mul_pow] using pow_le_pow_left₀ hφv hp_φ 2
  have hψv_sq : ψv ^ 2 ≤ L ^ 2 * A ^ 2 := by simpa [mul_pow] using pow_le_pow_left₀ hψv hp_ψ 2
  have hwv_sq : wv ^ 2 ≤ L ^ 2 * wx ^ 2 := by simpa [mul_pow] using pow_le_pow_left₀ hwv0 hp_w 2
  set U := φx ^ 2 + A ^ 2 + wx ^ 2 + φv ^ 2 + ψv ^ 2 + wv ^ 2
  have hU_le : U ≤ (1 + L ^ 2) * (3 * φx ^ 2 + 2 * S) := by
    have h1 : U ≤ φx ^ 2 + A ^ 2 + wx ^ 2 + L ^ 2 * φx ^ 2 + L ^ 2 * A ^ 2 + L ^ 2 * wx ^ 2 := by
      dsimp only [U]; linarith
    have h2 : φx ^ 2 + A ^ 2 + wx ^ 2 ≤ 3 * φx ^ 2 + 2 * S := by
      dsimp only [S]; linarith [sq_nonneg A, sq_nonneg D]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + L ^ 2)
    have h4 : (1 + L ^ 2) * (φx ^ 2 + A ^ 2 + wx ^ 2) =
        φx ^ 2 + A ^ 2 + wx ^ 2 + L ^ 2 * φx ^ 2 + L ^ 2 * A ^ 2 + L ^ 2 * wx ^ 2 := by ring
    linarith
  have hδU : δ ^ 2 * U ≤ 11 * (1 + L ^ 2) ^ 2 * S := by
    have h1 : δ ^ 2 * U ≤ 3 * (1 + L ^ 2) * (δ ^ 2 * φx ^ 2) + 2 * (1 + L ^ 2) * (δ ^ 2 * S) :=
      (mul_le_mul_of_nonneg_left hU_le (sq_nonneg δ)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hφx_sq (by positivity : 0 ≤ 3 * (1 + L ^ 2))
    have h3 : δ ^ 2 * S ≤ S := mul_le_of_le_one_left hS_nn hδ_le1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (1 + L ^ 2))
    have h5 : 2 * (1 + L ^ 2) * S ≤ 2 * (1 + L ^ 2) ^ 2 * S := by
      have hd : 2 * (1 + L ^ 2) ^ 2 * S - 2 * (1 + L ^ 2) * S = 2 * L ^ 2 * (1 + L ^ 2) * S := by
        ring
      have hnn : 0 ≤ 2 * L ^ 2 * (1 + L ^ 2) * S := by positivity
      linarith
    have h6 : 3 * (1 + L ^ 2) * (3 * (1 + L ^ 2) * S) = 9 * (1 + L ^ 2) ^ 2 * S := by ring
    linarith
  have hδKM : δ ^ 2 * (kt + M) ≤ 11 * (1 + L ^ 2) ^ 2 * (kt + M) := by
    have h1 : δ ^ 2 * (kt + M) ≤ kt + M := mul_le_of_le_one_left (by linarith) hδ_le1
    have hd : 11 * (1 + L ^ 2) ^ 2 * (kt + M) - (kt + M) =
        (10 + 22 * L ^ 2 + 11 * L ^ 4) * (kt + M) := by ring
    have hnn : 0 ≤ (10 + 22 * L ^ 2 + 11 * L ^ 4) * (kt + M) := by positivity
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
  have hsplit : δ ^ 2 * (kt + φx ^ 2 + A ^ 2 + wx ^ 2 + φv ^ 2 + ψv ^ 2 + wv ^ 2 + M) =
      δ ^ 2 * U + δ ^ 2 * (kt + M) := by dsimp only [U]; ring
  have hrhs : 11 * (1 + L ^ 2) ^ 2 * (kt + S + M) =
      11 * (1 + L ^ 2) ^ 2 * S + 11 * (1 + L ^ 2) ^ 2 * (kt + M) := by ring
  linarith

/-- **Small-`l` Energy Coercivity**: when `P.l * P.L < 1` and `(A1)` holds, `energy P g φ ψ w t`
uniformly controls all kinetic, first-order Sobolev (`H¹`), `L²`, and memory terms. -/
theorem norm_sq_sum_le_energyCoercivityConst_mul_energy {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hl : P.l * P.L < 1)
    {φ ψ w : ℝ → SpaceH1 P.L} {t : ℝ} (ht : 0 ≤ t)
    (hφ : φ t ∈ DirichletH1 P.L) (hψ : ψ t ∈ MeanZeroH1 P.L) (hw : w t ∈ MeanZeroH1 P.L) :
    ‖dtL2 φ t‖ ^ 2 + ‖dtL2 ψ t‖ ^ 2 + ‖dtL2 w t‖ ^ 2 +
      ‖h1DerivL P.L (φ t)‖ ^ 2 + ‖h1DerivL P.L (ψ t)‖ ^ 2 + ‖h1DerivL P.L (w t)‖ ^ 2 +
      ‖h1ValL P.L (φ t)‖ ^ 2 + ‖h1ValL P.L (ψ t)‖ ^ 2 + ‖h1ValL P.L (w t)‖ ^ 2 +
      memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤
      energyCoercivityConst P g * energy P g φ ψ w t := by
  let m := min P.ρ₁ (min P.ρ₂ (min (P.k₂ - kernelMass g) (min P.k₃ (min P.k₁ 1))))
  have hm : 0 < m := lt_min P.hρ₁ (lt_min P.hρ₂ (lt_min (sub_pos.mpr hA1.kernelMass_lt)
    (lt_min P.hk₃ (lt_min P.hk₁ zero_lt_one))))
  have hm_ρ₁ : m ≤ P.ρ₁ := by simp [m]
  have hm_ρ₂ : m ≤ P.ρ₂ := by simp [m]
  have hm_k₂ : m ≤ P.k₂ - ∫ s in (0 : ℝ)..t, g s := by
    have h1 : m ≤ P.k₂ - kernelMass g := by simp [m]
    linarith [integral_kernel_le_kernelMass hA1 ht]
  have hm_k₃ : m ≤ P.k₃ := by simp [m]
  have hm_k₁ : m ≤ P.k₁ := by simp [m]
  have hm_1 : m ≤ 1 := by simp [m]
  let kt := ‖dtL2 φ t‖ ^ 2 + ‖dtL2 ψ t‖ ^ 2 + ‖dtL2 w t‖ ^ 2
  let A := ‖h1DerivL P.L (ψ t)‖
  let B := ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖
  let D := ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖
  let M := memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t
  have hM_nn : 0 ≤ M := memoryConv_nonneg hA1.nonneg _ ht
  have hdiv : kt + (A ^ 2 + B ^ 2 + D ^ 2) + M ≤ (2 / m) * energy P g φ ψ w t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm, energy_def]
    linarith [mul_le_mul_of_nonneg_right hm_ρ₁ (sq_nonneg ‖dtL2 φ t‖),
      mul_le_mul_of_nonneg_right hm_ρ₂ (sq_nonneg ‖dtL2 ψ t‖),
      mul_le_mul_of_nonneg_right hm_ρ₁ (sq_nonneg ‖dtL2 w t‖),
      mul_le_mul_of_nonneg_right hm_k₂ (sq_nonneg A),
      mul_le_mul_of_nonneg_right hm_k₃ (sq_nonneg B),
      mul_le_mul_of_nonneg_right hm_k₁ (sq_nonneg D), mul_le_mul_of_nonneg_right hm_1 hM_nn]
  have hwx_tri : ‖h1DerivL P.L (w t)‖ ≤ B + P.l * ‖h1ValL P.L (φ t)‖ := by
    have h := norm_add_le (h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)) (P.l • h1ValL P.L (φ t))
    rwa [sub_add_cancel, norm_smul, Real.norm_of_nonneg P.hl.le] at h
  have hφx_tri : ‖h1DerivL P.L (φ t)‖ ≤ D + ‖h1ValL P.L (ψ t)‖ + P.l * ‖h1ValL P.L (w t)‖ := by
    have h1 : h1DerivL P.L (φ t) =
        (h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)) -
          h1ValL P.L (ψ t) - P.l • h1ValL P.L (w t) := by abel
    have h2 := norm_sub_le
      (h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t) - h1ValL P.L (ψ t))
      (P.l • h1ValL P.L (w t))
    have h3 := norm_sub_le
      (h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)) (h1ValL P.L (ψ t))
    rw [← h1, norm_smul, Real.norm_of_nonneg P.hl.le] at h2; linarith
  have h1 := coercivity_alg P.hL P.hl hl (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (by positivity : 0 ≤ kt) hM_nn
    (norm_h1ValL_le_mul_h1DerivL_of_mem_dirichletH1 P.hL hφ)
    (norm_h1ValL_le_mul_h1DerivL_of_mem_meanZeroH1 P.hL hψ)
    (norm_h1ValL_le_mul_h1DerivL_of_mem_meanZeroH1 P.hL hw) hwx_tri hφx_tri
  have hll : (P.l * P.L) ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ hl (mul_pos P.hl P.hL).le two_ne_zero
  have hδ_pos : 0 < (1 - (P.l * P.L) ^ 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hll)
  refine h1.trans ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq ?_)
  rw [← mul_assoc, div_mul_div_comm,
    show 11 * (1 + P.L ^ 2) ^ 2 * 2 = 22 * (1 + P.L ^ 2) ^ 2 by ring]; rfl

/-- Existential form of small-`l` energy coercivity. -/
theorem exists_energy_coercivity {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (hl : P.l * P.L < 1) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (φ ψ w : ℝ → SpaceH1 P.L),
      φ t ∈ DirichletH1 P.L → ψ t ∈ MeanZeroH1 P.L → w t ∈ MeanZeroH1 P.L →
      ‖dtL2 φ t‖ ^ 2 + ‖dtL2 ψ t‖ ^ 2 + ‖dtL2 w t‖ ^ 2 +
        ‖h1DerivL P.L (φ t)‖ ^ 2 + ‖h1DerivL P.L (ψ t)‖ ^ 2 + ‖h1DerivL P.L (w t)‖ ^ 2 +
        ‖h1ValL P.L (φ t)‖ ^ 2 + ‖h1ValL P.L (ψ t)‖ ^ 2 + ‖h1ValL P.L (w t)‖ ^ 2 +
        memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t ≤ C * energy P g φ ψ w t :=
  ⟨energyCoercivityConst P g, energyCoercivityConst_pos hA1 hl, fun ht φ ψ w hφ hψ hw ↦
    norm_sq_sum_le_energyCoercivityConst_mul_energy (φ := φ) (ψ := ψ) (w := w) hA1 hl ht hφ hψ hw⟩

end Papers.arxiv_2102_12590
end
