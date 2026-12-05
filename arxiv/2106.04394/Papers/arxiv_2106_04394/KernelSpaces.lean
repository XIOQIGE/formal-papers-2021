module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, "A note on the 2-dual space
   of $L^p[0,1]$", arXiv:2106.04394, https://arxiv.org/abs/2106.04394. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Papers.arxiv_2106_04394.SemiInnerAndEquivalence

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Integral-Kernel Operators and Normed Kernel Spaces `Y^q` and `Y^∞`

This module defines the integral-kernel spaces `Y_{[0,1] \times [0,1]}^q` (`1 < p < ∞`) and
`Y_{[0,1] \times [0,1]}^\infty` (`p = 1`) as normed quotient spaces over `I × I = [0, 1] × [0, 1]`,
together with their induced bounded linear operators `L^p[0, 1] →L[ℝ] L^q[0, 1]` and
almost-everywhere kernel uniqueness, following Akshay S. Rane, *A note on the 2-dual space of
`L^p[0, 1]`*, `arXiv:2106.04394v1`.

## Main declarations

* `Papers.arxiv_2106_04394.lpKernelIntegral`: fiberwise kernel integral
  `(T_θ x)(v) = ∫ u : I, x u * θ (u, v)`.
* `Papers.arxiv_2106_04394.IsLpKernel`, `Papers.arxiv_2106_04394.IsLpKernelInfty`,
  `Papers.arxiv_2106_04394.isLpKernelInfty_iff_measurable_memLp`:
  measurability, fiberwise `L^q` integrability, and `L^p → L^q` boundedness predicates defining
  `Y_{[0,1] \times [0,1]}^q` and `Y_{[0,1] \times [0,1]}^\infty`.
* `Papers.arxiv_2106_04394.lpKernelNormSet`, `Papers.arxiv_2106_04394.lpKernelNormFun`,
  `Papers.arxiv_2106_04394.lpKernelNormFun_infty_eq_sSup`,
  `Papers.arxiv_2106_04394.lpKernelNormFun_infty_eq_sSup_of_isLpKernelInfty`: the kernel norm
  `‖θ‖_{Y^q}` and its essential-supremum expression at `p = 1, q = ∞`.
* `Papers.arxiv_2106_04394.lpKernelOp`, `Papers.arxiv_2106_04394.coeFn_lpKernelOp`,
  `Papers.arxiv_2106_04394.norm_lpKernelOp`, `Papers.arxiv_2106_04394.lpKernelSubmodule`,
  `Papers.arxiv_2106_04394.lpKernelOpLM`, `Papers.arxiv_2106_04394.LpKernelSpace`,
  `Papers.arxiv_2106_04394.lpKernelSpaceToOp`, `Papers.arxiv_2106_04394.norm_mk_lpKernelSpace`,
  `Papers.arxiv_2106_04394.ae_eq_zero_of_lpKernelNormFun_eq_zero`: continuous linear operator
  induced by a kernel, quotient normed space `Y_{[0,1] \times [0,1]}^q` modulo a.e.-null kernels,
  and a.e. vanishing of zero-norm kernels.

## Source correspondence

* Section 2 (`main.tex`, lines 206--216): definitions of `Y_{[0,1] \times [0,1]}^q`,
  `Y_{[0,1] \times [0,1]}^\infty`, and the kernel norms `‖θ‖_{Y^q}` and `‖θ‖_{Y^∞}`
  (following the `essentially bounded` condition in line 214, `lpKernelNormFun 1 ∞ θ` takes
  `‖x‖₁ = 1` and `eLpNorm (lpKernelIntegral θ x) ∞`, i.e. `essSup` over `v : I`, matching the
  intended meaning of line 216).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_04394

private lemma unitInterval_volume_univ : (volume : Measure I) univ = 1 := by
  simp

private def unitIntervalOneLp (p : ℝ≥0∞) : Lp ℝ p (volume : Measure I) :=
  (memLp_const (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))

private lemma norm_unitIntervalOneLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖unitIntervalOneLp p‖ = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hne : (volume : Measure I) ≠ 0 := fun h0 ↦ by
    have h1 := unitInterval_volume_univ
    rw [h0] at h1
    simp at h1
  rw [unitIntervalOneLp, Lp.norm_toLp, eLpNorm_const (1 : ℝ) hp0 hne]
  simp

private lemma opNorm_eq_sSup_unitSphere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    ‖T‖ = sSup { r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = ‖T x‖ } := by
  let S : Set ℝ := { r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = ‖T x‖ }
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hv0]
  have hne : S.Nonempty := ⟨‖T (‖v‖⁻¹ • v)‖, ‖v‖⁻¹ • v, hu, rfl⟩
  have hbdd : BddAbove S := ⟨‖T‖, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ by
    simpa [hx] using T.le_opNorm x⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨x, hx, hr⟩ ↦ hr ▸ by simpa [hx] using T.le_opNorm x)
  have hsSup_nonneg : 0 ≤ sSup S := (norm_nonneg _).trans (le_csSup hbdd ⟨_, hu, rfl⟩)
  refine T.opNorm_le_bound hsSup_nonneg fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hx0]
  have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ sSup S := le_csSup hbdd ⟨‖x‖⁻¹ • x, hunit, rfl⟩
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_le_iff₀ (norm_pos_iff.mpr hx)] at hle
  linarith

/-! ### Kernel-Induced Operators and Normed Kernel Spaces `Y^q` and `Y^∞` -/

section KernelSpace

/-- Fiberwise kernel integral `(T_θ x)(v) = ∫ u : I, x u * θ (u, v)` on `L^p[0, 1]`. -/
@[expose] def lpKernelIntegral {p : ℝ≥0∞} (θ : I × I → ℝ)
    (x : Lp ℝ p (volume : Measure I)) (v : I) : ℝ :=
  ∫ u : I, x u * θ (u, v)

theorem lpKernelIntegral_def {p : ℝ≥0∞} (θ : I × I → ℝ) (x : Lp ℝ p (volume : Measure I)) (v : I) :
    lpKernelIntegral θ x v = ∫ u : I, x u * θ (u, v) := rfl

/-- Membership predicate for `Y_{[0,1] \times [0,1]}^q` (`1 ≤ p < ∞`, `1 / p + 1 / q = 1`): `θ` is
measurable, defines fiberwise integrable `L^q(I)` kernel integrals `T_θ x` for every `x ∈ L^p(I)`,
and acts as a bounded operator `L^p(I) → L^q(I)`. -/
@[expose] def IsLpKernel (p q : ℝ≥0∞) (θ : I × I → ℝ) : Prop :=
  Measurable θ ∧
    (∀ x : Lp ℝ p (volume : Measure I),
      (∀ᵐ v ∂(volume : Measure I), Integrable (fun u : I ↦ x u * θ (u, v)) volume) ∧
        MemLp (lpKernelIntegral θ x) q volume) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lp ℝ p (volume : Measure I),
      (eLpNorm (lpKernelIntegral θ x) q volume).toReal ≤ C * ‖x‖)

theorem isLpKernel_def (p q : ℝ≥0∞) (θ : I × I → ℝ) :
    IsLpKernel p q θ ↔
      Measurable θ ∧
        (∀ x : Lp ℝ p (volume : Measure I),
          (∀ᵐ v ∂(volume : Measure I), Integrable (fun u : I ↦ x u * θ (u, v)) volume) ∧
            MemLp (lpKernelIntegral θ x) q volume) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lp ℝ p (volume : Measure I),
          (eLpNorm (lpKernelIntegral θ x) q volume).toReal ≤ C * ‖x‖) := Iff.rfl

/-- Membership predicate for `Y_{[0,1] \times [0,1]}^\infty`: `θ` is measurable, essentially bounded
on `I × I`, and belongs to `IsLpKernel 1 ∞`. -/
@[expose] def IsLpKernelInfty (θ : I × I → ℝ) : Prop :=
  MemLp θ ∞ (volume : Measure (I × I)) ∧ IsLpKernel 1 ∞ θ

theorem isLpKernelInfty_def (θ : I × I → ℝ) :
    IsLpKernelInfty θ ↔ MemLp θ ∞ (volume : Measure (I × I)) ∧ IsLpKernel 1 ∞ θ := Iff.rfl

/-- A measurable kernel `θ : I × I → ℝ` satisfies `IsLpKernelInfty θ` if and only if
`θ ∈ L^∞(I × I)`. -/
theorem isLpKernelInfty_iff_measurable_memLp (θ : I × I → ℝ) :
    IsLpKernelInfty θ ↔ Measurable θ ∧ MemLp θ ∞ (volume : Measure (I × I)) := by
  refine ⟨fun ⟨hmem, hker⟩ ↦ ⟨hker.1, hmem⟩, fun ⟨hmeas, hmem⟩ ↦ ⟨hmem, ?_⟩⟩
  let C : ℝ := (eLpNorm θ ∞ (volume : Measure (I × I))).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hθ_ae : ∀ᵐ z ∂(volume : Measure (I × I)), |θ z| ≤ C := by
    have hfin : eLpNorm θ ∞ (volume : Measure (I × I)) ≠ ∞ := hmem.eLpNorm_lt_top.ne
    have hle : ∀ᵐ z ∂(volume : Measure (I × I)),
        ‖θ z‖ₑ ≤ eLpNorm θ ∞ (volume : Measure (I × I)) := by
      rw [eLpNorm_exponent_top hmem.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
      exact ae_le_eLpNormEssSup
    filter_upwards [hle] with z hz
    have hr := ENNReal.toReal_mono hfin hz
    rwa [toReal_eNorm, Real.norm_eq_abs] at hr
  have hθ_swap : ∀ᵐ z ∂((volume : Measure I).prod (volume : Measure I)),
      |θ (z.2, z.1)| ≤ C := by
    rw [Measure.volume_eq_prod I I] at hθ_ae
    have hmp : MeasurePreserving (Prod.swap : I × I → I × I)
        ((volume : Measure I).prod (volume : Measure I))
        ((volume : Measure I).prod (volume : Measure I)) := Measure.measurePreserving_swap
    exact hmp.quasiMeasurePreserving.tendsto_ae hθ_ae
  have hθ_iter : ∀ᵐ v ∂(volume : Measure I), ∀ᵐ u ∂(volume : Measure I), |θ (u, v)| ≤ C :=
    Measure.ae_ae_of_ae_prod hθ_swap
  have hbound : ∀ x : Lp ℝ 1 (volume : Measure I),
      (∀ᵐ v ∂(volume : Measure I), Integrable (fun u : I ↦ x u * θ (u, v)) volume) ∧
        MemLp (lpKernelIntegral θ x) ∞ volume ∧
        (eLpNorm (lpKernelIntegral θ x) ∞ volume).toReal ≤ C * ‖x‖ := by
    intro x
    have hx_int : Integrable (x : I → ℝ) volume := memLp_one_iff_integrable.mp (Lp.memLp x)
    have hint_ae : ∀ᵐ v ∂(volume : Measure I),
        Integrable (fun u : I ↦ x u * θ (u, v)) volume := by
      filter_upwards [hθ_iter] with v hv
      refine (hx_int.norm.const_mul C).mono' ?_ ?_
      · exact ((Lp.stronglyMeasurable x).measurable.mul
          (hmeas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      · filter_upwards [hv] with u hu
        rw [Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    have hsm : StronglyMeasurable (lpKernelIntegral θ x) := by
      have hprod : StronglyMeasurable (fun z : I × I ↦ x z.2 * θ (z.2, z.1)) :=
        ((Lp.stronglyMeasurable x).comp_measurable measurable_snd).mul
          (hmeas.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
      exact hprod.integral_prod_right
    have hae_le : ∀ᵐ v ∂(volume : Measure I), |lpKernelIntegral θ x v| ≤ C * ‖x‖ := by
      filter_upwards [hθ_iter, hint_ae] with v hv hint
      rw [lpKernelIntegral_def, ← Real.norm_eq_abs]
      calc ‖∫ u : I, x u * θ (u, v)‖
          ≤ ∫ u : I, ‖x u * θ (u, v)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : I, C * ‖x u‖ := by
            refine integral_mono_ae hint.norm (hx_int.norm.const_mul C) ?_
            filter_upwards [hv] with u hu
            rw [Real.norm_eq_abs, abs_mul, mul_comm C, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
        _ = C * ‖x‖ := by
            have hnorm_x : ∫ u : I, ‖x u‖ = ‖x‖ := by
              rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm]
              · exact integral_norm_eq_lintegral_eNorm hx_int.aestronglyMeasurable
              · exact hx_int.aestronglyMeasurable
            rw [integral_const_mul, hnorm_x]
    have hel_le : eLpNorm (lpKernelIntegral θ x) ∞ volume ≤ ENNReal.ofReal (C * ‖x‖) := by
      rw [eLpNorm_exponent_top hsm.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (hae_le.mono fun v hv ↦ ?_)
      dsimp only
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg x))]
    have hmem_op : MemLp (lpKernelIntegral θ x) ∞ volume :=
      memLp_top_of_bound hsm.aestronglyMeasurable (C * ‖x‖) hae_le
    have hnorm_le : (eLpNorm (lpKernelIntegral θ x) ∞ volume).toReal ≤ C * ‖x‖ := by
      simpa [ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg x))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hel_le
    exact ⟨hint_ae, hmem_op, hnorm_le⟩
  exact ⟨hmeas, fun x ↦ ⟨(hbound x).1, (hbound x).2.1⟩, ⟨C, hC, fun x ↦ (hbound x).2.2⟩⟩

/-- The set `{ ‖T_θ x‖_q | ‖x‖_p = 1 }` whose supremum defines `‖θ‖_{Y^q}`. -/
@[expose] def lpKernelNormSet (p q : ℝ≥0∞) (θ : I × I → ℝ) : Set ℝ :=
  { r : ℝ | ∃ x : Lp ℝ p (volume : Measure I), ‖x‖ = 1 ∧
      r = (eLpNorm (lpKernelIntegral θ x) q volume).toReal }

theorem lpKernelNormSet_def (p q : ℝ≥0∞) (θ : I × I → ℝ) :
    lpKernelNormSet p q θ =
      { r : ℝ | ∃ x : Lp ℝ p (volume : Measure I), ‖x‖ = 1 ∧
          r = (eLpNorm (lpKernelIntegral θ x) q volume).toReal } := rfl

@[simp, grind =]
theorem mem_lpKernelNormSet_iff {p q : ℝ≥0∞} {θ : I × I → ℝ} {r : ℝ} :
    r ∈ lpKernelNormSet p q θ ↔
      ∃ x : Lp ℝ p (volume : Measure I), ‖x‖ = 1 ∧
        r = (eLpNorm (lpKernelIntegral θ x) q volume).toReal := Iff.rfl

/-- Kernel norm function `‖θ‖_{Y_{[0,1] \times [0,1]}^q} := sup_{‖x‖_p = 1} ‖T_θ x‖_q`. -/
@[expose] def lpKernelNormFun (p q : ℝ≥0∞) (θ : I × I → ℝ) : ℝ :=
  sSup (lpKernelNormSet p q θ)

theorem lpKernelNormFun_def (p q : ℝ≥0∞) (θ : I × I → ℝ) :
    lpKernelNormFun p q θ = sSup (lpKernelNormSet p q θ) := rfl

/-- Essential-supremum expression for `‖θ‖_{Y_{[0,1] \times [0,1]}^\infty}` (`p = 1, q = ∞`):
`‖θ‖_{Y^∞} = sup_{‖x‖_1 = 1} (essSup_{v : I} ‖∫ u : I, x u * θ (u, v)‖ₑ).toReal`
whenever every `lpKernelIntegral θ x` (`‖x‖ = 1`) is a.e. strongly measurable. -/
theorem lpKernelNormFun_infty_eq_sSup (θ : I × I → ℝ)
    (hθ : ∀ x : Lp ℝ 1 (volume : Measure I), ‖x‖ = 1 →
      AEStronglyMeasurable (lpKernelIntegral θ x) (volume : Measure I)) :
    lpKernelNormFun 1 ∞ θ =
      sSup { r : ℝ | ∃ x : Lp ℝ 1 (volume : Measure I), ‖x‖ = 1 ∧
        r = (essSup (fun v : I ↦ ‖lpKernelIntegral θ x v‖ₑ) volume).toReal } := by
  rw [lpKernelNormFun_def, lpKernelNormSet_def]
  congr 1; ext r; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [eLpNorm_exponent_top (hθ x hx), eLpNormEssSup_eq_essSup_eNorm]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [eLpNorm_exponent_top (hθ x hx), eLpNormEssSup_eq_essSup_eNorm]⟩

/-- Essential-supremum expression for `‖θ‖_{Y_{[0,1] \times [0,1]}^\infty}` directly from
`IsLpKernelInfty θ`. -/
theorem lpKernelNormFun_infty_eq_sSup_of_isLpKernelInfty {θ : I × I → ℝ}
    (hθ : IsLpKernelInfty θ) :
    lpKernelNormFun 1 ∞ θ =
      sSup { r : ℝ | ∃ x : Lp ℝ 1 (volume : Measure I), ‖x‖ = 1 ∧
        r = (essSup (fun v : I ↦ ‖lpKernelIntegral θ x v‖ₑ) volume).toReal } :=
  lpKernelNormFun_infty_eq_sSup θ fun x _ ↦ (hθ.2.2.1 x).2.aestronglyMeasurable

section KernelLinear

private lemma lpKernelIntegral_add {p q : ℝ≥0∞} {θ : I × I → ℝ} (hθ : IsLpKernel p q θ)
    (x y : Lp ℝ p (volume : Measure I)) :
    lpKernelIntegral θ (x + y) =ᵐ[volume]
      fun v : I ↦ lpKernelIntegral θ x v + lpKernelIntegral θ y v := by
  filter_upwards [(hθ.2.1 x).1, (hθ.2.1 y).1] with v hxv hyv
  rw [lpKernelIntegral_def, lpKernelIntegral_def, lpKernelIntegral_def, ← integral_add hxv hyv]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add x y] with u hu
  rw [hu, Pi.add_apply, add_mul]

private lemma lpKernelIntegral_smul {p : ℝ≥0∞} (c : ℝ) (θ : I × I → ℝ)
    (x : Lp ℝ p (volume : Measure I)) :
    lpKernelIntegral θ (c • x) =ᵐ[volume] fun v : I ↦ c * lpKernelIntegral θ x v := by
  filter_upwards with v
  rw [lpKernelIntegral_def, lpKernelIntegral_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c x] with u hu
  rw [hu, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The continuous linear operator `T_θ : L^p(I) →L[ℝ] L^q(I)` induced by `hθ : IsLpKernel p q θ`.
-/
def lpKernelOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (θ : I × I → ℝ)
    (hθ : IsLpKernel p q θ) :
    Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ q (volume : Measure I) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (hθ.2.1 x).2.toLp (lpKernelIntegral θ x)
      map_add' := fun x y ↦ by
        refine Lp.ext ?_
        filter_upwards [(hθ.2.1 (x + y)).2.coeFn_toLp,
          Lp.coeFn_add ((hθ.2.1 x).2.toLp _) ((hθ.2.1 y).2.toLp _),
          (hθ.2.1 x).2.coeFn_toLp, (hθ.2.1 y).2.coeFn_toLp,
          lpKernelIntegral_add hθ x y] with v hxy hadd hx hy hlin
        rw [hxy, hadd, Pi.add_apply, hx, hy, hlin]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(hθ.2.1 (c • x)).2.coeFn_toLp,
          Lp.coeFn_smul c ((hθ.2.1 x).2.toLp _),
          (hθ.2.1 x).2.coeFn_toLp, lpKernelIntegral_smul c θ x] with v hcx hsmul hx hlin
        rw [hcx, hsmul, Pi.smul_apply, smul_eq_mul, hx, hlin] }
    hθ.2.2.choose
    (fun x ↦ by
      change ‖(hθ.2.1 x).2.toLp (lpKernelIntegral θ x)‖ ≤ hθ.2.2.choose * ‖x‖
      rw [Lp.norm_toLp]
      exact hθ.2.2.choose_spec.2 x)

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Almost-everywhere evaluation `(lpKernelOp p q θ hθ x) v = ∫ u : I, x u * θ (u, v)`. -/
theorem coeFn_lpKernelOp (θ : I × I → ℝ) (hθ : IsLpKernel p q θ)
    (x : Lp ℝ p (volume : Measure I)) :
    (lpKernelOp p q θ hθ x : I → ℝ) =ᵐ[volume] lpKernelIntegral θ x :=
  (hθ.2.1 x).2.coeFn_toLp

/-- For `1 ≤ p ≤ ∞`, the operator norm `‖lpKernelOp p q θ hθ‖` equals `lpKernelNormFun p q θ`. -/
theorem norm_lpKernelOp (θ : I × I → ℝ) (hθ : IsLpKernel p q θ) :
    ‖lpKernelOp p q θ hθ‖ = lpKernelNormFun p q θ := by
  have : Nontrivial (Lp ℝ p (volume : Measure I)) := by
    refine ⟨⟨unitIntervalOneLp p, 0, fun h0 ↦ ?_⟩⟩
    have hn := congrArg norm h0
    rw [norm_unitIntervalOneLp p, norm_zero] at hn
    exact one_ne_zero hn
  rw [opNorm_eq_sSup_unitSphere, lpKernelNormFun_def]
  congr 1; ext r; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    change ‖(hθ.2.1 x).2.toLp (lpKernelIntegral θ x)‖ = _
    rw [Lp.norm_toLp]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    change _ = ‖(hθ.2.1 x).2.toLp (lpKernelIntegral θ x)‖
    rw [Lp.norm_toLp]

end KernelLinear

section KernelSubmodule

private lemma isLpKernel_zero (p q : ℝ≥0∞) : IsLpKernel p q 0 := by
  refine ⟨measurable_const, fun x ↦ ⟨Eventually.of_forall fun _ ↦ ?_, ?_⟩,
    ⟨0, le_rfl, fun x ↦ ?_⟩⟩
  · simp
  · have h0 : lpKernelIntegral (p := p) 0 x = 0 := by
      ext v; simp [lpKernelIntegral_def]
    rw [h0]; exact MemLp.zero
  · have h0 : lpKernelIntegral (p := p) 0 x = 0 := by
      ext v; simp [lpKernelIntegral_def]
    simp [h0]

private lemma isLpKernel_add {p q : ℝ≥0∞} [Fact (1 ≤ q)] {θ₁ θ₂ : I × I → ℝ}
    (h₁ : IsLpKernel p q θ₁) (h₂ : IsLpKernel p q θ₂) : IsLpKernel p q (θ₁ + θ₂) := by
  refine ⟨h₁.1.add h₂.1, fun x ↦ ?_, ?_⟩
  · obtain ⟨hint₁, hmem₁⟩ := h₁.2.1 x
    obtain ⟨hint₂, hmem₂⟩ := h₂.2.1 x
    have hae : lpKernelIntegral (θ₁ + θ₂) x =ᵐ[volume]
        fun v : I ↦ lpKernelIntegral θ₁ x v + lpKernelIntegral θ₂ x v := by
      filter_upwards [hint₁, hint₂] with v hv₁ hv₂
      rw [lpKernelIntegral_def, lpKernelIntegral_def, lpKernelIntegral_def, ← integral_add hv₁ hv₂]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      change x u * (θ₁ (u, v) + θ₂ (u, v)) = x u * θ₁ (u, v) + x u * θ₂ (u, v)
      ring
    refine ⟨?_, (hmem₁.add hmem₂).ae_eq hae.symm⟩
    filter_upwards [hint₁, hint₂] with v hv₁ hv₂
    have heq : (fun u : I ↦ x u * (θ₁ + θ₂) (u, v)) =
        (fun u : I ↦ x u * θ₁ (u, v)) + (fun u : I ↦ x u * θ₂ (u, v)) := by
      ext u; change x u * (θ₁ (u, v) + θ₂ (u, v)) = x u * θ₁ (u, v) + x u * θ₂ (u, v); ring
    rw [heq]; exact hv₁.add hv₂
  · obtain ⟨C₁, hC₁, hb₁⟩ := h₁.2.2
    obtain ⟨C₂, hC₂, hb₂⟩ := h₂.2.2
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    obtain ⟨hint₁, hmem₁⟩ := h₁.2.1 x
    obtain ⟨hint₂, hmem₂⟩ := h₂.2.1 x
    have hae : lpKernelIntegral (θ₁ + θ₂) x =ᵐ[volume]
        lpKernelIntegral θ₁ x + lpKernelIntegral θ₂ x := by
      filter_upwards [hint₁, hint₂] with v hv₁ hv₂
      change (∫ u : I, x u * (θ₁ (u, v) + θ₂ (u, v))) =
        lpKernelIntegral θ₁ x v + lpKernelIntegral θ₂ x v
      simp_rw [mul_add]
      rw [integral_add hv₁ hv₂, lpKernelIntegral_def, lpKernelIntegral_def]
    have hsum : (hmem₁.add hmem₂).toLp (lpKernelIntegral θ₁ x + lpKernelIntegral θ₂ x) =
        hmem₁.toLp (lpKernelIntegral θ₁ x) + hmem₂.toLp (lpKernelIntegral θ₂ x) := by
      refine Lp.ext ?_
      filter_upwards [(hmem₁.add hmem₂).coeFn_toLp,
        Lp.coeFn_add (hmem₁.toLp _) (hmem₂.toLp _),
        hmem₁.coeFn_toLp, hmem₂.coeFn_toLp] with v hv hadd hv₁ hv₂
      rw [hv, hadd, Pi.add_apply, Pi.add_apply, hv₁, hv₂]
    have hnorm : (eLpNorm (lpKernelIntegral (θ₁ + θ₂) x) q volume).toReal =
        ‖hmem₁.toLp (lpKernelIntegral θ₁ x) + hmem₂.toLp (lpKernelIntegral θ₂ x)‖ := by
      rw [← hsum, Lp.norm_toLp, eLpNorm_congr_ae hae]
    calc (eLpNorm (lpKernelIntegral (θ₁ + θ₂) x) q volume).toReal
        = ‖hmem₁.toLp (lpKernelIntegral θ₁ x) + hmem₂.toLp (lpKernelIntegral θ₂ x)‖ := hnorm
      _ ≤ ‖hmem₁.toLp (lpKernelIntegral θ₁ x)‖ + ‖hmem₂.toLp (lpKernelIntegral θ₂ x)‖ :=
          norm_add_le _ _
      _ ≤ C₁ * ‖x‖ + C₂ * ‖x‖ := by
          rw [Lp.norm_toLp, Lp.norm_toLp]; exact add_le_add (hb₁ x) (hb₂ x)
      _ = (C₁ + C₂) * ‖x‖ := by ring

private lemma isLpKernel_smul {p q : ℝ≥0∞} (c : ℝ) {θ : I × I → ℝ} (hθ : IsLpKernel p q θ) :
    IsLpKernel p q (c • θ) := by
  refine ⟨hθ.1.const_smul c, fun x ↦ ?_, ?_⟩
  · obtain ⟨hint, hmem⟩ := hθ.2.1 x
    have hae : lpKernelIntegral (c • θ) x = c • lpKernelIntegral θ x := by
      ext v
      change (∫ u : I, x u * (c * θ (u, v))) = c * lpKernelIntegral θ x v
      simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
      rw [integral_const_mul, lpKernelIntegral_def]
    refine ⟨?_, ?_⟩
    · filter_upwards [hint] with v hv
      have : (fun u : I ↦ x u * (c • θ) (u, v)) = fun u : I ↦ c * (x u * θ (u, v)) := by
        ext u; change x u * (c * θ (u, v)) = c * (x u * θ (u, v)); ring
      rw [this]; exact hv.const_mul c
    · rw [hae]; exact hmem.const_smul c
  · obtain ⟨C, hC, hb⟩ := hθ.2.2
    refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
    have hae : lpKernelIntegral (c • θ) x = c • lpKernelIntegral θ x := by
      ext v
      change (∫ u : I, x u * (c * θ (u, v))) = c * lpKernelIntegral θ x v
      simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
      rw [integral_const_mul, lpKernelIntegral_def]
    rw [hae, eLpNorm_const_smul _ _ _ volume, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg c)]
    calc |c| * (eLpNorm (lpKernelIntegral θ x) q volume).toReal
        ≤ |c| * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)
      _ = (|c| * C) * ‖x‖ := by ring

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The `ℝ`-submodule of kernel functions `θ : I × I → ℝ` satisfying `IsLpKernel p q θ`. -/
def lpKernelSubmodule : Submodule ℝ (I × I → ℝ) where
  carrier := { θ : I × I → ℝ | IsLpKernel p q θ }
  zero_mem' := isLpKernel_zero p q
  add_mem' h₁ h₂ := isLpKernel_add h₁ h₂
  smul_mem' c _ h := isLpKernel_smul c h

omit [Fact (1 ≤ p)] in
@[simp, grind =]
theorem mem_lpKernelSubmodule_iff {θ : I × I → ℝ} :
    θ ∈ lpKernelSubmodule p q ↔ IsLpKernel p q θ := Iff.rfl

/-- Linear map assigning to each kernel `θ ∈ lpKernelSubmodule p q` its continuous linear operator
`lpKernelOp p q θ hθ : L^p(I) →L[ℝ] L^q(I)`. -/
def lpKernelOpLM :
    lpKernelSubmodule p q →ₗ[ℝ]
      (Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ q (volume : Measure I)) where
  toFun θ := lpKernelOp p q θ.1 θ.2
  map_add' θ₁ θ₂ := by
    refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
    rw [add_apply]
    filter_upwards [coeFn_lpKernelOp (θ₁ + θ₂).1 (θ₁ + θ₂).2 x,
      Lp.coeFn_add (lpKernelOp p q θ₁.1 θ₁.2 x) (lpKernelOp p q θ₂.1 θ₂.2 x),
      coeFn_lpKernelOp θ₁.1 θ₁.2 x, coeFn_lpKernelOp θ₂.1 θ₂.2 x,
      (θ₁.2.2.1 x).1, (θ₂.2.2.1 x).1] with v hv hadd hv₁ hv₂ hi₁ hi₂
    rw [hv, hadd, Pi.add_apply, hv₁, hv₂, lpKernelIntegral_def, lpKernelIntegral_def,
      lpKernelIntegral_def, ← integral_add hi₁ hi₂]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    change x u * (θ₁.1 (u, v) + θ₂.1 (u, v)) = x u * θ₁.1 (u, v) + x u * θ₂.1 (u, v); ring
  map_smul' c θ := by
    rw [RingHom.id_apply]
    refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
    rw [smul_apply]
    filter_upwards [coeFn_lpKernelOp (c • θ).1 (c • θ).2 x,
      Lp.coeFn_smul c (lpKernelOp p q θ.1 θ.2 x),
      coeFn_lpKernelOp θ.1 θ.2 x] with v hv hsmul hv₁
    rw [hv, hsmul, Pi.smul_apply, smul_eq_mul, hv₁,
      lpKernelIntegral_def, lpKernelIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    change x u * (c * θ.1 (u, v)) = c * (x u * θ.1 (u, v)); ring

@[simp]
theorem lpKernelOpLM_apply (θ : lpKernelSubmodule p q) :
    lpKernelOpLM p q θ = lpKernelOp p q θ.1 ((mem_lpKernelSubmodule_iff p q).mp θ.2) := by
  simp [lpKernelOpLM]

/-- The normed kernel space `Y_{[0,1] \times [0,1]}^q` (`1 ≤ p < ∞`), defined as the quotient of
`lpKernelSubmodule p q` modulo the kernel of `lpKernelOpLM p q` (a.e.-null kernels), equipped with
the norm `‖⟦θ⟧‖ = lpKernelNormFun p q θ`. -/
abbrev LpKernelSpace : Type _ :=
  (lpKernelSubmodule p q) ⧸ LinearMap.ker (lpKernelOpLM p q)

/-- Canonical injective linear map from `LpKernelSpace p q` into bounded linear operators
`L^p(I) →L[ℝ] L^q(I)`. -/
def lpKernelSpaceToOp :
    LpKernelSpace p q →ₗ[ℝ] (Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ q (volume : Measure I)) :=
  Submodule.liftQ _ (lpKernelOpLM p q) le_rfl

theorem injective_lpKernelSpaceToOp : Function.Injective (lpKernelSpaceToOp p q) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

/-- Induced `NormedAddCommGroup` structure on `LpKernelSpace p q` via `lpKernelSpaceToOp p q`. -/
scoped instance instNormedAddCommGroupLpKernelSpace : NormedAddCommGroup (LpKernelSpace p q) :=
  NormedAddCommGroup.induced (LpKernelSpace p q)
    (Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ q (volume : Measure I))
    (lpKernelSpaceToOp p q) (injective_lpKernelSpaceToOp p q)

/-- Induced `NormedSpace ℝ` structure on `LpKernelSpace p q` via `lpKernelSpaceToOp p q`. -/
scoped instance instNormedSpaceLpKernelSpace : NormedSpace ℝ (LpKernelSpace p q) :=
  NormedSpace.induced ℝ (LpKernelSpace p q)
    (Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ q (volume : Measure I))
    (lpKernelSpaceToOp p q)

/-- The norm on `LpKernelSpace p q` agrees with `lpKernelNormFun p q θ` on every representative
`θ ∈ lpKernelSubmodule p q`. -/
theorem norm_mk_lpKernelSpace (θ : lpKernelSubmodule p q) :
    ‖(Submodule.Quotient.mk θ : LpKernelSpace p q)‖ = lpKernelNormFun p q θ.1 :=
  norm_lpKernelOp θ.1 θ.2

/-- Almost-everywhere uniqueness of kernels in `lpKernelSubmodule p q`: if
`lpKernelNormFun p q θ = 0`, then `θ =ᵐ[volume] 0` on `I × I`. -/
theorem ae_eq_zero_of_lpKernelNormFun_eq_zero (θ : lpKernelSubmodule p q)
    (h0 : lpKernelNormFun p q θ.1 = 0) : θ.1 =ᵐ[volume] 0 := by
  have hop0 : lpKernelOp p q θ.1 θ.2 = 0 := by
    rw [← norm_eq_zero, norm_lpKernelOp θ.1 θ.2, h0]
  have hθ : IsLpKernel p q θ.1 := θ.2
  let x₁ := unitIntervalOneLp p
  have hcoe1 : (x₁ : I → ℝ) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hθ_fiber : ∀ᵐ v ∂(volume : Measure I), Integrable (fun u : I ↦ θ.1 (u, v)) volume := by
    filter_upwards [(hθ.2.1 x₁).1] with v hv
    refine hv.congr ?_
    filter_upwards [hcoe1] with u hu
    simp [hu]
  let ψ : I → ℝ≥0∞ := fun v ↦ ∫⁻ u : I, ‖θ.1 (u, v)‖ₑ
  have hψ_meas : Measurable ψ := hθ.1.eNorm.lintegral_prod_left'
  let S : ℕ → Set I := fun N ↦ { v : I | ψ v ≤ (N : ℝ≥0∞) }
  have hS_meas : ∀ N : ℕ, MeasurableSet (S N) := fun N ↦ hψ_meas measurableSet_Iic
  have hS_ae : ∀ᵐ v ∂(volume : Measure I), v ∈ ⋃ N : ℕ, S N := by
    filter_upwards [hθ_fiber] with v hv
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hv.hasFiniteIntegral.ne
    exact mem_iUnion.mpr ⟨N, hN.le⟩
  have hN_ae : ∀ N : ℕ, (univ ×ˢ S N : Set (I × I)).indicator θ.1 =ᵐ[volume] 0 := by
    intro N
    let θN : I × I → ℝ := (univ ×ˢ S N : Set (I × I)).indicator θ.1
    have hθN_meas : Measurable θN := hθ.1.indicator (MeasurableSet.univ.prod (hS_meas N))
    have hθN_fin : HasFiniteIntegral θN (volume : Measure (I × I)) := by
      rw [HasFiniteIntegral, Measure.volume_eq_prod I I, lintegral_prod_symm' _ hθN_meas.eNorm]
      calc (∫⁻ v : I, ∫⁻ u : I, ‖θN (u, v)‖ₑ)
          ≤ ∫⁻ _ : I, (N : ℝ≥0∞) := by
            refine lintegral_mono fun v ↦ ?_
            by_cases hv : v ∈ S N
            · have hle : (∫⁻ u : I, ‖θN (u, v)‖ₑ) = ψ v := by
                refine lintegral_congr fun u ↦ ?_
                simp [θN, hv]
              exact hle.trans_le hv
            · have hzero : (∫⁻ u : I, ‖θN (u, v)‖ₑ) = 0 := by simp [θN, hv]
              rw [hzero]
              exact bot_le
        _ < ∞ := by
            rw [lintegral_const, unitInterval_volume_univ, mul_one]
            exact ENNReal.natCast_lt_top N
    have hint_N : Integrable θN (volume : Measure (I × I)) :=
      ⟨hθN_meas.aestronglyMeasurable, hθN_fin⟩
    refine hint_N.ae_eq_zero_of_forall_setIntegral_eq_zero fun U hU _ ↦ ?_
    refine TauCeti.setIntegral_eq_zero_of_forall_prod hint_N (fun A hA B hB ↦ ?_) U hU
    let xA := (memLp_indicator_const p hA.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top volume A))).toLp (A.indicator 1)
    have hxA : (xA : I → ℝ) =ᵐ[volume] A.indicator 1 :=
      (memLp_indicator_const p hA.nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top volume A))).coeFn_toLp
    have hop_xA : lpKernelIntegral θ.1 xA =ᵐ[volume] 0 := by
      have hzero : (lpKernelOp p q θ.1 θ.2 xA : I → ℝ) =ᵐ[volume] 0 := by
        rw [hop0]; exact Lp.coeFn_zero ℝ q volume
      exact (coeFn_lpKernelOp θ.1 θ.2 xA).symm.trans hzero
    have hint_AB : Integrable ((A ×ˢ B).indicator θN)
        ((volume : Measure I).prod (volume : Measure I)) := by
      rw [← Measure.volume_eq_prod I I]
      exact hint_N.indicator (hA.prod hB)
    calc ∫ z in A ×ˢ B, θN z
        = ∫ z : I × I, (A ×ˢ B).indicator θN z := (integral_indicator (hA.prod hB)).symm
      _ = ∫ v : I, ∫ u : I, (A ×ˢ B).indicator θN (u, v) := by
          rw [Measure.volume_eq_prod I I]; exact integral_prod_symm _ hint_AB
      _ = ∫ _ : I, (0 : ℝ) := by
          refine integral_congr_ae (hop_xA.mono fun v hv ↦ ?_)
          dsimp only
          by_cases hvBS : v ∈ B ∩ S N
          · have hfn : (fun u : I ↦ (A ×ˢ B).indicator θN (u, v)) =
                fun u : I ↦ A.indicator 1 u * θ.1 (u, v) := by
              ext u
              by_cases huA : u ∈ A <;> simp [θN, huA, hvBS.1, hvBS.2]
            have hae_u : (fun u : I ↦ A.indicator 1 u * θ.1 (u, v)) =ᵐ[volume]
                fun u : I ↦ xA u * θ.1 (u, v) :=
              hxA.symm.mono fun u hu ↦ by dsimp only; rw [hu]
            rw [hfn, integral_congr_ae hae_u, ← lpKernelIntegral_def, hv, Pi.zero_apply]
          · have hfn : (fun u : I ↦ (A ×ˢ B).indicator θN (u, v)) = fun _ ↦ 0 := by
              ext u
              by_cases huA : u ∈ A <;> by_cases hvB : v ∈ B <;> by_cases hvS : v ∈ S N
              · exact absurd ⟨hvB, hvS⟩ hvBS
              all_goals simp [θN, huA, hvB, hvS]
            rw [hfn, integral_zero]
      _ = 0 := by simp
  have hprod_ae : ∀ᵐ z ∂(volume : Measure (I × I)), z.2 ∈ ⋃ N : ℕ, S N := by
    rw [Measure.volume_eq_prod I I]
    exact Measure.quasiMeasurePreserving_snd.tendsto_ae hS_ae
  filter_upwards [ae_all_iff.mpr hN_ae, hprod_ae] with z hzN hzS
  obtain ⟨N, hN⟩ := mem_iUnion.mp hzS
  have hz := hzN N
  change (univ ×ˢ S N : Set (I × I)).indicator θ.1 z = 0 at hz
  rwa [indicator_of_mem (mk_mem_prod (mem_univ z.1) hN)] at hz

end KernelSubmodule

end KernelSpace

end Papers.arxiv_2106_04394

end
