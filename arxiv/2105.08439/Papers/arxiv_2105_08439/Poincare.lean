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

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2105_08439.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Poincaré Inequalities and Continuous Representatives on `\overset{\circ}{H}^2(0, l)`

This module formalizes the `W^{2,2}(0, l)` norm equivalence, canonical `C¹` representatives,
point evaluation functional `evalAt`, zero-order and first-order Poincaré inequalities, and
interior non-vanishing witnesses on `BeamDeflection l` (`arXiv:2105.08439`).

## Main declarations

* `Papers.arxiv_2105_08439.BeamDeflection.norm_le_toWkp`,
  `Papers.arxiv_2105_08439.BeamDeflection.toWkp_norm_le`,
  `Papers.arxiv_2105_08439.BeamDeflection.toWkpL`: graph-norm equivalence with `W^{2,2}(0, l)`.
* `Papers.arxiv_2105_08439.BeamDeflection.contRep`,
  `Papers.arxiv_2105_08439.BeamDeflection.derivContRep`,
  `Papers.arxiv_2105_08439.BeamDeflection.evalAt`: canonical continuous representatives and
  boundary vanishing.
* `Papers.arxiv_2105_08439.BeamDeflection.integral_deriv_sq_le_poincare`,
  `Papers.arxiv_2105_08439.BeamDeflection.integral_value_sq_le_poincare`,
  `Papers.arxiv_2105_08439.BeamDeflection.toWkp_norm_sq_le_poincare`: Poincaré inequalities.
* `Papers.arxiv_2105_08439.exists_beamDeflection_evalAt_ne_zero`: non-vanishing witness at any
  interior point `x₀ ∈ (0, l)`.

## Source correspondence

* `Asymptotic.tex`:
  * Lemma 1 (``, `lines 295–312`): `BeamDeflection.integral_deriv_sq_le_poincare`,
    `BeamDeflection.integral_value_sq_le_poincare`.

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

section PoincareAndTrace

public section

/-! ### Section 2b: Norm equivalence, continuous representatives, and Poincaré inequalities -/

/-- The `BeamDeflection` norm is bounded above by the `W^{2,2}(0, l)` graph norm. -/
theorem BeamDeflection.norm_le_toWkp {l : ℝ} (u : BeamDeflection l) :
    ‖u‖ ≤ ‖u.toWkp‖ := by
  rw [BeamDeflection.norm_def, BeamDeflection.norm_secondDeriv_eq_norm_iteratedGradient]
  exact Wkp.norm_iteratedGradient_le 1 u.toWkp

/-- The `W^{2,2}(0, l)` norm of `u.toWkp` is controlled by `‖u‖` for every `l : ℝ`. -/
theorem BeamDeflection.toWkp_norm_le {l : ℝ} (u : BeamDeflection l) :
    ‖u.toWkp‖ ≤ Real.sqrt ((2 * max l 0 + 2 * (max l 0) ^ 2) ^ 2 + 1) * ‖u‖ := by
  rcases lt_or_ge 0 l with hl | hnl
  · have hmax : max l 0 = l := max_eq_left hl.le
    have hsq : ‖u.toWkp‖ ^ 2 =
        ‖Wkp.lowerOrder 1 u.toWkp‖ ^ 2 + ‖Wkp.iteratedGradient 1 u.toWkp‖ ^ 2 :=
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u.toWkp
    have hig : ‖Wkp.iteratedGradient 1 u.toWkp‖ = ‖u‖ := by
      rw [← BeamDeflection.norm_secondDeriv_eq_norm_iteratedGradient, ← BeamDeflection.norm_def]
    have hlow : ‖Wkp.lowerOrder 1 u.toWkp‖ ≤ (2 * l + 2 * l ^ 2) * ‖u‖ := by
      have hbd := Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule hl u.toWkp u.mem
      rw [sub_zero, hig] at hbd
      exact hbd
    have hsq_le : ‖u.toWkp‖ ^ 2 ≤ ((2 * l + 2 * l ^ 2) ^ 2 + 1) * ‖u‖ ^ 2 := by
      rw [hsq, hig]
      have hlow_sq : ‖Wkp.lowerOrder 1 u.toWkp‖ ^ 2 ≤ (2 * l + 2 * l ^ 2) ^ 2 * ‖u‖ ^ 2 := by
        calc
          ‖Wkp.lowerOrder 1 u.toWkp‖ ^ 2 ≤ ((2 * l + 2 * l ^ 2) * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlow 2
          _ = (2 * l + 2 * l ^ 2) ^ 2 * ‖u‖ ^ 2 := by ring
      linarith
    rw [hmax, ← Real.sqrt_sq (norm_nonneg u.toWkp), ← Real.sqrt_sq (norm_nonneg u),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsq_le
  · have hu0 : u = 0 := by
      apply BeamDeflection.secondDeriv_injective l
      apply Lp.ext
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact False.elim ((not_lt.mpr hnl) (hx.1.trans hx.2))
    subst hu0
    simp only [BeamDeflection.toWkp_zero, norm_zero, mul_zero, le_refl]

/-- The inclusion `BeamDeflection l →L[ℝ] Wkp volume (beamInterval l) 2 2` as a bounded linear
map. -/
def BeamDeflection.toWkpL (l : ℝ) :
    BeamDeflection l →L[ℝ] Wkp volume (beamInterval l) 2 2 :=
  LinearMap.mkContinuous
    { toFun := BeamDeflection.toWkp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt ((2 * max l 0 + 2 * (max l 0) ^ 2) ^ 2 + 1))
    fun u ↦ BeamDeflection.toWkp_norm_le u

/-- Evaluating `BeamDeflection.toWkpL` recovers `u.toWkp`. -/
theorem BeamDeflection.toWkpL_apply {l : ℝ} (u : BeamDeflection l) :
    BeamDeflection.toWkpL l u = u.toWkp := (rfl)

/-- The continuous linear map taking `u ∈ BeamDeflection l` to its canonical continuous
representative on `[0, l]`. -/
def BeamDeflection.contRepL {l : ℝ} (hl : 0 < l) :
    BeamDeflection l →L[ℝ] C(Icc 0 l, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 u.toWkp)
      map_add' := fun u v ↦ by
        rw [BeamDeflection.toWkp_add, ← Wkp.firstOrder_one (u.toWkp + v.toWkp),
          ← Wkp.firstOrder_one u.toWkp, ← Wkp.firstOrder_one v.toWkp,
          ← Wkp.firstOrderL_apply 1, ← Wkp.firstOrderL_apply 1, ← Wkp.firstOrderL_apply 1,
          map_add, map_add]
      map_smul' := fun c u ↦ by
        rw [BeamDeflection.toWkp_smul, ← Wkp.firstOrder_one (c • u.toWkp),
          ← Wkp.firstOrder_one u.toWkp, ← Wkp.firstOrderL_apply 1,
          ← Wkp.firstOrderL_apply 1, map_smul, map_smul, RingHom.id_apply] }
    (‖W1p.intervalRepresentativeL (p := (2 : ENNReal)) hl‖ * ‖BeamDeflection.toWkpL l‖)
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := (W1p.intervalRepresentativeL (p := (2 : ENNReal)) hl).le_opNorm
        (Wkp.lowerOrder 1 u.toWkp)
      have h2 := Wkp.norm_lowerOrder_le 1 u.toWkp
      have h3 : ‖(BeamDeflection.toWkpL l) u‖ ≤ ‖BeamDeflection.toWkpL l‖ * ‖u‖ :=
        (BeamDeflection.toWkpL l).le_opNorm u
      rw [BeamDeflection.toWkpL_apply] at h3
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm)

/-- The canonical continuous representative of `u ∈ BeamDeflection l` on `[0, l]`. -/
def BeamDeflection.contRep {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) : C(Icc 0 l, ℝ) :=
  BeamDeflection.contRepL hl u

/-- Definitional formula for `BeamDeflection.contRep`. -/
theorem BeamDeflection.contRep_def {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) :
    u.contRep hl = W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 u.toWkp) := (rfl)

/-- The continuous linear map taking `u ∈ BeamDeflection l` to the continuous representative on
`[0, l]` of its weak first derivative. -/
def BeamDeflection.derivContRepL {l : ℝ} (hl : 0 < l) :
    BeamDeflection l →L[ℝ] C(Icc 0 l, ℝ) :=
  (Wkp.derivIntervalRepresentativeL hl).comp (BeamDeflection.toWkpL l)

/-- The continuous representative on `[0, l]` of the first derivative of `u ∈ BeamDeflection l`. -/
def BeamDeflection.derivContRep {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) : C(Icc 0 l, ℝ) :=
  BeamDeflection.derivContRepL hl u

/-- Definitional formula for `BeamDeflection.derivContRep`. -/
theorem BeamDeflection.derivContRep_def {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) :
    u.derivContRep hl = Wkp.derivIntervalRepresentativeL hl u.toWkp := (rfl)

/-- Pointwise evaluation `u ↦ u(x)` at `x ∈ [0, l]` as a continuous linear functional on
`BeamDeflection l`. -/
def BeamDeflection.evalAt {l : ℝ} (hl : 0 < l) (x : Icc 0 l) : BeamDeflection l →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp (BeamDeflection.contRepL hl)

@[simp]
theorem BeamDeflection.evalAt_apply {l : ℝ} (hl : 0 < l) (x : Icc 0 l) (u : BeamDeflection l) :
    u.evalAt hl x = u.contRep hl x := (rfl)

/-- Every `u ∈ BeamDeflection l` vanishes at `x = 0`. -/
@[simp]
theorem BeamDeflection.contRep_zero {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) :
    u.contRep hl ⟨0, left_mem_Icc.2 hl.le⟩ = 0 := by
  rw [BeamDeflection.contRep_def]
  let w : W1p volume (beamInterval l) 2 := Wkp.lowerOrder 1 u.toWkp
  have htr : W1p.intervalTraceL hl w = 0 :=
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl u.mem
  rw [W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.fst htr

/-- Every `u ∈ BeamDeflection l` vanishes at `x = l`. -/
@[simp]
theorem BeamDeflection.contRep_l {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) :
    u.contRep hl ⟨l, right_mem_Icc.2 hl.le⟩ = 0 := by
  rw [BeamDeflection.contRep_def]
  let w : W1p volume (beamInterval l) 2 := Wkp.lowerOrder 1 u.toWkp
  have htr : W1p.intervalTraceL hl w = 0 :=
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl u.mem
  rw [W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.snd htr

/-- Every `u ∈ BeamDeflection l` evaluates to `0` at `x = 0`. -/
theorem BeamDeflection.evalAt_zero {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) :
    u.evalAt hl ⟨0, left_mem_Icc.2 hl.le⟩ = 0 :=
  u.contRep_zero hl

/-- Every `u ∈ BeamDeflection l` evaluates to `0` at `x = l`. -/
theorem BeamDeflection.evalAt_l {l : ℝ} (hl : 0 < l) (u : BeamDeflection l) :
    u.evalAt hl ⟨l, right_mem_Icc.2 hl.le⟩ = 0 :=
  u.contRep_l hl

/-- Classical differentiability of the continuous representative of `u ∈ BeamDeflection l` on
`(0, l)`. -/
theorem BeamDeflection.hasDerivAt_contRep {l : ℝ} (hl : 0 < l) (u : BeamDeflection l)
    {x : ℝ} (hx : x ∈ Ioo 0 l) :
    HasDerivAt (fun t ↦ u.contRep hl (projIcc 0 l hl.le t))
      (u.derivContRep hl ⟨x, Ioo_subset_Icc_self hx⟩) x := by
  simp_rw [BeamDeflection.contRep_def, BeamDeflection.derivContRep_def]
  exact Wkp.hasDerivAt_intervalRepresentativeL hl u.toWkp hx

private lemma sq_intervalIntegral_le {l a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ l)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 l))) :
    (∫ z in a..b, f z) ^ 2 ≤ (b - a) * ∫ z in Ioo 0 l, f z ^ 2 := by
  have hsub : Ioo a b ⊆ Ioo 0 l := fun z hz ↦ ⟨lt_of_le_of_lt ha hz.1, lt_of_lt_of_le hz.2 hb⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hf_sub : MemLp f 2 (volume.restrict (Ioo a b)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1_sub : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo a b)) :=
    memLp_const 1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1_sub hf_sub
  have hlhs : ∫ z in a..b, f z = ∫ z in Ioo a b, (1 : ℝ) * f z := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    simp only [one_mul]
  have h1int : ∫ _ in Ioo a b, (1 : ℝ) ^ 2 = b - a := by
    rw [one_pow, setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul, mul_one]
  have hmono : ∫ z in Ioo a b, f z ^ 2 ≤ ∫ z in Ioo 0 l, f z ^ 2 := by
    have h2 : IntegrableOn (fun z ↦ f z ^ 2) (Ioo 0 l) volume := by
      simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
    exact setIntegral_mono_set h2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hz ↦ hsub hz)
  rw [hlhs]
  calc
    (∫ z in Ioo a b, (1 : ℝ) * f z) ^ 2
        ≤ (∫ _ in Ioo a b, (1 : ℝ) ^ 2) * ∫ z in Ioo a b, f z ^ 2 := hcs
    _ = (b - a) * ∫ z in Ioo a b, f z ^ 2 := by rw [h1int]
    _ ≤ (b - a) * ∫ z in Ioo 0 l, f z ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hab)

/-- **First-order Poincaré inequality on `\overset{\circ}{H}^2(0, l)`**: for `0 < l` and
`u ∈ \overset{\circ}{H}^2(0, l)`,
`∫ x in Ioo 0 l, ‖u'(x)‖ ^ 2 ≤ (l ^ 2 / 2) * ‖u‖ ^ 2`. -/
theorem BeamDeflection.integral_deriv_sq_le_poincare {l : ℝ} (hl : 0 < l)
    (u : BeamDeflection l) :
    ∫ x in Ioo 0 l, ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp) x‖ ^ 2 ≤
      (l ^ 2 / 2) * ‖u‖ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ u.contRep hl (projIcc 0 l hl.le t)
  let G : ℝ → ℝ := fun t ↦ u.derivContRep hl (projIcc 0 l hl.le t)
  have hFcont : ContinuousOn F (Icc 0 l) :=
    ((u.contRep hl).continuous.comp continuous_projIcc).continuousOn
  have hF0l : F 0 = F l := by
    have h0 : F 0 = 0 := by
      simp only [F, projIcc_of_mem hl.le (left_mem_Icc.2 hl.le)]
      exact u.contRep_zero hl
    have hl' : F l = 0 := by
      simp only [F, projIcc_of_mem hl.le (right_mem_Icc.2 hl.le)]
      exact u.contRep_l hl
    exact h0.trans hl'.symm
  have hderiv : ∀ x ∈ Ioo 0 l, HasDerivAt F (G x) x := fun x hx ↦ by
    have hx' := u.hasDerivAt_contRep hl hx
    simpa only [G, projIcc_of_mem hl.le (Ioo_subset_Icc_self hx)] using hx'
  obtain ⟨ζ, hζmem, hζ⟩ := exists_hasDerivAt_eq_zero hl hFcont hF0l hderiv
  have hG_eq : ∀ x ∈ Ioo 0 l, G x = ∫ z in ζ..x, u.secondDeriv z := fun x hx ↦ by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hl
      (Wkp.derivW1pL 0 l 2 u.toWkp) ⟨ζ, Ioo_subset_Icc_self hζmem⟩ ⟨x, Ioo_subset_Icc_self hx⟩
    have hGx : G x = W1p.intervalRepresentativeL hl (Wkp.derivW1pL 0 l 2 u.toWkp)
        ⟨x, Ioo_subset_Icc_self hx⟩ := by
      dsimp only [G]
      rw [projIcc_of_mem hl.le (Ioo_subset_Icc_self hx), BeamDeflection.derivContRep_def,
        Wkp.derivIntervalRepresentativeL_def]
    have hGζ : G ζ = W1p.intervalRepresentativeL hl (Wkp.derivW1pL 0 l 2 u.toWkp)
        ⟨ζ, Ioo_subset_Icc_self hζmem⟩ := by
      dsimp only [G]
      rw [projIcc_of_mem hl.le (Ioo_subset_Icc_self hζmem), BeamDeflection.derivContRep_def,
        Wkp.derivIntervalRepresentativeL_def]
    have hgrad_ae :
        (W1p.gradient (Wkp.derivW1pL 0 l 2 u.toWkp) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
          u.secondDeriv :=
      (Wkp.gradient_derivW1pL_ae u.toWkp).trans u.secondDeriv_ae.symm
    have hint_eq : ∫ z in ζ..x, (W1p.gradient (Wkp.derivW1pL 0 l 2 u.toWkp) : ℝ → ℝ) z =
        ∫ z in ζ..x, u.secondDeriv z := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad_ae
      filter_upwards [hae] with z hz hzI
      have hsub : Ι ζ x ⊆ Ioo 0 l := fun t ht ↦
        have ht' := uIoc_subset_uIcc ht
        ⟨lt_of_lt_of_le (lt_min hζmem.1 hx.1) ht'.1,
          lt_of_le_of_lt ht'.2 (max_lt hζmem.2 hx.2)⟩
      exact hz (hsub hzI)
    calc
      G x = G x - 0 := (sub_zero _).symm
      _ = G x - G ζ := by rw [hζ]
      _ = ∫ z in ζ..x, (W1p.gradient (Wkp.derivW1pL 0 l 2 u.toWkp) : ℝ → ℝ) z := by
        rw [hGx, hGζ, ← hftc]
      _ = ∫ z in ζ..x, u.secondDeriv z := hint_eq
  have hbound : ∀ x ∈ Ioo 0 l, (G x) ^ 2 ≤ |x - ζ| * ‖u‖ ^ 2 := fun x hx ↦ by
    rw [hG_eq x hx, u.norm_sq_eq_setIntegral]
    have hnorm2 : ∫ z in Ioo 0 l, ‖u.secondDeriv z‖ ^ 2 = ∫ z in Ioo 0 l, u.secondDeriv z ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [hnorm2]
    rcases le_or_gt x ζ with hle | hgt
    · rw [intervalIntegral.integral_symm, neg_sq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact sq_intervalIntegral_le hle hx.1.le hζmem.2.le (Lp.memLp u.secondDeriv)
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact sq_intervalIntegral_le hgt.le hζmem.1.le hx.2.le (Lp.memLp u.secondDeriv)
  have hGcont : Continuous G := (u.derivContRep hl).continuous.comp continuous_projIcc
  have hG_int : IntegrableOn (fun x ↦ G x ^ 2) (Ioo 0 l) volume :=
    ((hGcont.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hR_int : IntegrableOn (fun x ↦ |x - ζ| * ‖u‖ ^ 2) (Ioo 0 l) volume :=
    ((((continuous_id.sub continuous_const).abs).mul
      continuous_const).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h1 : ∫ x in Ioo 0 l, ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp) x‖ ^ 2 =
      ∫ x in Ioo 0 l, G x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hl u.toWkp] with x hx
    rw [hx]
    simp [G, BeamDeflection.derivContRep_def, Real.norm_eq_abs, sq_abs]
  have h2 : ∫ x in Ioo 0 l, G x ^ 2 ≤ ∫ x in Ioo 0 l, |x - ζ| * ‖u‖ ^ 2 :=
    setIntegral_mono_on hG_int hR_int measurableSet_Ioo fun x hx ↦ hbound x hx
  have h3 : ∫ x in Ioo 0 l, |x - ζ| * ‖u‖ ^ 2 = (∫ x in 0..l, |x - ζ|) * ‖u‖ ^ 2 := by
    rw [MeasureTheory.integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hl.le]
  have h4 : ∫ x in 0..l, |x - ζ| = ζ ^ 2 / 2 + (l - ζ) ^ 2 / 2 := by
    have hi : Continuous (fun x : ℝ ↦ |x - ζ|) := (continuous_id.sub continuous_const).abs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hi.intervalIntegrable 0 ζ) (hi.intervalIntegrable ζ l)
    have hL : ∫ x in 0..ζ, |x - ζ| = ∫ x in 0..ζ, (ζ - x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hζmem.1.le] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    have hR : ∫ x in ζ..l, |x - ζ| = ∫ x in ζ..l, (x - ζ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hζmem.2.le] at hx
      exact abs_of_nonneg (sub_nonneg.mpr hx.1)
    have hcx1 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 ζ :=
      (continuous_id : Continuous (fun x : ℝ ↦ x)).intervalIntegrable 0 ζ
    have hcx2 : IntervalIntegrable (fun x : ℝ ↦ x) volume ζ l :=
      (continuous_id : Continuous (fun x : ℝ ↦ x)).intervalIntegrable ζ l
    rw [← hsplit, hL, hR, intervalIntegral.integral_sub intervalIntegrable_const hcx1,
      intervalIntegral.integral_sub hcx2 intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id]
    simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  have h5 : ζ ^ 2 / 2 + (l - ζ) ^ 2 / 2 ≤ l ^ 2 / 2 := by
    nlinarith [hζmem.1, hζmem.2]
  rw [h1]
  refine h2.trans ?_
  rw [h3, h4]
  exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)

/-- **Zero-order Poincaré inequality on `\overset{\circ}{H}^2(0, l)`**: for `0 < l` and
`u ∈ \overset{\circ}{H}^2(0, l)`,
`∫ x in Ioo 0 l, ‖u(x)‖ ^ 2 ≤ l ^ 2 * ∫ x in Ioo 0 l, ‖u'(x)‖ ^ 2`. -/
theorem BeamDeflection.integral_value_sq_le_poincare {l : ℝ} (hl : 0 < l)
    (u : BeamDeflection l) :
    ∫ x in Ioo 0 l, ‖Wkp.value 2 u.toWkp x‖ ^ 2 ≤
      l ^ 2 * ∫ x in Ioo 0 l, ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp) x‖ ^ 2 := by
  let w : W1p volume (beamInterval l) 2 := Wkp.lowerOrder 1 u.toWkp
  let F : ℝ → ℝ := fun t ↦ u.contRep hl (projIcc 0 l hl.le t)
  let Igrad : ℝ := ∫ x in Ioo 0 l, ‖W1p.gradient w x‖ ^ 2
  have hIgrad_eq : Igrad = ∫ x in Ioo 0 l, (W1p.gradient w x) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hbound : ∀ x ∈ Ioo 0 l, F x ^ 2 ≤ l * Igrad := fun x hx ↦ by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hl w
      ⟨0, left_mem_Icc.2 hl.le⟩ ⟨x, Ioo_subset_Icc_self hx⟩
    have hFx : F x = W1p.intervalRepresentativeL hl w ⟨x, Ioo_subset_Icc_self hx⟩ := by
      simp only [F, projIcc_of_mem hl.le (Ioo_subset_Icc_self hx), BeamDeflection.contRep_def, w]
    have hF0 : W1p.intervalRepresentativeL hl w ⟨0, left_mem_Icc.2 hl.le⟩ = 0 := by
      simpa only [BeamDeflection.contRep_def, w] using u.contRep_zero hl
    rw [hF0, sub_zero] at hftc
    rw [hFx, ← hftc, hIgrad_eq]
    have hcs := sq_intervalIntegral_le hx.1.le le_rfl hx.2.le (Lp.memLp (W1p.gradient w))
    rw [sub_zero] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hx.2.le (integral_nonneg fun _ ↦ sq_nonneg _))
  have h1 : ∫ x in Ioo 0 l, ‖Wkp.value 2 u.toWkp x‖ ^ 2 = ∫ x in Ioo 0 l, F x ^ 2 := by
    have hae := W1p.value_ae_eq_intervalRepresentativeL hl w
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hval : Wkp.value 2 u.toWkp = W1p.value w := (Wkp.value_lowerOrder_one u.toWkp).symm
    rw [hval, hx]
    simp only [F, BeamDeflection.contRep_def, w, Real.norm_eq_abs, sq_abs]
  have hF_int : IntegrableOn (fun x ↦ F x ^ 2) (Ioo 0 l) volume :=
    (((u.contRep hl).continuous.comp continuous_projIcc).pow
      2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hc_int : IntegrableOn (fun _ : ℝ ↦ l * Igrad) (Ioo 0 l) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h2 : ∫ x in Ioo 0 l, F x ^ 2 ≤ ∫ _ in Ioo 0 l, l * Igrad :=
    setIntegral_mono_on hF_int hc_int measurableSet_Ioo fun x hx ↦ hbound x hx
  have h3 : ∫ _ in Ioo 0 l, l * Igrad = l ^ 2 * Igrad := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hl.le, sub_zero, smul_eq_mul]
    ring
  rw [h1]
  exact h2.trans_eq h3

/-- Sharp Poincaré norm equivalence bound `‖u.toWkp‖ ^ 2 ≤ (l ^ 4 / 2 + l ^ 2 / 2 + 1) * ‖u‖ ^ 2`
for `0 < l`. -/
theorem BeamDeflection.toWkp_norm_sq_le_poincare {l : ℝ} (hl : 0 < l)
    (u : BeamDeflection l) :
    ‖u.toWkp‖ ^ 2 ≤ (l ^ 4 / 2 + l ^ 2 / 2 + 1) * ‖u‖ ^ 2 := by
  let w : W1p volume (beamInterval l) 2 := Wkp.lowerOrder 1 u.toWkp
  have h1 : ‖u.toWkp‖ ^ 2 = ‖w‖ ^ 2 + ‖Wkp.iteratedGradient 1 u.toWkp‖ ^ 2 :=
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u.toWkp
  have h2 : ‖w‖ ^ 2 = ‖Wkp.value 2 u.toWkp‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 := by
    simpa [Wkp.value_lowerOrder_one, w] using
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w
  have hv : ‖Wkp.value 2 u.toWkp‖ ^ 2 = ∫ x in Ioo 0 l, ‖Wkp.value 2 u.toWkp x‖ ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq (Wkp.value 2 u.toWkp)).symm
  have hg : ‖W1p.gradient w‖ ^ 2 = ∫ x in Ioo 0 l, ‖W1p.gradient w x‖ ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq (W1p.gradient w)).symm
  have hp1 := u.integral_deriv_sq_le_poincare hl
  have hp0 := u.integral_value_sq_le_poincare hl
  have hpv : ‖Wkp.value 2 u.toWkp‖ ^ 2 ≤ (l ^ 4 / 2) * ‖u‖ ^ 2 := by
    rw [hv]
    calc
      ∫ x in Ioo 0 l, ‖Wkp.value 2 u.toWkp x‖ ^ 2
          ≤ l ^ 2 * ∫ x in Ioo 0 l, ‖W1p.gradient w x‖ ^ 2 := hp0
      _ ≤ l ^ 2 * ((l ^ 2 / 2) * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
      _ = (l ^ 4 / 2) * ‖u‖ ^ 2 := by ring
  have hpg : ‖W1p.gradient w‖ ^ 2 ≤ (l ^ 2 / 2) * ‖u‖ ^ 2 := by
    rw [hg]; exact hp1
  have hig : ‖Wkp.iteratedGradient 1 u.toWkp‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← BeamDeflection.norm_secondDeriv_eq_norm_iteratedGradient, ← BeamDeflection.norm_def]
  rw [h1, h2, hig]
  linarith

/-- For any interior point `x₀ ∈ (0, l)`, there exists a simply supported deflection `u` with
`u(x₀) ≠ 0` (explicitly via the quadratic function `x ↦ x * (l - x)`). -/
theorem exists_beamDeflection_evalAt_ne_zero {l : ℝ} (hl : 0 < l) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 l) :
    ∃ u : BeamDeflection l, u.evalAt hl ⟨x₀, Ioo_subset_Icc_self hx₀⟩ ≠ 0 := by
  let f : ℝ → ℝ := fun x ↦ x * (l - x)
  have hf_cont : Continuous f := continuous_id.mul (continuous_const.sub continuous_id)
  have hf_diff : ContDiff ℝ 2 f := contDiff_id.mul (contDiff_const.sub contDiff_id)
  have hf'_cont : Continuous (deriv f) := hf_diff.continuous_deriv (by norm_num)
  have hf''_cont : Continuous (iteratedDeriv 2 f) := by
    have h1 : ContDiff ℝ 1 (deriv f) := hf_diff.deriv' (n := 1)
    have h2 : Continuous (deriv (deriv f)) := h1.continuous_deriv le_rfl
    refine h2.congr fun x ↦ ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h0 : MemLp f 2 (volume.restrict (Ioo 0 l)) :=
    hf_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have h1 : MemLp (deriv f) 2 (volume.restrict (Ioo 0 l)) :=
    hf'_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have h2 : MemLp (iteratedDeriv 2 f) 2 (volume.restrict (Ioo 0 l)) :=
    hf''_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨w, hw_val, -, -⟩ := Wkp.exists_two_of_contDiffOn hf_diff.contDiffOn h0 h1 h2
  let w1 : W1p volume (beamInterval l) 2 := Wkp.lowerOrder 1 w
  have hrep : W1p.intervalRepresentativeL hl w1 =
      ⟨fun x : Icc 0 l ↦ f x.1, hf_cont.comp continuous_subtype_val⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hl w1 _).2
    have hval : W1p.value w1 = Wkp.value 2 w := Wkp.value_lowerOrder_one w
    rw [hval]
    filter_upwards [hw_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]
    simp [projIcc_of_mem hl.le (Ioo_subset_Icc_self hxI)]
  have hw1_mem : w1 ∈ w1p0Submodule volume (beamInterval l) 2 := by
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hl,
      W1p.intervalTraceL_apply, hrep]
    apply Prod.ext <;> simp [f]
  refine ⟨⟨w, hw1_mem⟩, ?_⟩
  rw [BeamDeflection.evalAt_apply, BeamDeflection.contRep_def]
  change (W1p.intervalRepresentativeL hl w1) ⟨x₀, Ioo_subset_Icc_self hx₀⟩ ≠ 0
  rw [hrep]
  simp only [ContinuousMap.coe_mk, f]
  exact mul_ne_zero hx₀.1.ne' (sub_pos.mpr hx₀.2).ne'

end

end PoincareAndTrace

end Papers.arxiv_2105_08439

end
