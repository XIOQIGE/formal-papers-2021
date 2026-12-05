module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Wang, "Some estimates of the
   generalized beukers integral with techniques of partial fraction decomposition",
   arXiv:2101.11396, https://arxiv.org/abs/2101.11396. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2101_11396.DilogarithmKernels
public import Papers.arxiv_2101_11396.IntegralSeries
public import Papers.arxiv_2101_11396.ZetaFiveAnalytic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact Relation and Two-Sided Bounds for the Generalized Beukers $\zeta(5)$ Integral

This module completes the formalization of Section 4 of Xiaowei Wang, *Some estimates of the
generalized beukers integral with techniques of partial fraction decomposition* (`arXiv:2101.11396`)
under standard Lean axioms:

1. **Exact relation between $R_2(n)$, $J_3(n)$, and Beukers' $\zeta(3)$ integral $B_n$**:
   - Double-integral representation
     $B_n = -\int_{(0,1)^2} \frac{\log(x y)\, P_n(x) P_n(y)}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y$,
   - Repaired Section 4 identity $6 R_2(n) = J_3(n) + 4 \pi^2 B_n$ for all $n \in \mathbb{N}$,
   - Strict inequality $J_3(n) < 6 R_2(n)$ (and $J_3(n) \ne 6 R_2(n)$) for all $n \in \mathbb{N}$.
2. **Unconditional Section 4 main theorem**:
   $$\frac{6}{(n + 1)^4} \le J_3(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$$
   for all integers $n \ge 1$.

## Main declarations

* `Papers.«arxiv-2101.11396».beukersZetaThreeIntegral_eq_double_integral`
* `Papers.«arxiv-2101.11396».six_mul_auxIntegralR2_eq`
* `Papers.«arxiv-2101.11396».zetaFiveApproxIntegral_lt_six_mul_auxIntegralR2`
* `Papers.«arxiv-2101.11396».zetaFiveApproxIntegral_ne_six_mul_auxIntegralR2`
* `Papers.«arxiv-2101.11396».zetaFiveApproxIntegral_le`
* `Papers.«arxiv-2101.11396».zetaFiveApproxIntegral_ge`
* `Papers.«arxiv-2101.11396».zetaFiveApproxIntegral_bounds`
-/

public section

namespace Papers.arxiv_2101_11396

open Filter Finset MeasureTheory Set
open scoped Topology Interval

private noncomputable abbrev unitIoo : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hb0 zero_le_one).trans_eq (mul_one 1)

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
  simpa using (hasDerivAt_id u).const_sub 1

private lemma hasDerivAt_one_sub_mul (c u : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) u := by
  simpa using ((hasDerivAt_id u).const_mul c).const_sub 1

/-! ### 3. Double-Integral Representation of $B_n$ and Exact Section 4 Identity -/

private lemma ae_unitIoo_prod2 :
    ∀ᵐ xy : ℝ × ℝ ∂(unitIoo.prod unitIoo),
      xy.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ xy.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [unitIoo]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma ae_unitIoo_prod3 :
    ∀ᵐ w : ℝ × (ℝ × ℝ) ∂(unitIoo.prod (unitIoo.prod unitIoo)),
      w.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.2.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [unitIoo]
  rw [Measure.prod_restrict, Measure.prod_restrict,
    ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  exact (ae_restrict_mem (measurableSet_Ioo.prod
    (measurableSet_Ioo.prod measurableSet_Ioo))).mono fun _ hw ↦ ⟨hw.1, hw.2.1, hw.2.2⟩

private lemma ae_unitIoo_prod3' :
    ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((unitIoo.prod unitIoo).prod unitIoo),
      (p.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2 ∈ Set.Ioo (0 : ℝ) 1) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [unitIoo]
  rw [Measure.prod_restrict, Measure.prod_restrict,
    ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  exact (ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod
    measurableSet_Ioo)).mono fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2⟩, hp.2⟩

private lemma ae_unitIoo_prod4 :
    ∀ᵐ w : (ℝ × ℝ) × (ℝ × ℝ) ∂((unitIoo.prod unitIoo).prod (unitIoo.prod unitIoo)),
      (w.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.1.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
        (w.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.2.2 ∈ Set.Ioo (0 : ℝ) 1) := by
  dsimp only [unitIoo]
  rw [Measure.prod_restrict, Measure.prod_restrict,
    ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  exact (ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod
    (measurableSet_Ioo.prod measurableSet_Ioo))).mono fun _ hw ↦
      ⟨⟨hw.1.1, hw.1.2⟩, ⟨hw.2.1, hw.2.2⟩⟩

private noncomputable def fin3Chart : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm

private noncomputable def fin4Chart : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  (MeasurableEquiv.prodAssoc).trans <|
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) fin3Chart).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).symm

@[simp] private lemma fin3Chart_zero (x y s : ℝ) : fin3Chart (x, (y, s)) 0 = x := by
  simp [fin3Chart, MeasurableEquiv.prodCongr]
@[simp] private lemma fin3Chart_one (x y s : ℝ) : fin3Chart (x, (y, s)) 1 = y := by
  simp [fin3Chart, MeasurableEquiv.prodCongr]
@[simp] private lemma fin3Chart_two (x y s : ℝ) : fin3Chart (x, (y, s)) 2 = s := by
  simp [fin3Chart, MeasurableEquiv.prodCongr]; rfl
@[simp] private lemma fin4Chart_zero (x y s u : ℝ) : fin4Chart ((x, y), (s, u)) 0 = x := by
  simp [fin4Chart, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc]
@[simp] private lemma fin4Chart_one (x y s u : ℝ) : fin4Chart ((x, y), (s, u)) 1 = y := by
  simp [fin4Chart, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc]
@[simp] private lemma fin4Chart_two (x y s u : ℝ) : fin4Chart ((x, y), (s, u)) 2 = s := by
  simp [fin4Chart, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc]; rfl
@[simp] private lemma fin4Chart_three (x y s u : ℝ) : fin4Chart ((x, y), (s, u)) 3 = u := by
  simp [fin4Chart, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc]; rfl

private lemma measurePreserving_fin3Chart :
    MeasurePreserving fin3Chart (unitIoo.prod (unitIoo.prod unitIoo))
      (Measure.pi (fun _ : Fin 3 ↦ unitIoo)) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ unitIoo) 0).symm).comp
    ((MeasurePreserving.id unitIoo).prod
      (((measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ unitIoo) 0).symm).comp
        ((MeasurePreserving.id unitIoo).prod
          (measurePreserving_piUnique (fun _ : Fin 1 ↦ unitIoo)).symm)))

private lemma integral_pi_fin3_eq' (F : (Fin 3 → ℝ) → ℝ) :
    ∫ q in Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1), F q =
      ∫ w : ℝ × (ℝ × ℝ), F (fin3Chart w) ∂(unitIoo.prod (unitIoo.prod unitIoo)) := by
  rw [volume_pi, Measure.restrict_pi_pi, ← measurePreserving_fin3Chart.integral_comp']

private lemma integral_pi_fin4_eq' (F : (Fin 4 → ℝ) → ℝ) :
    ∫ q in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1), F q =
      ∫ w : (ℝ × ℝ) × (ℝ × ℝ), F (fin4Chart w)
        ∂((unitIoo.prod unitIoo).prod (unitIoo.prod unitIoo)) := by
  have mp4 : MeasurePreserving fin4Chart
      ((unitIoo.prod unitIoo).prod (unitIoo.prod unitIoo)) (Measure.pi (fun _ : Fin 4 ↦ unitIoo)) :=
    (((measurePreserving_piFinSuccAbove (fun _ : Fin 4 ↦ unitIoo) 0).symm).comp
      ((MeasurePreserving.id unitIoo).prod measurePreserving_fin3Chart)).comp
      (MeasureTheory.measurePreserving_prodAssoc unitIoo unitIoo (unitIoo.prod unitIoo))
  rw [volume_pi, Measure.restrict_pi_pi, ← mp4.integral_comp']

private noncomputable def mobiusChart (f w : ℝ) : ℝ := (1 - w) / (1 - f * w)

private lemma mobiusChart_mem_Ioo {f w : ℝ} (hf : f < 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    mobiusChart f w ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 - f * w := by nlinarith [hw.1, hw.2]
  exact ⟨div_pos (sub_pos.mpr hw.2) hden, (div_lt_one hden).mpr (by nlinarith [hw.1])⟩

private lemma mobiusChart_involutive {f w : ℝ} (hf : f < 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    mobiusChart f (mobiusChart f w) = w := by
  have hden : 1 - f * w ≠ 0 := (by nlinarith [hw.1, hw.2] : 0 < 1 - f * w).ne'
  have hden' : 1 - w * f ≠ 0 := by rw [mul_comm]; exact hden
  dsimp [mobiusChart]
  rw [show 1 - f * ((1 - w) / (1 - f * w)) = (1 - f) / (1 - f * w) by
    field_simp [hden, hden']; ring]
  field_simp [hden, hden', (sub_pos.mpr hf).ne']; ring

private lemma log_mobiusChart_ratio {f w : ℝ} (hf : f < 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (mobiusChart f w / (1 - mobiusChart f w)) =
      -Real.log (w / (1 - w)) - Real.log (1 - f) := by
  have hw0 := hw.1.ne'; have h1w := (sub_pos.mpr hw.2).ne'; have h1f := (sub_pos.mpr hf).ne'
  have hdw : 1 - f * w ≠ 0 := (by nlinarith [hw.1, hw.2] : 0 < 1 - f * w).ne'
  have hdw' : 1 - w * f ≠ 0 := by rw [mul_comm]; exact hdw
  have hwwf : w - w * f ≠ 0 := by
    rw [show w - w * f = w * (1 - f) by ring]; exact mul_ne_zero hw0 h1f
  dsimp [mobiusChart]
  rw [show ((1 - w) / (1 - f * w)) / (1 - (1 - w) / (1 - f * w)) =
      ((w / (1 - w)) * (1 - f))⁻¹ by field_simp [hdw, hdw', hwwf, hw0, h1w, h1f]; ring,
    Real.log_inv, Real.log_mul (div_pos hw.1 (sub_pos.mpr hw.2)).ne' h1f]; ring

private lemma integral_Ioo_eq_mobiusChart {f : ℝ} (hf : f < 1) (g : ℝ → ℝ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, g s =
      ∫ w in Set.Ioo (0 : ℝ) 1, ((1 - f) / (1 - f * w) ^ 2) * g (mobiusChart f w) := by
  have himg : mobiusChart f '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s; exact ⟨by rintro ⟨w, hw, rfl⟩; exact mobiusChart_mem_Ioo hf hw,
      fun hs ↦ ⟨mobiusChart f s, mobiusChart_mem_Ioo hf hs, mobiusChart_involutive hf hs⟩⟩
  have hd : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (mobiusChart f) (-(1 - f) / (1 - f * w) ^ 2) (Set.Ioo 0 1) w := by
    intro w hw; have hden : 1 - f * w ≠ 0 := (by nlinarith [hw.1, hw.2] : 0 < 1 - f * w).ne'
    exact (((hasDerivAt_one_sub w).div (hasDerivAt_one_sub_mul f w) hden).congr_deriv
      (by ring)).hasDerivWithinAt
  have hinj : InjOn (mobiusChart f) (Set.Ioo (0 : ℝ) 1) := fun _ hw₁ _ hw₂ h ↦ by
    have := congr_arg (mobiusChart f) h
    rwa [mobiusChart_involutive hf hw₁, mobiusChart_involutive hf hw₂] at this
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have h1f : 0 < 1 - f := sub_pos.mpr hf; have hden : 0 < 1 - f * w := by nlinarith [hw.1, hw.2]
  simp only [smul_eq_mul, neg_div, abs_neg, abs_of_pos (div_pos h1f (sq_pos_of_pos hden))]

private lemma integrableOn_mul_log_ratio_div_one_sub {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    IntegrableOn (fun r : ℝ ↦ f * Real.log (r / (1 - r)) / (1 - f * r))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  refine ((integrableOn_log_ratio_sq_and_integral.1.add
    (integrableOn_const (C := 1) (hs := by simp))).const_mul (f / (1 - f))).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hden : 0 < 1 - f * r := by nlinarith [hr.1, hr.2]
  have hden_ge : 1 - f ≤ 1 - f * r := by nlinarith [hr.1, hr.2]
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hf0, abs_of_pos hden]
  have habs_le : |Real.log (r / (1 - r))| ≤ (Real.log (r / (1 - r))) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|Real.log (r / (1 - r))| - 1), sq_abs (Real.log (r / (1 - r)))]
  calc f * |Real.log (r / (1 - r))| / (1 - f * r)
      ≤ f * ((Real.log (r / (1 - r))) ^ 2 + 1) / (1 - f) := by gcongr
    _ = f / (1 - f) * ((Real.log (r / (1 - r))) ^ 2 + 1) := by ring

private lemma integral_mul_log_ratio_div_one_sub_mul_Ioo {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    2 * ∫ r in Set.Ioo (0 : ℝ) 1, f * Real.log (r / (1 - r)) / (1 - f * r) =
      (Real.log (1 - f)) ^ 2 := by
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  have hint_c : IntegrableOn (fun w : ℝ ↦ (-Real.log (1 - f)) * (f / (1 - f * w)))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (ContinuousOn.integrableOn_Icc (continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun w hw ↦ (by nlinarith [hw.1, hw.2] : 0 < 1 - f * w).ne'))).mono_set
      Set.Ioo_subset_Icc_self
  have hpoint : EqOn
      (fun w : ℝ ↦ ((1 - f) / (1 - f * w) ^ 2) *
        (f * Real.log (mobiusChart f w / (1 - mobiusChart f w)) / (1 - f * mobiusChart f w)))
      (fun w : ℝ ↦ (-Real.log (1 - f)) * (f / (1 - f * w)) -
        f * Real.log (w / (1 - w)) / (1 - f * w)) (Set.Ioo 0 1) := by
    intro w hw; dsimp only; rw [log_mobiusChart_ratio hf1 hw]; dsimp only [mobiusChart]
    have hden : 1 - f * w ≠ 0 := (by nlinarith [hw.1, hw.2] : 0 < 1 - f * w).ne'
    have hden' : 1 - w * f ≠ 0 := by rw [mul_comm]; exact hden
    generalize Real.log (w / (1 - w)) = Lw; generalize Real.log (1 - f) = Lf
    field_simp [hden, hden', h1f.ne']
    have hden2 : 1 - f * w - f * (1 - w) = 1 - f := by ring
    rw [hden2, mul_div_cancel_left₀ _ h1f.ne']; ring
  have hinv := integral_Ioo_eq_mobiusChart hf1
    (fun r : ℝ ↦ f * Real.log (r / (1 - r)) / (1 - f * r))
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint,
    integral_sub hint_c (integrableOn_mul_log_ratio_div_one_sub hf0 hf1), integral_const_mul,
    show (∫ w in Set.Ioo (0 : ℝ) 1, f / (1 - f * w)) =
      f * ∫ w in Set.Ioo (0 : ℝ) 1, 1 / (1 - f * w) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
    integral_one_div_one_sub_mul_Ioo hf0 hf1] at hinv
  have hmul_f : f * (-Real.log (1 - f) / f) = -Real.log (1 - f) := by field_simp [hf0.ne']
  rw [hmul_f] at hinv
  linarith [show (-Real.log (1 - f)) * (-Real.log (1 - f)) = (Real.log (1 - f)) ^ 2 by ring]

private lemma mobiusChart_kernel_identity (n : ℕ) {f v z : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ((mobiusChart f v) ^ n * (1 - mobiusChart f z) ^ n /
        (1 - f * mobiusChart f v) ^ (n + 1)) *
      (Real.log (mobiusChart f v * (1 - mobiusChart f z) /
        (mobiusChart f z * (1 - mobiusChart f v))) /
          (mobiusChart f v - mobiusChart f z)) *
      ((1 - f) / (1 - f * v) ^ 2) * ((1 - f) / (1 - f * z) ^ 2) =
    ((1 - v) ^ n * z ^ n / (1 - f * z) ^ (n + 1)) *
      (Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)) := by
  have _ := hf0; have h1f : 1 - f ≠ 0 := (sub_pos.mpr hf1).ne'
  have hdv : 1 - f * v ≠ 0 := (by nlinarith [hv.1, hv.2] : 0 < 1 - f * v).ne'
  have hdv' : 1 - v * f ≠ 0 := by rw [mul_comm]; exact hdv
  have hdz : 1 - f * z ≠ 0 := (by nlinarith [hz.1, hz.2] : 0 < 1 - f * z).ne'
  have hdz' : 1 - z * f ≠ 0 := by rw [mul_comm]; exact hdz
  have h1mv : 1 - mobiusChart f v = v * (1 - f) / (1 - f * v) := by
    dsimp [mobiusChart]; field_simp [hdv, hdv']; ring
  have h1mz : 1 - mobiusChart f z = z * (1 - f) / (1 - f * z) := by
    dsimp [mobiusChart]; field_simp [hdz, hdz']; ring
  have h1fv : 1 - f * mobiusChart f v = (1 - f) / (1 - f * v) := by
    dsimp [mobiusChart]; field_simp [hdv, hdv']; ring
  have hratio : mobiusChart f v * (1 - mobiusChart f z) /
      (mobiusChart f z * (1 - mobiusChart f v)) = (v * (1 - z) / (z * (1 - v)))⁻¹ := by
    rw [h1mv, h1mz]; dsimp [mobiusChart]
    field_simp [hdv, hdv', hdz, hdz', h1f, hv.1.ne', hz.1.ne',
      (sub_pos.mpr hv.2).ne', (sub_pos.mpr hz.2).ne']
  have hsub : mobiusChart f v - mobiusChart f z =
      -(1 - f) * (v - z) / ((1 - f * v) * (1 - f * z)) := by
    dsimp [mobiusChart]; field_simp [hdv, hdv', hdz, hdz']; ring
  rw [hratio, Real.log_inv, hsub, h1mz, h1fv]; dsimp [mobiusChart]
  generalize Real.log (v * (1 - z) / (z * (1 - v))) = L
  generalize 1 - f = A at h1f ⊢; generalize 1 - f * v = B at hdv ⊢
  generalize 1 - f * z = C at hdz ⊢
  rw [div_pow, div_pow, mul_pow z A, div_pow, pow_succ C n, pow_succ A n, pow_succ B n]
  field_simp [h1f, hdv, hdz]

private lemma logRatioKernel_nonneg_and_le_rpow {v z : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Real.log (v * (1 - z) / (z * (1 - v))) / (v - z) ∧
      Real.log (v * (1 - z) / (z * (1 - v))) / (v - z) ≤
        v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-1 / 2 : ℝ) *
          (z ^ (-1 / 2 : ℝ) * (1 - z) ^ (-1 / 2 : ℝ)) := by
  have hv0 := hv.1; have hz0 := hz.1; have h1v := sub_pos.mpr hv.2; have h1z := sub_pos.mpr hz.2
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy z v with hzv | rfl | hvz
    · exact div_nonneg (Real.log_nonneg ((one_lt_div (mul_pos hz0 h1v)).mpr (by nlinarith)).le)
        (sub_nonneg.mpr hzv.le)
    · simp
    · exact div_nonneg_of_nonpos (Real.log_nonpos (by positivity)
        ((div_lt_one (mul_pos hz0 h1v)).mpr (by nlinarith)).le) (sub_nonpos.mpr hvz.le)
  · rw [show v - z = v * (1 - z) - z * (1 - v) by ring]
    refine (log_div_sub_le_inv_sqrt (mul_pos hv0 h1z) (mul_pos hz0 h1v)).trans_eq ?_
    have hinv_sqrt : ∀ {w : ℝ}, 0 < w → (Real.sqrt w)⁻¹ = w ^ (-1 / 2 : ℝ) := fun hw ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hw.le]; ring_nf
    rw [one_div, show v * (1 - z) * (z * (1 - v)) = v * (1 - v) * (z * (1 - z)) by ring,
      hinv_sqrt (mul_pos (mul_pos hv0 h1v) (mul_pos hz0 h1z)),
      Real.mul_rpow (mul_nonneg hv0.le h1v.le) (mul_nonneg hz0.le h1z.le),
      Real.mul_rpow hv0.le h1v.le, Real.mul_rpow hz0.le h1z.le]

private lemma rpow_neg_quarter_mul_neg_half {w : ℝ} (hw : 0 < w) :
    w ^ (-1 / 4 : ℝ) * w ^ (-1 / 2 : ℝ) = w ^ (-3 / 4 : ℝ) := by
  rw [← Real.rpow_add hw]; norm_num

private lemma rpow_neg_half_le_neg_three_quarter {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    w ^ (-1 / 2 : ℝ) ≤ w ^ (-3 / 4 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num)

private lemma one_sub_pow_le_one (n : ℕ) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - w) ^ n ≤ 1 :=
  pow_le_one₀ (sub_pos.mpr hw.2).le (sub_le_self 1 hw.1.le)

private lemma integrable_unitIoo_rpow' {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Integrable (fun t : ℝ ↦ t ^ a * (1 - t) ^ b) unitIoo :=
  integrableOn_canonicalIntegral (f := 0) (a := a) (b := b) (m := 0) zero_lt_one ha hb |>.congr_fun
    (fun t _ ↦ by simp) measurableSet_Ioo

private lemma one_sub_mul_pos {x y s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - (1 - x * y) * s := by
  have := mul_pos (mul_pos hx.1 hy.1) hs.1; have := sub_pos.mpr hs.2; linarith

private lemma rpow_mul_one_sub_le_one_sub_mul {a b x y s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (x * y) ^ a * (1 - s) ^ b ≤ 1 - (1 - x * y) * s := by
  have hden := one_sub_mul_pos hx hy hs
  have hxy1 : x * y ≤ 1 := mul_le_one' hx.2.le hy.1.le hy.2.le
  have h1 : (x * y) ^ a ≤ (1 - (1 - x * y) * s) ^ a := Real.rpow_le_rpow
    (mul_nonneg hx.1.le hy.1.le)
    (by linarith [mul_nonneg (sub_nonneg.mpr hxy1) (sub_pos.mpr hs.2).le,
      show 1 - (1 - x * y) * s - x * y = (1 - x * y) * (1 - s) by ring]) ha
  have h2 : (1 - s) ^ b ≤ (1 - (1 - x * y) * s) ^ b := Real.rpow_le_rpow
    (sub_pos.mpr hs.2).le
    (by linarith [mul_pos (mul_pos hx.1 hy.1) hs.1,
      show 1 - (1 - x * y) * s - (1 - s) = x * y * s by ring]) hb
  exact (mul_le_mul h1 h2 (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    (Real.rpow_nonneg hden.le _)).trans_eq (by rw [← Real.rpow_add hden, hab, Real.rpow_one])

private lemma inv_one_sub_mul_le_rpow {x y s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (1 - (1 - x * y) * s) ≤
      x ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ)) := by
  have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1; have h1s := sub_pos.mpr hs.2
  have hle : (x * y * s) ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ) ≤ 1 - (1 - x * y) * s :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_right (by positivity) hs.2.le) (by norm_num)) (by positivity)).trans
      (rpow_mul_one_sub_le_one_sub_mul (by norm_num) (by norm_num) (by norm_num) hx hy hs)
  refine (one_div_le_one_div_of_le (by positivity) hle).trans_eq ?_
  rw [one_div, Real.mul_rpow (by positivity) hs0.le, Real.mul_rpow hx0.le hy0.le,
    mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hx0.le, ← Real.rpow_neg hy0.le,
    ← Real.rpow_neg hs0.le, ← Real.rpow_neg h1s.le]; norm_num; ring

private lemma inv_one_sub_mul_le_rpow34 {x y z : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    1 / (1 - (1 - x * y) * z) ≤
      x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - z) ^ (-1 / 4 : ℝ) := by
  have hx0 := hx.1; have hy0 := hy.1; have h1z := sub_pos.mpr hz.2
  refine (one_div_le_one_div_of_le (by positivity) (rpow_mul_one_sub_le_one_sub_mul
    (a := 3 / 4) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hx hy hz)).trans_eq ?_
  rw [one_div, Real.mul_rpow hx0.le hy0.le, mul_inv, mul_inv,
    ← Real.rpow_neg hx0.le, ← Real.rpow_neg hy0.le, ← Real.rpow_neg h1z.le]; norm_num

private lemma xyz_pow_le_one_sub_mul_pow (n : ℕ) {x y z : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ n * y ^ n * z ^ n ≤ (1 - (1 - x * y) * z) ^ n := by
  have hx0 := hx.1; have hy0 := hy.1; have hz0 := hz.1
  have hxy1 : x * y ≤ 1 := by nlinarith [hx.2, hy.2]
  rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [hz.2]) n

private lemma integrable_unitIoo_prod3_of_bound {g : ℝ × (ℝ × ℝ) → ℝ} (C : ℝ) (hm : Measurable g)
    (hb : ∀ x y s : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
      s ∈ Set.Ioo (0 : ℝ) 1 →
      |g (x, (y, s))| ≤ C * (x ^ (-1 / 2 : ℝ) * (y ^ (-1 / 2 : ℝ) *
        (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ))))) :
    Integrable g (unitIoo.prod (unitIoo.prod unitIoo)) := by
  have h1d : Integrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) unitIoo := by
    simpa using integrable_unitIoo_rpow' (a := -1 / 2) (b := 0) (by norm_num) (by norm_num)
  have h1ds := integrable_unitIoo_rpow' (a := -1 / 2) (b := -1 / 2) (by norm_num) (by norm_num)
  refine ((h1d.mul_prod (h1d.mul_prod h1ds)).const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_unitIoo_prod3] with ⟨x, y, s⟩ ⟨hx, hy, hs⟩; exact hb x y s hx hy hs

private lemma integrable_unitIoo_prod4_of_bound {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (C : ℝ)
    (hm : Measurable g)
    (hb : ∀ x y v z : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
      v ∈ Set.Ioo (0 : ℝ) 1 → z ∈ Set.Ioo (0 : ℝ) 1 →
      |g ((x, y), (v, z))| ≤ C * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) *
        ((v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-3 / 4 : ℝ)) *
          (z ^ (-1 / 2 : ℝ) * (1 - z) ^ (-3 / 4 : ℝ))))) :
    Integrable g ((unitIoo.prod unitIoo).prod (unitIoo.prod unitIoo)) := by
  have h1d : Integrable (fun t : ℝ ↦ t ^ (-3 / 4 : ℝ)) unitIoo := by
    simpa using integrable_unitIoo_rpow' (a := -3 / 4) (b := 0) (by norm_num) (by norm_num)
  have h1dvz := integrable_unitIoo_rpow' (a := -1 / 2) (b := -3 / 4) (by norm_num) (by norm_num)
  refine (((h1d.mul_prod h1d).mul_prod (h1dvz.mul_prod h1dvz)).const_mul C).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_unitIoo_prod4] with ⟨⟨x, y⟩, ⟨v, z⟩⟩ ⟨⟨hx, hy⟩, ⟨hv, hz⟩⟩
  exact hb x y v z hx hy hv hz

@[local fun_prop]
private lemma measurable_shiftedLegendreReal (n : ℕ) : Measurable (shiftedLegendreReal n) := by
  simpa only [shiftedLegendreReal_def] using
    ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).continuous.measurable

private lemma exists_bound_shiftedLegendreReal (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, |shiftedLegendreReal n t| ≤ M := by
  let P : Polynomial ℝ := (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ ↦ P.eval t) P.continuous.continuousOn
  refine ⟨M, (norm_nonneg (P.eval 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩), fun t ht ↦ ?_⟩
  simpa only [shiftedLegendreReal_apply, P, Real.norm_eq_abs] using
    hM t (Set.Ioo_subset_Icc_self ht)

private lemma integral_Ioo_shiftedLegendre_eq (n : ℕ) (C : ℝ) {c r : ℝ}
    (hc : 0 ≤ c) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in Set.Ioo (0 : ℝ) 1, C * shiftedLegendreReal n x / (1 - (1 - c * x) * r)) =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        C * (x ^ n * (1 - x) ^ n * c ^ n * r ^ n) / (1 - (1 - c * x) * r) ^ (n + 1) := by
  have ha : 0 < 1 - r := sub_pos.mpr hr.2; have hb : 0 ≤ c * r := mul_nonneg hc hr.1.le
  have hl : (∫ x in Set.Ioo (0 : ℝ) 1, C * shiftedLegendreReal n x / (1 - (1 - c * x) * r)) =
      C * ∫ x in Set.Ioo (0 : ℝ) 1, shiftedLegendreReal n x / ((1 - r) + (c * r) * x) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show (1 - r) + (c * r) * x = 1 - (1 - c * x) * r by ring]; ring
  have hr_eq : (∫ x in Set.Ioo (0 : ℝ) 1,
      C * (x ^ n * (1 - x) ^ n * c ^ n * r ^ n) / (1 - (1 - c * x) * r) ^ (n + 1)) =
      C * ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ n * (1 - x) ^ n * (c * r) ^ n / ((1 - r) + (c * r) * x) ^ (n + 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show (1 - r) + (c * r) * x = 1 - (1 - c * x) * r by ring, mul_pow]; ring
  rw [hl, hr_eq, integral_shiftedLegendreReal_div_linear n ha hb]

private lemma xyzs_pow_div_one_sub_mul_le (n : ℕ) {x y s : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ n * (1 - x) ^ n * y ^ n * s ^ n / (1 - (1 - x * y) * s) ^ (n + 1) ≤
      x ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ)) := by
  have hden := one_sub_mul_pos hx hy hs
  have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1; have h1x := sub_pos.mpr hx.2
  have hpow_nn : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * s ^ n := by positivity
  have hpow : x ^ n * (1 - x) ^ n * y ^ n * s ^ n ≤ (1 - (1 - x * y) * s) ^ n := by
    have h1 := mul_le_mul (xyz_pow_le_one_sub_mul_pow n hx hy hs)
      (one_sub_pow_le_one n hx) (by positivity) (by positivity)
    linarith [show (x ^ n * y ^ n * s ^ n) * (1 - x) ^ n =
      x ^ n * (1 - x) ^ n * y ^ n * s ^ n by ring, mul_one ((1 - (1 - x * y) * s) ^ n)]
  have hfrac : x ^ n * (1 - x) ^ n * y ^ n * s ^ n /
      (1 - (1 - x * y) * s) ^ (n + 1) ≤ 1 / (1 - (1 - x * y) * s) := by
    rw [div_le_div_iff₀ (pow_pos hden _) hden, pow_succ]; nlinarith [hden, hpow_nn]
  exact hfrac.trans (inv_one_sub_mul_le_rpow hx hy hs)

private noncomputable def beukers3Kernel (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  w.1 ^ n * (1 - w.1) ^ n * w.2.1 ^ n * (1 - w.2.1) ^ n * w.2.2 ^ n * (1 - w.2.2) ^ n /
    (1 - (1 - w.1 * w.2.1) * w.2.2) ^ (n + 1)

private lemma integrable_beukers3Kernel (n : ℕ) :
    Integrable (beukers3Kernel n) (unitIoo.prod (unitIoo.prod unitIoo)) := by
  refine integrable_unitIoo_prod3_of_bound 1 (by unfold beukers3Kernel; fun_prop)
    fun x y s hx hy hs ↦ ?_
  have hden := one_sub_mul_pos hx hy hs
  have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1
  have h1x := sub_pos.mpr hx.2; have h1y := sub_pos.mpr hy.2; have h1s := sub_pos.mpr hs.2
  have hnum_nn : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - s) ^ n := by
    positivity
  dsimp [beukers3Kernel]; rw [abs_div, abs_of_nonneg hnum_nn, abs_of_pos (pow_pos hden _), one_mul]
  have hys := mul_le_one' (one_sub_pow_le_one n hy) (by positivity) (one_sub_pow_le_one n hs)
  have hle1 : x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - s) ^ n ≤
      x ^ n * (1 - x) ^ n * y ^ n * s ^ n := by
    have hmul := mul_le_mul_of_nonneg_left hys
      (by positivity : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * s ^ n)
    linarith [show (x ^ n * (1 - x) ^ n * y ^ n * s ^ n) * ((1 - y) ^ n * (1 - s) ^ n) =
      x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - s) ^ n by ring,
      mul_one (x ^ n * (1 - x) ^ n * y ^ n * s ^ n)]
  exact ((div_le_div_of_nonneg_right hle1 (by positivity)).trans
    (xyzs_pow_div_one_sub_mul_le n hx hy hs)).trans_eq (by ring)

/-- Double-integral representation of Beukers' three-dimensional $\zeta(3)$ integral:
$B_n = -\int_{(0,1)^2} \frac{\log(x y)\, P_n(x) P_n(y)}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem beukersZetaThreeIntegral_eq_double_integral (n : ℕ) :
    beukersZetaThreeIntegral n =
      -∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        Real.log (p.1 * p.2) *
          shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2 / (1 - p.1 * p.2) := by
  obtain ⟨M, hM0, hP_le⟩ := exists_bound_shiftedLegendreReal n
  let M1 : ℝ := M + 1; have hM1 : 0 ≤ M1 := by dsimp [M1]; linarith
  have hP1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |shiftedLegendreReal n t| ≤ M1 := fun t ht ↦ by
    dsimp [M1]; linarith [hP_le t ht]
  let μ3 := unitIoo.prod (unitIoo.prod unitIoo)
  let F : ℝ × (ℝ × ℝ) → ℝ := fun w ↦
    shiftedLegendreReal n w.1 * shiftedLegendreReal n w.2.1 / (1 - (1 - w.1 * w.2.1) * w.2.2)
  let M_ker : ℝ × (ℝ × ℝ) → ℝ := fun w ↦
    w.1 ^ n * (1 - w.1) ^ n * w.2.1 ^ n * w.2.2 ^ n * shiftedLegendreReal n w.2.1 /
      (1 - (1 - w.1 * w.2.1) * w.2.2) ^ (n + 1)
  let G1 : ℝ × (ℝ × ℝ) → ℝ := fun w ↦
    (1 - w.1) ^ n * (1 - w.2.2) ^ n * shiftedLegendreReal n w.2.1 / (1 - (1 - w.1 * w.2.1) * w.2.2)
  have hF_int : Integrable F μ3 := by
    refine integrable_unitIoo_prod3_of_bound (M1 * M1) (by dsimp [F]; fun_prop)
      fun x y s hx hy hs ↦ ?_
    have hden := one_sub_mul_pos hx hy hs
    dsimp [F]; rw [abs_div, abs_mul, abs_of_pos hden,
      show |shiftedLegendreReal n x| * |shiftedLegendreReal n y| / (1 - (1 - x * y) * s) =
        (|shiftedLegendreReal n x| * |shiftedLegendreReal n y|) *
          (1 / (1 - (1 - x * y) * s)) by ring]
    exact (mul_le_mul (mul_le_mul (hP1 x hx) (hP1 y hy) (abs_nonneg _) hM1)
      (inv_one_sub_mul_le_rpow hx hy hs) (one_div_nonneg.mpr hden.le) (by positivity)).trans_eq
      (by ring)
  have hM_int : Integrable M_ker μ3 := by
    refine integrable_unitIoo_prod3_of_bound (M1 * M1) (by dsimp [M_ker]; fun_prop)
      fun x y s hx hy hs ↦ ?_
    have hden := one_sub_mul_pos hx hy hs
    have hpow_nn : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * s ^ n :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx.1.le n)
        (pow_nonneg (sub_pos.mpr hx.2).le n)) (pow_nonneg hy.1.le n)) (pow_nonneg hs.1.le n)
    have hrhs_nn : 0 ≤ x ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) *
        (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hy.1.le _))
        (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    dsimp [M_ker]; rw [abs_div, abs_mul, abs_of_nonneg hpow_nn, abs_of_pos (pow_pos hden _)]
    calc x ^ n * (1 - x) ^ n * y ^ n * s ^ n * |shiftedLegendreReal n y| /
            (1 - (1 - x * y) * s) ^ (n + 1)
        = (x ^ n * (1 - x) ^ n * y ^ n * s ^ n / (1 - (1 - x * y) * s) ^ (n + 1)) *
            |shiftedLegendreReal n y| := by ring
      _ ≤ (x ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ))) *
            (M1 * M1) :=
          mul_le_mul (xyzs_pow_div_one_sub_mul_le n hx hy hs)
            (by dsimp [M1]; nlinarith [hP_le y hy]) (abs_nonneg _) hrhs_nn
      _ = _ := by ring
  have hG1_int : Integrable G1 μ3 := by
    refine integrable_unitIoo_prod3_of_bound M1 (by dsimp [G1]; fun_prop) fun x y s hx hy hs ↦ ?_
    have hden := one_sub_mul_pos hx hy hs
    have h1x := sub_pos.mpr hx.2; have h1s := sub_pos.mpr hs.2
    have hpow_le := mul_le_one' (one_sub_pow_le_one n hx) (by positivity) (one_sub_pow_le_one n hs)
    dsimp [G1]; rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1x.le n),
      abs_of_nonneg (pow_nonneg h1s.le n), abs_of_pos hden,
      show (1 - x) ^ n * (1 - s) ^ n * |shiftedLegendreReal n y| / (1 - (1 - x * y) * s) =
        ((1 - x) ^ n * (1 - s) ^ n * |shiftedLegendreReal n y|) *
          (1 / (1 - (1 - x * y) * s)) by ring, ← one_mul M1]
    exact (mul_le_mul (mul_le_mul hpow_le (hP1 y hy) (abs_nonneg _) zero_le_one)
      (inv_one_sub_mul_le_rpow hx hy hs) (one_div_nonneg.mpr hden.le) (by positivity)).trans_eq
      (by ring)
  have hrhs_eq : (-∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      Real.log (p.1 * p.2) *
        shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2 / (1 - p.1 * p.2)) =
      ∫ w, F w ∂μ3 := by
    have hmp := MeasureTheory.measurePreserving_prodAssoc unitIoo unitIoo unitIoo
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← integral_neg, ← hmp.integral_comp']
    change _ = ∫ x, (F ∘ MeasurableEquiv.prodAssoc) x ∂((unitIoo.prod unitIoo).prod unitIoo)
    rw [integral_prod _ ((hmp.integrable_comp_emb
      (MeasurableEquiv.prodAssoc).measurableEmbedding).mpr hF_int)]
    refine integral_congr_ae ?_; filter_upwards [ae_unitIoo_prod2] with p ⟨hx, hy⟩
    simp only [Function.comp_def, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
      Equiv.prodAssoc_apply]
    have hf0 : 0 < 1 - p.1 * p.2 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    rw [show (∫ s, F (p.1, (p.2, s)) ∂unitIoo) =
        (shiftedLegendreReal n p.1 * shiftedLegendreReal n p.2) *
          ∫ s in Set.Ioo (0 : ℝ) 1, 1 / (1 - (1 - p.1 * p.2) * s) by
        dsimp [F]; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
      integral_one_div_one_sub_mul_Ioo hf0 (by linarith [mul_pos hx.1 hy.1]),
      show 1 - (1 - p.1 * p.2) = p.1 * p.2 by ring]; field_simp [hf0.ne']
  have hF_eq_M : ∫ w, F w ∂μ3 = ∫ w, M_ker w ∂μ3 := by
    rw [integral_prod_symm F hF_int, integral_prod_symm M_ker hM_int]; refine integral_congr_ae ?_
    filter_upwards [ae_unitIoo_prod2] with p ⟨hy, hs⟩
    rw [show (∫ x, F (x, p) ∂unitIoo) = ∫ x in Set.Ioo (0 : ℝ) 1,
          shiftedLegendreReal n p.1 * shiftedLegendreReal n x / (1 - (1 - p.1 * x) * p.2) from
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [F]; ring,
        show (∫ x, M_ker (x, p) ∂unitIoo) = ∫ x in Set.Ioo (0 : ℝ) 1,
          shiftedLegendreReal n p.1 * (x ^ n * (1 - x) ^ n * p.1 ^ n * p.2 ^ n) /
            (1 - (1 - p.1 * x) * p.2) ^ (n + 1) from
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [M_ker]; ring,
        integral_Ioo_shiftedLegendre_eq n (shiftedLegendreReal n p.1) hy.1.le hs]
  have hM_eq_G1 : ∫ w, M_ker w ∂μ3 = ∫ w, G1 w ∂μ3 := by
    rw [integral_prod _ hM_int, integral_prod _ hG1_int]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Integrable.prod_right_ae hM_int,
      Integrable.prod_right_ae hG1_int] with x hx hMx hG1x
    rw [integral_prod _ hMx, integral_prod _ hG1x]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have htrans := canonicalIntegral_transform (by linarith [mul_pos hx.1 hy.1] : 1 - x * y < 1)
      (n : ℝ) 0 (n : ℝ)
    rw [canonicalIntegral_apply, canonicalIntegral_apply,
      show 1 - (1 - x * y) = x * y by ring, zero_sub,
      show (n : ℝ) + 0 + 1 - (n : ℝ) = 1 by ring] at htrans
    rw [show (∫ s, M_ker (x, (y, s)) ∂unitIoo) =
        (x ^ n * (1 - x) ^ n * y ^ n * shiftedLegendreReal n y) *
          ∫ s in Set.Ioo (0 : ℝ) 1,
            s ^ (n : ℝ) * (1 - s) ^ (0 : ℝ) / (1 - (1 - x * y) * s) ^ ((n : ℝ) + 1) by
        dsimp [M_ker]; rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [Real.rpow_zero, mul_one, Real.rpow_natCast,
          show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring,
      htrans, show (∫ r, G1 (x, (y, r)) ∂unitIoo) =
        ((1 - x) ^ n * shiftedLegendreReal n y) *
          ∫ r in Set.Ioo (0 : ℝ) 1,
            r ^ (0 : ℝ) * (1 - r) ^ (n : ℝ) / (1 - (1 - x * y) * r) ^ (1 : ℝ) by
        dsimp [G1]; rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [Real.rpow_zero, one_mul, Real.rpow_natCast, Real.rpow_one]; ring]
    have hcancel : x ^ n * y ^ n * (x * y) ^ (-(n : ℝ)) = 1 := by
      rw [← mul_pow, ← Real.rpow_natCast (x * y) n, ← Real.rpow_add (mul_pos hx.1 hy.1),
        add_neg_cancel, Real.rpow_zero]
    linear_combination ((1 - x) ^ n * shiftedLegendreReal n y *
      ∫ r in Set.Ioo (0 : ℝ) 1,
        r ^ (0 : ℝ) * (1 - r) ^ (n : ℝ) / (1 - (1 - x * y) * r) ^ (1 : ℝ)) * hcancel
  have hG1_eq_B : ∫ w, G1 w ∂μ3 = beukersZetaThreeIntegral n := by
    rw [beukersZetaThreeIntegral_apply, integral_pi_fin3_eq',
      show (∫ w, (fin3Chart w 0) ^ n * (1 - fin3Chart w 0) ^ n *
          (fin3Chart w 1) ^ n * (1 - fin3Chart w 1) ^ n *
          (fin3Chart w 2) ^ n * (1 - fin3Chart w 2) ^ n /
          (1 - (1 - fin3Chart w 0 * fin3Chart w 1) * fin3Chart w 2) ^ (n + 1) ∂μ3) =
          ∫ w, beukers3Kernel n w ∂μ3 from
        integral_congr_ae (Eventually.of_forall fun ⟨x, y, s⟩ ↦ by simp [beukers3Kernel]),
      integral_prod G1 hG1_int, integral_prod (beukers3Kernel n) (integrable_beukers3Kernel n)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Integrable.prod_right_ae hG1_int,
      Integrable.prod_right_ae (integrable_beukers3Kernel n)] with x hx hG1x hBx
    rw [integral_prod_symm _ hG1x, integral_prod_symm _ hBx]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [show (∫ y, G1 (x, (y, r)) ∂unitIoo) = ∫ y in Set.Ioo (0 : ℝ) 1,
          ((1 - x) ^ n * (1 - r) ^ n) * shiftedLegendreReal n y / (1 - (1 - x * y) * r) from
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [G1],
      show (∫ y, beukers3Kernel n (x, (y, r)) ∂unitIoo) = ∫ y in Set.Ioo (0 : ℝ) 1,
          ((1 - x) ^ n * (1 - r) ^ n) * (y ^ n * (1 - y) ^ n * x ^ n * r ^ n) /
            (1 - (1 - x * y) * r) ^ (n + 1) from
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [beukers3Kernel]; ring,
      integral_Ioo_shiftedLegendre_eq n ((1 - x) ^ n * (1 - r) ^ n) hx.1.le hr]
  rw [hrhs_eq, hF_eq_M, hM_eq_G1, hG1_eq_B]

private lemma integral_z_inv_one_sub_mul_logRatio {f v : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ z in Set.Ioo (0 : ℝ) 1,
      (1 / (1 - f * z)) * (Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)) =
      (1 / (1 - f * v)) *
        (Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (v / (1 - v)) + Real.log (1 - f)) ^ 2) := by
  have hv0 := hv.1; have h1v := sub_pos.mpr hv.2
  have h1fv : 1 - f * v ≠ 0 := (by nlinarith [hv0, hv.2] : 0 < 1 - f * v).ne'
  let Lv : ℝ := Real.log (v / (1 - v))
  let g1 : ℝ → ℝ := fun z ↦ Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)
  let g2 : ℝ → ℝ := fun z ↦ f * Lv / (1 - f * z)
  let g3 : ℝ → ℝ := fun z ↦ f * Real.log (z / (1 - z)) / (1 - f * z)
  have hg1 : IntegrableOn g1 (Set.Ioo (0 : ℝ) 1) volume := integrableOn_logRatioKernel_left hv
  have hg2 : IntegrableOn g2 (Set.Ioo (0 : ℝ) 1) volume :=
    (ContinuousOn.integrableOn_Icc ((continuousOn_const.mul continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun z hz ↦ (by nlinarith [hz.1, hz.2] : 0 < 1 - f * z).ne')).mono_set Set.Ioo_subset_Icc_self
  have hg3 : IntegrableOn g3 (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_mul_log_ratio_div_one_sub hf0 hf1
  have hae : ∀ᵐ z : ℝ, z ∈ Set.Ioo (0 : ℝ) 1 →
      (1 / (1 - f * z)) * (Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)) =
        (1 / (1 - f * v)) * (g1 z - g2 z + g3 z) := by
    filter_upwards [show ∀ᵐ z : ℝ, z ≠ v by rw [ae_iff]; simp] with z hzv hz
    have hvz : v - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzv)
    have h1fz : 1 - f * z ≠ 0 := (by nlinarith [hz.1, hz.2] : 0 < 1 - f * z).ne'
    have hlog_split : Real.log (v * (1 - z) / (z * (1 - v))) = Lv - Real.log (z / (1 - z)) := by
      dsimp [Lv]
      rw [Real.log_div (mul_pos hv0 (sub_pos.mpr hz.2)).ne' (mul_pos hz.1 h1v).ne',
        Real.log_mul hv0.ne' (sub_pos.mpr hz.2).ne', Real.log_mul hz.1.ne' h1v.ne',
        Real.log_div hv0.ne' h1v.ne', Real.log_div hz.1.ne' (sub_pos.mpr hz.2).ne']; ring
    dsimp only [g1, g2, g3]; rw [hlog_split]
    generalize Real.log (z / (1 - z)) = Lz; field_simp [h1fv, h1fz, hvz]; ring
  have hg12 : Integrable (fun z : ℝ ↦ g1 z - g2 z) unitIoo := hg1.sub hg2
  have hg3_val : ∫ a, g3 a ∂unitIoo = (Real.log (1 - f)) ^ 2 / 2 := by
    have h := integral_mul_log_ratio_div_one_sub_mul_Ioo hf0 hf1; dsimp [g3]; linarith
  rw [setIntegral_congr_ae measurableSet_Ioo hae, integral_const_mul,
    integral_add hg12 hg3, integral_sub hg1 hg2, integral_log_ratio_div_sub hv,
    show (∫ z in Set.Ioo (0 : ℝ) 1, g2 z) = (f * Lv) * ∫ z in Set.Ioo (0 : ℝ) 1, 1 / (1 - f * z) by
      dsimp [g2]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
    integral_one_div_one_sub_mul_Ioo hf0 hf1, hg3_val]
  dsimp only [Lv]; field_simp [hf0.ne', h1fv]; ring

private lemma pow6_div_one_sub_mul_le_rpow34 (n : ℕ) {x y z a b c : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    x ^ n * a ^ n * y ^ n * b ^ n * z ^ n * c ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ≤
      x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - z) ^ (-1 / 4 : ℝ) := by
  have hden := one_sub_mul_pos hx hy hz; have hx0 := hx.1; have hy0 := hy.1; have hz0 := hz.1
  have hnum_nn : 0 ≤ x ^ n * a ^ n * y ^ n * b ^ n * z ^ n * c ^ n := by positivity
  have habc : a ^ n * b ^ n * c ^ n ≤ 1 :=
    mul_le_one' (mul_le_one' (pow_le_one₀ ha0 ha1) (by positivity) (pow_le_one₀ hb0 hb1))
      (by positivity) (pow_le_one₀ hc0 hc1)
  have hpow : x ^ n * a ^ n * y ^ n * b ^ n * z ^ n * c ^ n ≤ (1 - (1 - x * y) * z) ^ n := by
    have hmul := mul_le_mul (xyz_pow_le_one_sub_mul_pow n hx hy hz) habc
      (by positivity) (by positivity)
    linarith [show (x ^ n * y ^ n * z ^ n) * (a ^ n * b ^ n * c ^ n) =
      x ^ n * a ^ n * y ^ n * b ^ n * z ^ n * c ^ n by ring,
      mul_one ((1 - (1 - x * y) * z) ^ n)]
  have hfrac : x ^ n * a ^ n * y ^ n * b ^ n * z ^ n * c ^ n /
      (1 - (1 - x * y) * z) ^ (n + 1) ≤ 1 / (1 - (1 - x * y) * z) := by
    rw [div_le_div_iff₀ (pow_pos hden _) hden, pow_succ]; nlinarith [hden, hnum_nn]
  exact hfrac.trans (inv_one_sub_mul_le_rpow34 hx hy hz)

private lemma integrable_unitIoo_prod3_rpow34 {g : (ℝ × ℝ) × ℝ → ℝ} (C : ℝ) (hm : Measurable g)
    (hb : ∀ x y w : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
      w ∈ Set.Ioo (0 : ℝ) 1 →
      |g ((x, y), w)| ≤ C * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) *
        (w ^ (-1 / 2 : ℝ) * (1 - w) ^ (-3 / 4 : ℝ)))) :
    Integrable g ((unitIoo.prod unitIoo).prod unitIoo) := by
  have h1d34 : Integrable (fun t : ℝ ↦ t ^ (-3 / 4 : ℝ)) unitIoo := by
    simpa using integrable_unitIoo_rpow' (a := -3 / 4) (b := 0) (by norm_num) (by norm_num)
  have h1dw := integrable_unitIoo_rpow' (a := -1 / 2) (b := -3 / 4) (by norm_num) (by norm_num)
  refine (((h1d34.mul_prod h1d34).mul_prod h1dw).const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_unitIoo_prod3'] with ⟨⟨x, y⟩, w⟩ ⟨⟨hx, hy⟩, hw⟩; exact hb x y w hx hy hw

private noncomputable def auxR2_kerC (n : ℕ) (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ((1 - w.1.1) ^ n * shiftedLegendreReal n w.1.2 * (1 - w.2.1) ^ n /
    (1 - (1 - w.1.1 * w.1.2) * w.2.2)) *
    (Real.log (w.2.1 * (1 - w.2.2) / (w.2.2 * (1 - w.2.1))) / (w.2.1 - w.2.2))

private noncomputable def auxR2_kerG (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (shiftedLegendreReal n p.1.1 * shiftedLegendreReal n p.1.2 /
    (1 - (1 - p.1.1 * p.1.2) * p.2)) *
    (Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (p.2 / (1 - p.2))) ^ 2)

private lemma logRatioKernel_abs_le_rpow34_right {v z : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)| ≤
      v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-1 / 2 : ℝ) *
        (z ^ (-1 / 2 : ℝ) * (1 - z) ^ (-3 / 4 : ℝ)) := by
  have hK := logRatioKernel_nonneg_and_le_rpow hv hz; rw [abs_of_nonneg hK.1]
  have h1z := rpow_neg_half_le_neg_three_quarter (sub_pos.mpr hz.2) (sub_le_self 1 hz.1.le)
  have hnn : 0 ≤ v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-1 / 2 : ℝ) * z ^ (-1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)) (Real.rpow_nonneg hz.1.le _)
  exact hK.2.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1z hnn)

private lemma logRatioKernel_abs_le_rpow34_left {v z : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)| ≤
      v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-3 / 4 : ℝ) *
        (z ^ (-1 / 2 : ℝ) * (1 - z) ^ (-1 / 2 : ℝ)) := by
  have hK := logRatioKernel_nonneg_and_le_rpow hv hz; rw [abs_of_nonneg hK.1]
  have h1v := rpow_neg_half_le_neg_three_quarter (sub_pos.mpr hv.2) (sub_le_self 1 hv.1.le)
  have hnn1 : 0 ≤ v ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hv.1.le _
  have hnn2 : 0 ≤ z ^ (-1 / 2 : ℝ) * (1 - z) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg (sub_pos.mpr hz.2).le _)
  exact hK.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1v hnn1) hnn2)

private lemma auxR2_step1_to_C (n : ℕ) :
    Integrable (auxR2_kerC n) ((unitIoo.prod unitIoo).prod (unitIoo.prod unitIoo)) ∧
      auxIntegralR2 n =
        ∫ w, auxR2_kerC n w ∂((unitIoo.prod unitIoo).prod (unitIoo.prod unitIoo)) := by
  obtain ⟨M, hM0, hP_le⟩ := exists_bound_shiftedLegendreReal n
  let M1 : ℝ := M + 1; have hM1 : 0 ≤ M1 := by dsimp [M1]; linarith
  let μ2 := unitIoo.prod unitIoo; let μ4 := μ2.prod μ2
  let A : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w ↦
    (w.1.1 ^ n * (1 - w.1.1) ^ n * w.1.2 ^ n * (1 - w.1.2) ^ n * w.2.1 ^ n * (1 - w.2.2) ^ n /
      (1 - (1 - w.1.1 * w.1.2) * w.2.1) ^ (n + 1)) *
      (Real.log (w.2.1 * (1 - w.2.2) / (w.2.2 * (1 - w.2.1))) / (w.2.1 - w.2.2))
  let B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w ↦
    (w.1.1 ^ n * (1 - w.1.1) ^ n * w.1.2 ^ n * (1 - w.1.2) ^ n * (1 - w.2.1) ^ n * w.2.2 ^ n /
      (1 - (1 - w.1.1 * w.1.2) * w.2.2) ^ (n + 1)) *
      (Real.log (w.2.1 * (1 - w.2.2) / (w.2.2 * (1 - w.2.1))) / (w.2.1 - w.2.2))
  have hA_int : Integrable A μ4 := by
    refine integrable_unitIoo_prod4_of_bound 1 (by fun_prop) fun x y s u hx hy hs hu ↦ ?_
    have hden := one_sub_mul_pos hx hy hs; have h1s := sub_pos.mpr hs.2
    have hnum_nn : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * s ^ n * (1 - u) ^ n := by
      have := hx.1; have := hy.1; have := hs.1
      have := sub_pos.mpr hx.2; have := sub_pos.mpr hy.2; have := sub_pos.mpr hu.2; positivity
    dsimp [A]; rw [abs_mul, abs_div, abs_of_nonneg hnum_nn, abs_of_pos (pow_pos hden _), one_mul]
    have hfront := pow6_div_one_sub_mul_le_rpow34 n hx hy hs (sub_pos.mpr hx.2).le
      (sub_le_self 1 hx.1.le) (sub_pos.mpr hy.2).le (sub_le_self 1 hy.1.le)
      (sub_pos.mpr hu.2).le (sub_le_self 1 hu.1.le)
    calc _ ≤ (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - s) ^ (-1 / 4 : ℝ)) *
            (s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ) *
              (u ^ (-1 / 2 : ℝ) * (1 - u) ^ (-3 / 4 : ℝ))) :=
          mul_le_mul hfront (logRatioKernel_abs_le_rpow34_right hs hu) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hy.1.le _))
              (Real.rpow_nonneg h1s.le _))
      _ = x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) *
            ((s ^ (-1 / 2 : ℝ) * ((1 - s) ^ (-1 / 4 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ))) *
              (u ^ (-1 / 2 : ℝ) * (1 - u) ^ (-3 / 4 : ℝ))) := by ring
      _ = _ := by rw [rpow_neg_quarter_mul_neg_half h1s]
  have hB_int : Integrable B μ4 := by
    refine integrable_unitIoo_prod4_of_bound 1 (by fun_prop) fun x y v z hx hy hv hz ↦ ?_
    have hden := one_sub_mul_pos hx hy hz; have h1z := sub_pos.mpr hz.2
    have hnum_nn : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * (1 - v) ^ n * z ^ n := by
      have := hx.1; have := hy.1; have := hz.1
      have := sub_pos.mpr hx.2; have := sub_pos.mpr hy.2; have := sub_pos.mpr hv.2; positivity
    dsimp [B]; rw [abs_mul, abs_div, abs_of_nonneg hnum_nn, abs_of_pos (pow_pos hden _), one_mul]
    have hfront := pow6_div_one_sub_mul_le_rpow34 n hx hy hz (sub_pos.mpr hx.2).le
      (sub_le_self 1 hx.1.le) (sub_pos.mpr hy.2).le (sub_le_self 1 hy.1.le)
      (sub_pos.mpr hv.2).le (sub_le_self 1 hv.1.le)
    calc _ = (x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * z ^ n * (1 - v) ^ n /
              (1 - (1 - x * y) * z) ^ (n + 1)) *
            |Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)| := by ring
      _ ≤ (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - z) ^ (-1 / 4 : ℝ)) *
            (v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-3 / 4 : ℝ) *
              (z ^ (-1 / 2 : ℝ) * (1 - z) ^ (-1 / 2 : ℝ))) :=
          mul_le_mul hfront (logRatioKernel_abs_le_rpow34_left hv hz) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hy.1.le _))
              (Real.rpow_nonneg h1z.le _))
      _ = x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) *
            ((v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-3 / 4 : ℝ)) *
              (z ^ (-1 / 2 : ℝ) * ((1 - z) ^ (-1 / 4 : ℝ) * (1 - z) ^ (-1 / 2 : ℝ)))) := by ring
      _ = _ := by rw [rpow_neg_quarter_mul_neg_half h1z]
  have hC_int : Integrable (auxR2_kerC n) μ4 := by
    refine integrable_unitIoo_prod4_of_bound M1 (by unfold auxR2_kerC; fun_prop)
      fun x y v z hx hy hv hz ↦ ?_
    have hden := one_sub_mul_pos hx hy hz; have h1x := sub_pos.mpr hx.2
    have h1v := sub_pos.mpr hv.2; have h1z := sub_pos.mpr hz.2
    have hpow_le := mul_le_one' (one_sub_pow_le_one n hx) (by positivity) (one_sub_pow_le_one n hv)
    have hrp1 : 0 ≤ x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - z) ^ (-1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hy.1.le _))
        (Real.rpow_nonneg h1z.le _)
    dsimp [auxR2_kerC]; rw [abs_mul, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg h1x.le n), abs_of_nonneg (pow_nonneg h1v.le n), abs_of_pos hden]
    have hfront : (1 - x) ^ n * |shiftedLegendreReal n y| * (1 - v) ^ n /
        (1 - (1 - x * y) * z) ≤
        M1 * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - z) ^ (-1 / 4 : ℝ)) := by
      calc _ = ((1 - x) ^ n * (1 - v) ^ n * |shiftedLegendreReal n y|) *
            (1 / (1 - (1 - x * y) * z)) := by ring
        _ ≤ (1 * M1) * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - z) ^ (-1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul hpow_le (by dsimp [M1]; linarith [hP_le y hy])
              (abs_nonneg _) zero_le_one) (inv_one_sub_mul_le_rpow34 hx hy hz)
              (one_div_nonneg.mpr hden.le) (mul_nonneg zero_le_one hM1)
        _ = _ := by ring
    calc _ ≤ (M1 * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - z) ^ (-1 / 4 : ℝ))) *
            (v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-3 / 4 : ℝ) *
              (z ^ (-1 / 2 : ℝ) * (1 - z) ^ (-1 / 2 : ℝ))) :=
          mul_le_mul hfront (logRatioKernel_abs_le_rpow34_left hv hz) (abs_nonneg _)
            (mul_nonneg hM1 hrp1)
      _ = M1 * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) *
            ((v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-3 / 4 : ℝ)) *
              (z ^ (-1 / 2 : ℝ) * ((1 - z) ^ (-1 / 4 : ℝ) * (1 - z) ^ (-1 / 2 : ℝ))))) := by ring
      _ = _ := by rw [rpow_neg_quarter_mul_neg_half h1z]
  refine ⟨hC_int, ?_⟩
  have hA_eq_B : ∫ w, A w ∂μ4 = ∫ w, B w ∂μ4 := by
    rw [integral_prod _ hA_int, integral_prod _ hB_int]; refine integral_congr_ae ?_
    filter_upwards [ae_unitIoo_prod2, Integrable.prod_right_ae hA_int,
      Integrable.prod_right_ae hB_int] with ⟨x, y⟩ ⟨hx, hy⟩ hAxy hBxy
    dsimp only at hx hy
    have hf0 : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hf1 : 1 - x * y < 1 := by linarith [mul_pos hx.1 hy.1]
    let f : ℝ := 1 - x * y
    let K : ℝ → ℝ → ℝ := fun a b ↦ Real.log (a * (1 - b) / (b * (1 - a))) / (a - b)
    let M_su : ℝ × ℝ → ℝ := fun vu ↦
      ((1 - f) / (1 - f * vu.1) ^ 2) *
        (x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n *
          (mobiusChart f vu.1) ^ n * (1 - vu.2) ^ n /
          (1 - f * mobiusChart f vu.1) ^ (n + 1)) * K (mobiusChart f vu.1) vu.2
    have hMsu_int : Integrable M_su μ2 := by
      have h1d := integrable_unitIoo_rpow' (a := -1 / 2) (b := -1 / 2) (by norm_num) (by norm_num)
      refine ((h1d.mul_prod h1d).const_mul ((1 - f) ^ (-(3 / 2 : ℝ)))).mono'
        (by dsimp only [M_su, K, mobiusChart]; fun_prop) ?_
      filter_upwards [ae_unitIoo_prod2] with ⟨v, u⟩ ⟨hv, hu⟩
      dsimp only at hv hu; have h1f : 0 < 1 - f := sub_pos.mpr hf1
      have hdv : 0 < 1 - f * v := by nlinarith [hv.1, hv.2]
      have hdv' : 1 - v * f ≠ 0 := by rw [mul_comm]; exact hdv.ne'
      have h1fv : 1 - f * mobiusChart f v = (1 - f) / (1 - f * v) := by
        dsimp [mobiusChart]; field_simp [hdv.ne', hdv']; ring
      have h1mv : 1 - mobiusChart f v = v * (1 - f) / (1 - f * v) := by
        dsimp [mobiusChart]; field_simp [hdv.ne', hdv']; ring
      have hm_mem := mobiusChart_mem_Ioo hf1 hv
      have hK := logRatioKernel_nonneg_and_le_rpow hm_mem hu
      have hpre_nn : 0 ≤ ((1 - f) / (1 - f * v) ^ 2) *
          (x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n *
            (mobiusChart f v) ^ n * (1 - u) ^ n /
            (1 - f * mobiusChart f v) ^ (n + 1)) := by
        have := hm_mem.1; have := sub_pos.mpr hu.2; have := sub_pos.mpr hx.2
        have := sub_pos.mpr hy.2; have := hx.1; have := hy.1; rw [h1fv]; positivity
      dsimp [M_su]; rw [abs_mul, abs_of_nonneg hpre_nn, abs_of_nonneg hK.1]
      have hpre_le : ((1 - f) / (1 - f * v) ^ 2) *
          (x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n *
            (mobiusChart f v) ^ n * (1 - u) ^ n /
            (1 - f * mobiusChart f v) ^ (n + 1)) ≤ 1 / (1 - f) := by
        rw [h1fv, div_pow]
        have hxy_n : x ^ n * y ^ n = (1 - f) ^ n := by rw [← mul_pow]; congr 1; dsimp [f]; ring
        have hrem_le : (1 - x) ^ n * (1 - y) ^ n * (mobiusChart f v) ^ n * (1 - u) ^ n ≤ 1 :=
          mul_le_one' (mul_le_one' (mul_le_one' (one_sub_pow_le_one n hx)
            (pow_nonneg (sub_pos.mpr hy.2).le n) (one_sub_pow_le_one n hy))
            (pow_nonneg hm_mem.1.le n) (pow_le_one₀ hm_mem.1.le hm_mem.2.le))
            (pow_nonneg (sub_pos.mpr hu.2).le n) (one_sub_pow_le_one n hu)
        have hnum_le' : x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n *
            (mobiusChart f v) ^ n * (1 - u) ^ n ≤ (1 - f) ^ n := by
          calc _ = (x ^ n * y ^ n) *
                ((1 - x) ^ n * (1 - y) ^ n * (mobiusChart f v) ^ n * (1 - u) ^ n) := by ring
            _ ≤ (1 - f) ^ n * 1 := by rw [hxy_n]; gcongr
            _ = (1 - f) ^ n := mul_one _
        calc _ ≤ ((1 - f) / (1 - f * v) ^ 2) *
                ((1 - f) ^ n / ((1 - f) ^ (n + 1) / (1 - f * v) ^ (n + 1))) := by gcongr
          _ = (1 - f * v) ^ n / (1 - f * v) := by
              rw [pow_succ (1 - f) n, pow_succ (1 - f * v) n]; field_simp [h1f.ne', hdv.ne']
          _ ≤ 1 / (1 - f * v) := div_le_div_of_nonneg_right
              (pow_le_one₀ hdv.le (by nlinarith [hf0.le, hv.1])) hdv.le
          _ ≤ 1 / (1 - f) := one_div_le_one_div_of_le h1f (by nlinarith [hf0.le, hv.2])
      have hm_rpow : (mobiusChart f v) ^ (-1 / 2 : ℝ) * (1 - mobiusChart f v) ^ (-1 / 2 : ℝ) ≤
          (1 - f) ^ (-1 / 2 : ℝ) * (v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-1 / 2 : ℝ)) := by
        have h1v := sub_pos.mpr hv.2
        have hfv_lt1 : 1 - f * v < 1 := by nlinarith [hf0, hv.1]
        have hfv_le1 : (1 - f * v) ^ 2 ≤ 1 := by nlinarith
        have hprod_ge : v * (1 - v) * (1 - f) ≤ mobiusChart f v * (1 - mobiusChart f v) := by
          rw [h1mv]; dsimp [mobiusChart]
          rw [show (1 - v) / (1 - f * v) * (v * (1 - f) / (1 - f * v)) =
              (v * (1 - v) * (1 - f)) / (1 - f * v) ^ 2 by field_simp [hdv.ne'],
            le_div_iff₀ (sq_pos_of_pos hdv)]
          nlinarith [mul_pos (mul_pos hv.1 h1v) h1f, hfv_le1]
        rw [← Real.mul_rpow hm_mem.1.le (sub_pos.mpr hm_mem.2).le]
        exact (Real.rpow_le_rpow_of_nonpos
          (mul_pos (mul_pos hv.1 h1v) h1f) hprod_ge (by norm_num)).trans_eq
          (by rw [Real.mul_rpow (mul_nonneg hv.1.le h1v.le) h1f.le,
            Real.mul_rpow hv.1.le h1v.le]; ring)
      calc _ ≤ (1 / (1 - f)) *
              (((1 - f) ^ (-1 / 2 : ℝ) * (v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-1 / 2 : ℝ))) *
                (u ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ))) :=
            mul_le_mul hpre_le (hK.2.trans (mul_le_mul_of_nonneg_right hm_rpow
              (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))))
              hK.1 (one_div_nonneg.mpr h1f.le)
        _ = (1 - f) ^ (-1 : ℝ) * (1 - f) ^ (-1 / 2 : ℝ) *
              ((v ^ (-1 / 2 : ℝ) * (1 - v) ^ (-1 / 2 : ℝ)) *
                (u ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ))) := by
            rw [one_div, ← Real.rpow_neg_one]; ring
        _ = _ := by
            rw [← Real.rpow_add h1f, show (-1 : ℝ) + (-1 / 2 : ℝ) = -3 / 4 - 3 / 4 by norm_num]
            norm_num
    rw [integral_prod_symm (fun vu : ℝ × ℝ ↦ A ((x, y), vu)) hAxy]
    have hstep_s : ∫ u, (∫ s, A ((x, y), (s, u)) ∂unitIoo) ∂unitIoo =
        ∫ u, (∫ v, M_su (v, u) ∂unitIoo) ∂unitIoo := by
      refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      rw [show (∫ s, A ((x, y), (s, u)) ∂unitIoo) =
          ∫ v in Set.Ioo (0 : ℝ) 1, ((1 - f) / (1 - f * v) ^ 2) *
            A ((x, y), (mobiusChart f v, u)) from integral_Ioo_eq_mobiusChart hf1 _]
      exact setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by dsimp [A, M_su, K, f]; ring
    rw [hstep_s, (integral_prod_symm M_su hMsu_int).symm, integral_prod M_su hMsu_int,
      integral_prod _ hBxy]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [show (∫ u, M_su (v, u) ∂unitIoo) =
        ∫ z in Set.Ioo (0 : ℝ) 1, ((1 - f) / (1 - f * z) ^ 2) * M_su (v, mobiusChart f z) from
      integral_Ioo_eq_mobiusChart hf1 _]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hid := mobiusChart_kernel_identity n hf0 hf1 hv hz; dsimp only [M_su, B, K, f]
    linear_combination (x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n) * hid
  have hB_eq_C : ∫ w, B w ∂μ4 = ∫ w, auxR2_kerC n w ∂μ4 := by
    rw [integral_prod_symm B hB_int, integral_prod_symm (auxR2_kerC n) hC_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_unitIoo_prod2, Integrable.prod_right_ae hB_int.swap,
      Integrable.prod_right_ae hC_int.swap] with ⟨v, z⟩ ⟨hv, hz⟩ hBvz hCvz
    dsimp only at hv hz
    rw [integral_prod (fun xy : ℝ × ℝ ↦ B (xy, (v, z))) hBvz,
      integral_prod (fun xy : ℝ × ℝ ↦ auxR2_kerC n (xy, (v, z))) hCvz]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    let K_xz : ℝ := (1 - x) ^ n * (1 - v) ^ n * (Real.log (v * (1 - z) / (z * (1 - v))) / (v - z))
    rw [show (∫ y, B ((x, y), (v, z)) ∂unitIoo) = ∫ y in Set.Ioo (0 : ℝ) 1,
          K_xz * (y ^ n * (1 - y) ^ n * x ^ n * z ^ n) / (1 - (1 - x * y) * z) ^ (n + 1) from
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [B, K_xz]; ring,
        show (∫ y, auxR2_kerC n ((x, y), (v, z)) ∂unitIoo) = ∫ y in Set.Ioo (0 : ℝ) 1,
          K_xz * shiftedLegendreReal n y / (1 - (1 - x * y) * z) from
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [auxR2_kerC, K_xz]; ring,
        integral_Ioo_shiftedLegendre_eq n K_xz hx.1.le hz]
  rw [auxIntegralR2_apply n, integral_pi_fin4_eq',
    show (∫ w, ((fin4Chart w 0) ^ n * (1 - fin4Chart w 0) ^ n *
        (fin4Chart w 1) ^ n * (1 - fin4Chart w 1) ^ n *
        (fin4Chart w 2) ^ n * (1 - fin4Chart w 3) ^ n /
        (1 - (1 - fin4Chart w 0 * fin4Chart w 1) * fin4Chart w 2) ^ (n + 1)) *
        (Real.log (fin4Chart w 2 * (1 - fin4Chart w 3) /
          (fin4Chart w 3 * (1 - fin4Chart w 2))) /
          (fin4Chart w 2 - fin4Chart w 3)) ∂μ4) = ∫ w, A w ∂μ4 from
      integral_congr_ae (Eventually.of_forall fun ⟨⟨x, y⟩, ⟨s, u⟩⟩ ↦ by simp [A]),
    hA_eq_B, hB_eq_C]

private lemma auxR2_step2_C_to_G (n : ℕ) :
    Integrable (auxR2_kerG n) ((unitIoo.prod unitIoo).prod unitIoo) ∧
      (∫ w, auxR2_kerC n w ∂((unitIoo.prod unitIoo).prod (unitIoo.prod unitIoo))) =
        ∫ p, auxR2_kerG n p ∂((unitIoo.prod unitIoo).prod unitIoo) := by
  obtain ⟨M, hM0, hP_le⟩ := exists_bound_shiftedLegendreReal n
  let M1 : ℝ := M + 1; have hM1 : 0 ≤ M1 := by dsimp [M1]; linarith
  let μ2 := unitIoo.prod unitIoo; let μ3 := μ2.prod unitIoo
  have hlog_term_le : ∀ {w : ℝ}, w ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (w / (1 - w))) ^ 2 ∧
        Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (w / (1 - w))) ^ 2 ≤
          40 * (w ^ (-1 / 2 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ)) := by
    intro w hw; have hw0 := hw.1; have h1w := sub_pos.mpr hw.2; refine ⟨by positivity, ?_⟩
    have hpi_le : Real.pi ^ 2 / 2 ≤ 5 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have hlog4 : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → (Real.log t) ^ 2 ≤ 16 * t ^ (-1 / 2 : ℝ) := by
      intro t ht; have hb := (log_bounds_of_two_le (m := 4) (by norm_num) ht.1).1
      rw [Nat.cast_ofNat, show 1 / t ^ (1 / (4 : ℝ)) = t ^ (-1 / 4 : ℝ) by
        rw [one_div, ← Real.rpow_neg ht.1.le]; ring_nf] at hb
      calc (Real.log t) ^ 2 = (-Real.log t) ^ 2 := by ring
        _ ≤ (4 * t ^ (-1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀
            (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)) (by linarith) 2
        _ = 16 * t ^ (-1 / 2 : ℝ) := by
            rw [mul_pow, show (t ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) = (t ^ (-1 / 4 : ℝ)) ^ (2 : ℝ) by
              norm_cast, ← Real.rpow_mul ht.1.le]; norm_num
    have hlog_sq : (Real.log (w / (1 - w))) ^ 2 ≤
        32 * (w ^ (-1 / 2 : ℝ) + (1 - w) ^ (-1 / 2 : ℝ)) := by
      rw [Real.log_div hw0.ne' h1w.ne']
      nlinarith [sq_nonneg (Real.log w + Real.log (1 - w)), hlog4 hw, hlog4 ⟨h1w, by linarith⟩]
    have ha1 : 1 ≤ w ^ (-1 / 2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw0 hw.2.le (by norm_num)
    have hb1 : 1 ≤ (1 - w) ^ (-1 / 2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1w (sub_le_self 1 hw0.le) (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  let D' : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    (1 - p.1.1) ^ n * shiftedLegendreReal n p.1.2 *
      ((1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2)) *
      (Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (p.2 / (1 - p.2)) + Real.log (p.1.1 * p.1.2)) ^ 2)
  let E : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    (p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * p.2 ^ n /
      (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) *
      shiftedLegendreReal n p.1.2 *
      (Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (p.2 / (1 - p.2))) ^ 2)
  have hE_int : Integrable E μ3 := by
    refine integrable_unitIoo_prod3_rpow34 (40 * M1) (by dsimp [E]; fun_prop)
      fun x y w hx hy hw ↦ ?_
    have h1w := sub_pos.mpr hw.2; have hden := one_sub_mul_pos hx hy hw
    have hpow_nn : 0 ≤ x ^ n * (1 - x) ^ n * y ^ n * w ^ n := by
      have := hx.1; have := hy.1; have := hw.1; have := sub_pos.mpr hx.2; positivity
    have hfront : x ^ n * (1 - x) ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) ≤
        x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 4 : ℝ) := by
      simpa only [one_pow, mul_one] using pow6_div_one_sub_mul_le_rpow34 n hx hy hw
        (sub_pos.mpr hx.2).le (sub_le_self 1 hx.1.le) zero_le_one le_rfl zero_le_one le_rfl
    have hlt := hlog_term_le hw; have hPy : |shiftedLegendreReal n y| ≤ M1 := by
      dsimp [M1]; linarith [hP_le y hy]
    have hrp : 0 ≤ x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hy.1.le _))
        (Real.rpow_nonneg h1w.le _)
    dsimp [E]; rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hpow_nn,
      abs_of_pos (pow_pos hden _), abs_of_nonneg hlt.1]
    calc _ ≤ (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 4 : ℝ)) * M1 *
            (40 * (w ^ (-1 / 2 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul hfront hPy (abs_nonneg _) hrp) hlt.2 hlt.1
            (mul_nonneg hrp hM1)
      _ = 40 * M1 * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) *
            (w ^ (-1 / 2 : ℝ) * ((1 - w) ^ (-1 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ)))) := by ring
      _ = _ := by rw [rpow_neg_quarter_mul_neg_half h1w]
  have hG_int : Integrable (auxR2_kerG n) μ3 := by
    refine integrable_unitIoo_prod3_rpow34 (40 * (M1 * M1)) (by unfold auxR2_kerG; fun_prop)
      fun x y w hx hy hw ↦ ?_
    have hden := one_sub_mul_pos hx hy hw; have h1w := sub_pos.mpr hw.2; have hlt := hlog_term_le hw
    have hPx : |shiftedLegendreReal n x| ≤ M1 := by dsimp [M1]; linarith [hP_le x hx]
    have hPy : |shiftedLegendreReal n y| ≤ M1 := by dsimp [M1]; linarith [hP_le y hy]
    have hrp : 0 ≤ x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hy.1.le _))
        (Real.rpow_nonneg h1w.le _)
    dsimp [auxR2_kerG]; rw [abs_mul, abs_div, abs_mul, abs_of_pos hden, abs_of_nonneg hlt.1]
    calc _ ≤ ((M1 * M1) * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 4 : ℝ))) *
            (40 * (w ^ (-1 / 2 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ))) := by
          refine mul_le_mul ?_ hlt.2 hlt.1 (mul_nonneg (mul_nonneg hM1 hM1) hrp)
          calc _ = (|shiftedLegendreReal n x| * |shiftedLegendreReal n y|) *
                (1 / (1 - (1 - x * y) * w)) := by ring
            _ ≤ (M1 * M1) * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) * (1 - w) ^ (-1 / 4 : ℝ)) :=
                mul_le_mul (mul_le_mul hPx hPy (abs_nonneg _) hM1)
                  (inv_one_sub_mul_le_rpow34 hx hy hw) (one_div_nonneg.mpr hden.le)
                  (mul_nonneg hM1 hM1)
            _ = _ := by ring
      _ = 40 * (M1 * M1) * (x ^ (-3 / 4 : ℝ) * y ^ (-3 / 4 : ℝ) *
            (w ^ (-1 / 2 : ℝ) * ((1 - w) ^ (-1 / 4 : ℝ) * (1 - w) ^ (-1 / 2 : ℝ)))) := by ring
      _ = _ := by rw [rpow_neg_quarter_mul_neg_half h1w]
  refine ⟨hG_int, ?_⟩
  let hmp := MeasureTheory.measurePreserving_prodAssoc μ2 unitIoo unitIoo
  have hC_int3 : Integrable (auxR2_kerC n ∘ MeasurableEquiv.prodAssoc) (μ3.prod unitIoo) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
      (auxR2_step1_to_C n).1
  have hD_ae : ∀ᵐ p ∂μ3,
      (∫ z, auxR2_kerC n (MeasurableEquiv.prodAssoc (p, z)) ∂unitIoo) = D' p := by
    filter_upwards [ae_unitIoo_prod3'] with ⟨⟨x, y⟩, v⟩ ⟨⟨hx, hy⟩, hv⟩
    have hf0 : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hf1 : 1 - x * y < 1 := by linarith [mul_pos hx.1 hy.1]
    simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
    have hpull : (∫ z, auxR2_kerC n ((x, y), (v, z)) ∂unitIoo) =
        ((1 - x) ^ n * shiftedLegendreReal n y * (1 - v) ^ n) *
          ∫ z in Set.Ioo (0 : ℝ) 1, (1 / (1 - (1 - x * y) * z)) *
            (Real.log (v * (1 - z) / (z * (1 - v))) / (v - z)) := by
      dsimp [auxR2_kerC]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hpull, integral_z_inv_one_sub_mul_logRatio hf0 hf1 hv,
      show 1 - (1 - x * y) = x * y by ring]; dsimp [D']; ring
  have hD_int : Integrable D' μ3 := hC_int3.integral_prod_left.congr hD_ae
  have hC_eq_D : ∫ w, auxR2_kerC n w ∂(μ2.prod μ2) = ∫ p, D' p ∂μ3 := by
    rw [← hmp.integral_comp']
    change ∫ q, (auxR2_kerC n ∘ MeasurableEquiv.prodAssoc) q ∂(μ3.prod unitIoo) = _
    rw [integral_prod _ hC_int3]; exact integral_congr_ae hD_ae
  have hD_eq_E : ∫ p, D' p ∂μ3 = ∫ p, E p ∂μ3 := by
    rw [integral_prod _ hD_int, integral_prod _ hE_int]; refine integral_congr_ae ?_
    filter_upwards [ae_unitIoo_prod2] with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    have hf1 : 1 - x * y < 1 := by linarith [mul_pos hx.1 hy.1]
    let f : ℝ := 1 - x * y
    rw [show (∫ v, D' ((x, y), v) ∂unitIoo) =
        ∫ w in Set.Ioo (0 : ℝ) 1, ((1 - f) / (1 - f * w) ^ 2) * D' ((x, y), mobiusChart f w) from
      integral_Ioo_eq_mobiusChart hf1 _]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have h1f : 1 - f = x * y := by dsimp [f]; ring
    have hdw : 1 - f * w ≠ 0 := (by nlinarith [hw.1, hw.2] : 0 < 1 - f * w).ne'
    have hdw' : 1 - w * f ≠ 0 := by rw [mul_comm]; exact hdw
    have hs1 : 1 - mobiusChart f w = w * (1 - f) / (1 - f * w) := by
      dsimp [mobiusChart]; field_simp [hdw, hdw']; ring
    have hs2 : 1 - f * mobiusChart f w = (1 - f) / (1 - f * w) := by
      dsimp [mobiusChart]; field_simp [hdw, hdw']; ring
    have hlog_eq : Real.log (mobiusChart f w / (1 - mobiusChart f w)) + Real.log (x * y) =
        -Real.log (w / (1 - w)) := by
      rw [log_mobiusChart_ratio hf1 hw, h1f]; ring
    dsimp only [D', E]; rw [hlog_eq, neg_sq, hs1, hs2, h1f]
    generalize Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (w / (1 - w))) ^ 2 = T
    generalize 1 - f * w = B at hdw ⊢
    rw [div_pow, mul_pow w (x * y), mul_pow x y, pow_succ B n]
    field_simp [hx.1.ne', hy.1.ne', hdw]
  have hE_eq_G : ∫ p, E p ∂μ3 = ∫ p, auxR2_kerG n p ∂μ3 := by
    rw [integral_prod_symm E hE_int, integral_prod_symm (auxR2_kerG n) hG_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Integrable.prod_right_ae hE_int.swap,
      Integrable.prod_right_ae hG_int.swap] with w hw hEw hGw
    dsimp only [Function.comp_def] at hEw hGw ⊢
    rw [integral_prod_symm (fun xy ↦ E (xy, w)) hEw,
      integral_prod_symm (fun xy ↦ auxR2_kerG n (xy, w)) hGw]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    let K_yw : ℝ := shiftedLegendreReal n y *
      (Real.pi ^ 2 / 2 + (1 / 2 : ℝ) * (Real.log (w / (1 - w))) ^ 2)
    rw [show (∫ x, E ((x, y), w) ∂unitIoo) = ∫ x in Set.Ioo (0 : ℝ) 1,
          K_yw * (x ^ n * (1 - x) ^ n * y ^ n * w ^ n) / (1 - (1 - y * x) * w) ^ (n + 1) from
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [E, K_yw]; ring,
        show (∫ x, auxR2_kerG n ((x, y), w) ∂unitIoo) = ∫ x in Set.Ioo (0 : ℝ) 1,
          K_yw * shiftedLegendreReal n x / (1 - (1 - y * x) * w) from
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [auxR2_kerG, K_yw]; ring,
        integral_Ioo_shiftedLegendre_eq n K_yw hy.1.le hw]
  rw [hC_eq_D, hD_eq_E, hE_eq_G]

private lemma auxR2_step3_six_mul_G (n : ℕ) :
    6 * ∫ p, auxR2_kerG n p ∂((unitIoo.prod unitIoo).prod unitIoo) =
      zetaFiveApproxIntegral n + 4 * Real.pi ^ 2 * beukersZetaThreeIntegral n := by
  obtain ⟨M, hM0, hP_le⟩ := exists_bound_shiftedLegendreReal n
  let μ2 := unitIoo.prod unitIoo
  have hμ2 : μ2 = (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    dsimp [μ2]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [integral_prod _ (auxR2_step2_C_to_G n).1]
  have hinner : ∀ᵐ xy : ℝ × ℝ ∂μ2,
      6 * (∫ w, auxR2_kerG n (xy, w) ∂unitIoo) =
        (-((Real.log (xy.1 * xy.2)) ^ 3 * shiftedLegendreReal n xy.1 *
          shiftedLegendreReal n xy.2 / (1 - xy.1 * xy.2))) +
        (4 * Real.pi ^ 2) *
          (-(Real.log (xy.1 * xy.2) * shiftedLegendreReal n xy.1 *
            shiftedLegendreReal n xy.2 / (1 - xy.1 * xy.2))) := by
    filter_upwards [ae_unitIoo_prod2] with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    have hc0 : 0 < x * y := mul_pos hx.1 hy.1
    have hc1 : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hf0 : 0 < 1 - x * y := sub_pos.mpr hc1
    have hf1 : 1 - x * y < 1 := by linarith
    let c : ℝ := x * y; let f : ℝ := 1 - c
    let Pxy : ℝ := shiftedLegendreReal n x * shiftedLegendreReal n y
    let G1 : ℝ → ℝ := fun w ↦ (Pxy * (Real.pi ^ 2 / 2)) * (1 / (1 - f * w))
    let G2 : ℝ → ℝ := fun w ↦ ((1 / 2 : ℝ) * Pxy) * ((Real.log (w / (1 - w))) ^ 2 / (1 - f * w))
    have hG1_int : IntegrableOn G1 (Set.Ioo (0 : ℝ) 1) volume :=
      (ContinuousOn.integrableOn_Icc (continuousOn_const.mul (continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun w hw ↦ (by nlinarith [hw.1, hw.2] : 0 < 1 - f * w).ne'))).mono_set
        Set.Ioo_subset_Icc_self
    have hG2_int : IntegrableOn G2 (Set.Ioo (0 : ℝ) 1) volume := by
      refine (integrableOn_log_ratio_sq_and_integral.1.const_mul
        (|(1 / 2 : ℝ) * Pxy| / c)).mono'
        (by dsimp [G2]; fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hden : 0 < 1 - f * w := by nlinarith [hw.1, hw.2]
      have hden_ge : c ≤ 1 - f * w := by dsimp [f, c]; nlinarith [hw.2]
      dsimp only [G2]; rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (sq_nonneg (Real.log (w / (1 - w)))), abs_of_pos hden,
        mul_div_left_comm, mul_comm (Real.log (w / (1 - w)) ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (abs_nonneg _) hc0 hden_ge) (sq_nonneg _)
    have hsplit_w : (∫ w, auxR2_kerG n ((x, y), w) ∂unitIoo) =
        (∫ w in Set.Ioo (0 : ℝ) 1, G1 w) + (∫ w in Set.Ioo (0 : ℝ) 1, G2 w) := by
      rw [← integral_add hG1_int hG2_int]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        dsimp [auxR2_kerG, G1, G2, Pxy, f, c]; ring
    rw [hsplit_w,
      show (∫ w in Set.Ioo (0 : ℝ) 1, G1 w) =
          (Pxy * (Real.pi ^ 2 / 2)) * ∫ w in Set.Ioo (0 : ℝ) 1, 1 / (1 - f * w) from
        integral_const_mul _ _,
      show (∫ w in Set.Ioo (0 : ℝ) 1, G2 w) =
          ((1 / 2 : ℝ) * Pxy) *
            ∫ w in Set.Ioo (0 : ℝ) 1, (Real.log (w / (1 - w))) ^ 2 / (1 - f * w) from
        integral_const_mul _ _,
      integral_one_div_one_sub_mul_Ioo hf0 hf1, integral_log_ratio_sq_div_one_sub ⟨hc0, hc1⟩]
    have h1f : 1 - f = c := by dsimp [f]; ring
    rw [h1f]; dsimp [Pxy, c, f]; field_simp [hf0.ne']; ring
  have hint1 : Integrable (fun p : ℝ × ℝ ↦
      -((Real.log (p.1 * p.2)) ^ 3 * shiftedLegendreReal n p.1 *
        shiftedLegendreReal n p.2 / (1 - p.1 * p.2))) μ2 := by
    rw [hμ2]; exact (integrableOn_zetaFiveApproxIntegral n).neg
  have hint2 : Integrable (fun p : ℝ × ℝ ↦
      (4 * Real.pi ^ 2) *
        (-(Real.log (p.1 * p.2) * shiftedLegendreReal n p.1 *
          shiftedLegendreReal n p.2 / (1 - p.1 * p.2)))) μ2 := by
    rw [hμ2]
    refine ((integrableOn_beukersIntegral2 1 0 0).neg.const_mul
      ((4 * Real.pi ^ 2) * (M * M))).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
      with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only [Pi.neg_apply] at hx hy ⊢
    have hden : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hlog_nn : 0 ≤ -Real.log (x * y) :=
      neg_nonneg.mpr (Real.log_nonpos (mul_pos hx.1 hy.1).le (by nlinarith [hx.2, hy.2]))
    have habs_log : |Real.log (x * y)| = -Real.log (x * y) := by
      rw [← abs_neg, abs_of_nonneg hlog_nn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_neg, abs_div,
      abs_mul, abs_mul, abs_of_pos hden, habs_log, pow_one, pow_zero, pow_zero, mul_one, mul_one]
    calc (4 * Real.pi ^ 2) * (-Real.log (x * y) * |shiftedLegendreReal n x| *
            |shiftedLegendreReal n y| / (1 - x * y))
        = ((4 * Real.pi ^ 2) * (-Real.log (x * y) / (1 - x * y))) *
            (|shiftedLegendreReal n x| * |shiftedLegendreReal n y|) := by ring
      _ ≤ ((4 * Real.pi ^ 2) * (-Real.log (x * y) / (1 - x * y))) * (M * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hP_le x hx) (hP_le y hy) (abs_nonneg _) hM0) (by positivity)
      _ = _ := by ring
  rw [← integral_const_mul, integral_congr_ae hinner, integral_add hint1 hint2,
    integral_const_mul, zetaFiveApproxIntegral_apply n,
    beukersZetaThreeIntegral_eq_double_integral n, hμ2, integral_neg, integral_neg]

/-- Exact identity relating $6 R_2(n)$, $J_3(n)$, and Beukers' $\zeta(3)$ integral $B_n$:
$6 R_2(n) = J_3(n) + 4 \pi^2 B_n$. -/
theorem six_mul_auxIntegralR2_eq (n : ℕ) :
    6 * auxIntegralR2 n =
      zetaFiveApproxIntegral n + 4 * Real.pi ^ 2 * beukersZetaThreeIntegral n := by
  rw [(auxR2_step1_to_C n).2, (auxR2_step2_C_to_G n).2, auxR2_step3_six_mul_G n]

/-- Strict inequality $J_3(n) < 6 R_2(n)$ for all $n \in \mathbb{N}$. -/
theorem zetaFiveApproxIntegral_lt_six_mul_auxIntegralR2 (n : ℕ) :
    zetaFiveApproxIntegral n < 6 * auxIntegralR2 n := by
  have hpos : 0 < 4 * Real.pi ^ 2 * beukersZetaThreeIntegral n :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (beukersZetaThreeIntegral_pos n)
  linarith [six_mul_auxIntegralR2_eq n]

/-- Non-equality $J_3(n) \ne 6 R_2(n)$ for all $n \in \mathbb{N}$ (the two integrals differ by
$4 \pi^2 B_n > 0$). -/
theorem zetaFiveApproxIntegral_ne_six_mul_auxIntegralR2 (n : ℕ) :
    zetaFiveApproxIntegral n ≠ 6 * auxIntegralR2 n :=
  (zetaFiveApproxIntegral_lt_six_mul_auxIntegralR2 n).ne

/-- Asymptotic upper bound $J_3(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$ for all $n \ge 1$. -/
theorem zetaFiveApproxIntegral_le {n : ℕ} (hn : 1 ≤ n) :
    zetaFiveApproxIntegral n ≤ 6 * Real.pi ^ 2 / ((n : ℝ) + 1 / 2) ^ 2 := by
  have hpos : 0 < 4 * Real.pi ^ 2 * beukersZetaThreeIntegral n :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (beukersZetaThreeIntegral_pos n)
  linarith [six_mul_auxIntegralR2_eq n, six_mul_auxIntegralR2_le hn]

/-- Asymptotic lower bound $\frac{6}{(n + 1)^4} \le J_3(n)$ for all $n \ge 1$. -/
theorem zetaFiveApproxIntegral_ge {n : ℕ} (hn : 1 ≤ n) :
    6 / ((n : ℝ) + 1) ^ 4 ≤ zetaFiveApproxIntegral n := by
  have hP1 : ∀ x : ℝ, shiftedLegendreReal 1 x = 1 - 2 * x := fun x ↦ by
    rw [shiftedLegendreReal_eq_rodrigues 1 x, iteratedDeriv_one]
    have hd : HasDerivAt (fun t : ℝ ↦ (t * (1 - t)) ^ 1) (1 - 2 * x) x :=
      (((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).pow 1).congr_deriv (by simp; ring)
    rw [hd.deriv]; norm_num [Nat.factorial]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hJ1 : zetaFiveApproxIntegral 1 = 120 * (realHurwitzZeta 5 1 - 1) := by
      rw [zetaFiveApproxIntegral_apply 1]
      let f : ℕ → ℕ → ℝ × ℝ → ℝ := fun a b p ↦
        (Real.log (p.1 * p.2)) ^ 3 * p.1 ^ a * p.2 ^ b / (1 - p.1 * p.2)
      let S2 := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
      have hf_int : ∀ a b, IntegrableOn (f a b) S2 volume :=
        fun a b ↦ integrableOn_beukersIntegral2 3 a b
      have hb_eq : ∀ a b : ℕ, (∫ p in S2, f a b p) = -6 * beukersIntegral2 3 a b := fun a b ↦ by
        dsimp [f]; rw [beukersIntegral2_def]; norm_num [Nat.factorial]; ring
      have h01 : IntegrableOn (fun p ↦ f 0 0 p - 2 * f 1 0 p) S2 volume :=
        (hf_int 0 0).sub ((hf_int 1 0).const_mul 2)
      have h012 : IntegrableOn (fun p ↦ f 0 0 p - 2 * f 1 0 p - 2 * f 0 1 p) S2 volume :=
        h01.sub ((hf_int 0 1).const_mul 2)
      have hsplit : (∫ p in S2,
          (Real.log (p.1 * p.2)) ^ 3 * shiftedLegendreReal 1 p.1 *
            shiftedLegendreReal 1 p.2 / (1 - p.1 * p.2)) =
          (∫ p in S2, f 0 0 p) - 2 * (∫ p in S2, f 1 0 p) -
          2 * (∫ p in S2, f 0 1 p) + 4 * (∫ p in S2, f 1 1 p) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hf_int 0 0) ((hf_int 1 0).const_mul 2),
          ← integral_sub h01 ((hf_int 0 1).const_mul 2),
          ← integral_add h012 ((hf_int 1 1).const_mul 4)]
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
        dsimp [f]; rw [hP1 p.1, hP1 p.2]; simp only [pow_zero, pow_one, mul_one]; ring
      rw [hsplit, hb_eq 0 0, hb_eq 1 0, hb_eq 0 1, hb_eq 1 1, beukersIntegral2_diag 3 0,
        beukersIntegral2_comm 3 1 0, beukersIntegral2_of_lt 3 Nat.zero_lt_one,
        beukersIntegral2_diag 3 1]
      have hshift := realHurwitzZeta_nat_add_one (by norm_num : 2 ≤ 5) 1
      have h1 := realHurwitzZeta_one (by norm_num : 2 ≤ 5)
      norm_num [Harmonic.genHarmonic_zero_left, Harmonic.genHarmonic_one_left] at hshift h1 ⊢
      linarith
    have hz5 : 1 + 1 / 32 ≤ realHurwitzZeta 5 1 := by
      have hs := hasSum_realHurwitzZeta (s := 5) (a := 1) (by norm_num) zero_lt_one
      have hsum2 := sum_le_hasSum (Finset.range 2) (fun k _ ↦ by positivity) hs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at hsum2
      norm_num at hsum2; linarith
    rw [hJ1, Nat.cast_one]; norm_num; linarith
  · have hB_eq_ker : ∀ k : ℕ, beukersZetaThreeIntegral k =
        ∫ w, beukers3Kernel k w ∂(unitIoo.prod (unitIoo.prod unitIoo)) := fun k ↦ by
      rw [beukersZetaThreeIntegral_apply k, integral_pi_fin3_eq']
      exact integral_congr_ae (Eventually.of_forall fun ⟨x, y, s⟩ ↦ by simp [beukers3Kernel])
    have hvol1 : ∫ _ : ℝ, (1 : ℝ) ∂unitIoo = 1 := by
      dsimp [unitIoo]; rw [integral_const, Measure.real,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]; simp
    have hB1_le : beukersZetaThreeIntegral 1 ≤ 1 / 4 := by
      rw [hB_eq_ker 1]
      have hvol :
          ∫ _ : ℝ × (ℝ × ℝ), (1 / 4 : ℝ) ∂(unitIoo.prod (unitIoo.prod unitIoo)) = 1 / 4 := by
        have hc1 : ∀ _ : ℝ, (∫ _ : ℝ, (1 / 4 : ℝ) ∂unitIoo) = 1 / 4 := fun _ ↦ by
          rw [show (fun _ : ℝ ↦ (1 / 4 : ℝ)) = fun _ : ℝ ↦ (1 / 4 : ℝ) * (1 : ℝ) by ext; ring,
            integral_const_mul, hvol1, mul_one]
        rw [integral_prod _ (integrable_const _)]
        have hc2 : (∫ _ : ℝ, (∫ _ : ℝ × ℝ, (1 / 4 : ℝ) ∂(unitIoo.prod unitIoo)) ∂unitIoo) =
            ∫ _ : ℝ, (1 / 4 : ℝ) ∂unitIoo := by
          refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
          rw [integral_prod _ (integrable_const _)]
          exact (integral_congr_ae (Eventually.of_forall hc1)).trans (hc1 0)
        rw [hc2]; exact hc1 0
      rw [← hvol]; refine integral_mono_ae (integrable_beukers3Kernel 1) (integrable_const _) ?_
      filter_upwards [ae_unitIoo_prod3] with ⟨x, y, s⟩ ⟨hx, hy, hs⟩
      dsimp only [beukers3Kernel]; have hden := one_sub_mul_pos hx hy hs
      have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1; have h1s := sub_pos.mpr hs.2
      rw [div_le_iff₀ (pow_pos hden 2)]
      have hsq : 4 * (x * y * s) * (1 - s) ≤ (1 - (1 - x * y) * s) ^ 2 := by
        nlinarith [sq_nonneg ((1 - s) - x * y * s)]
      have hxy1 : (1 - x) * (1 - y) ≤ 1 :=
        mul_le_one' (sub_le_self 1 hx0.le) (sub_pos.mpr hy.2).le (sub_le_self 1 hy0.le)
      nlinarith [mul_le_mul_of_nonneg_left hxy1 (by positivity : 0 ≤ 4 * (x * y * s) * (1 - s))]
    have hBn_tail : 4 * Real.pi ^ 2 * beukersZetaThreeIntegral n ≤ 6 / ((n : ℝ) + 1) ^ 4 := by
      have hpi2 : Real.pi ^ 2 ≤ 10 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
      · have hB2_sharp : beukersZetaThreeIntegral 2 ≤ 1 / 648 := by
          rw [hB_eq_ker 2]
          let G2 : ℝ × (ℝ × ℝ) → ℝ := fun w ↦ (1 / 27 : ℝ) * (w.2.1 * (1 - w.2.1) ^ 2) * w.2.2
          have hi_y : Integrable (fun t : ℝ ↦ t * (1 - t) ^ 2) unitIoo :=
            Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Set.Ioo_subset_Icc_self
          have hi_s : Integrable (fun t : ℝ ↦ t) unitIoo :=
            Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Set.Ioo_subset_Icc_self
          have hG2_inner : Integrable (fun p : ℝ × ℝ ↦ (p.1 * (1 - p.1) ^ 2) * p.2)
              (unitIoo.prod unitIoo) := hi_y.mul_prod hi_s
          have hG2_int : Integrable G2 (unitIoo.prod (unitIoo.prod unitIoo)) :=
            ((integrable_const (1 / 27 : ℝ)).mul_prod hG2_inner).congr
              (Eventually.of_forall fun ⟨x, y, s⟩ ↦ by dsimp [G2]; ring)
          have hy_int : ∫ y in Set.Ioo (0 : ℝ) 1, y * (1 - y) ^ 2 = 1 / 12 := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun t : ℝ ↦ t ^ 2 / 2 - 2 * t ^ 3 / 3 + t ^ 4 / 4) (fun t _ ↦
                  ((((hasDerivAt_pow 2 t).div_const 2).sub
                    (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add
                      ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv
                    (by norm_num; ring))
                (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
          have h1_val : ∫ s in Set.Ioo (0 : ℝ) 1, s = 1 / 2 := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / 2)
                (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num))
                (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
          have hG2_val : ∫ w, G2 w ∂(unitIoo.prod (unitIoo.prod unitIoo)) = 1 / 648 := by
            rw [integral_prod _ hG2_int]
            have hmid : ∀ x : ℝ, (∫ p : ℝ × ℝ, G2 (x, p) ∂(unitIoo.prod unitIoo)) =
                (1 / 27 : ℝ) * ((1 / 12 : ℝ) * (1 / 2 : ℝ)) := fun x ↦ by
              rw [show (∫ p : ℝ × ℝ, G2 (x, p) ∂(unitIoo.prod unitIoo)) =
                  (1 / 27 : ℝ) * ∫ p : ℝ × ℝ, (p.1 * (1 - p.1) ^ 2) * p.2 ∂(unitIoo.prod unitIoo) by
                rw [← integral_const_mul]; exact integral_congr_ae
                  (Eventually.of_forall fun _ ↦ by dsimp [G2]; ring),
                integral_prod _ hG2_inner]
              have hinner_y : ∀ y : ℝ,
                  (∫ s : ℝ, ((y, s).1 * (1 - (y, s).1) ^ 2) * (y, s).2 ∂unitIoo) =
                  (y * (1 - y) ^ 2) * (1 / 2 : ℝ) := fun y ↦ by
                dsimp only; rw [integral_const_mul, h1_val]
              rw [integral_congr_ae (Eventually.of_forall hinner_y), integral_mul_const, hy_int]
            rw [integral_congr_ae (Eventually.of_forall hmid),
              show (fun _ : ℝ ↦ (1 / 27 : ℝ) * ((1 / 12 : ℝ) * (1 / 2 : ℝ))) =
                fun _ : ℝ ↦ ((1 / 27 : ℝ) * ((1 / 12 : ℝ) * (1 / 2 : ℝ))) * (1 : ℝ) by ext; ring,
              integral_const_mul, hvol1]; norm_num
          rw [← hG2_val]; refine integral_mono_ae (integrable_beukers3Kernel 2) hG2_int ?_
          filter_upwards [ae_unitIoo_prod3] with ⟨x, y, s⟩ ⟨hx, hy, hs⟩
          dsimp only [beukers3Kernel, G2]; have hden := one_sub_mul_pos hx hy hs
          have hx0 := hx.1; have hy0 := hy.1; have hs0 := hs.1; have h1s := sub_pos.mpr hs.2
          rw [div_le_iff₀ (pow_pos hden _)]
          have hsq : 4 * (x * y * s) * (1 - s) ≤ (1 - (1 - x * y) * s) ^ 2 := by
            nlinarith [sq_nonneg ((1 - s) - x * y * s)]
          have h1s_le : 1 - s ≤ 1 - (1 - x * y) * s := by nlinarith [mul_pos (mul_pos hx0 hy0) hs0]
          have hcub : 4 * (x * y * s) * (1 - s) ^ 2 ≤ (1 - (1 - x * y) * s) ^ (2 + 1) := by
            calc _ = (4 * (x * y * s) * (1 - s)) * (1 - s) := by ring
              _ ≤ (1 - (1 - x * y) * s) ^ 2 * (1 - (1 - x * y) * s) :=
                  mul_le_mul hsq h1s_le h1s.le (sq_nonneg _)
              _ = _ := by ring
          have hx_cubic : (1 / 4 : ℝ) * (x * (1 - x) ^ 2) ≤ 1 / 27 := by
            nlinarith [sq_nonneg (3 * x - 1), hx.2]
          calc _ = ((1 / 4 : ℝ) * (x * (1 - x) ^ 2)) * (y * (1 - y) ^ 2) * s *
                  (4 * (x * y * s) * (1 - s) ^ 2) := by ring
            _ ≤ ((1 / 27 : ℝ) * (y * (1 - y) ^ 2) * s) * (1 - (1 - x * y) * s) ^ (2 + 1) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hx_cubic
                      (mul_nonneg hy0.le (sq_nonneg _))) hs0.le)
                    hcub (by positivity) (by positivity)
        have hnn : 0 ≤ beukersZetaThreeIntegral 2 := (beukersZetaThreeIntegral_pos 2).le
        calc 4 * Real.pi ^ 2 * beukersZetaThreeIntegral 2
            ≤ 4 * 10 * (1 / 648) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpi2 (by norm_num)) hB2_sharp hnn (by norm_num)
          _ ≤ 6 / ((2 : ℕ) + 1) ^ 4 := by norm_num
      · have hBn_le : beukersZetaThreeIntegral n ≤ (1 / 27 : ℝ) ^ (n - 1) * (1 / 4 : ℝ) :=
          (beukersZetaThreeIntegral_le_pow_mul_one hn).trans
            (mul_le_mul_of_nonneg_left hB1_le (by positivity))
        have hpow_dom : 2 * ((n : ℝ) + 1) ^ 4 ≤ 27 ^ (n - 1) := by
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
          clear hn hn2 hn3 hBn_le
          induction m with
          | zero => norm_num
          | succ m ih =>
            have hm_ge : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            calc 2 * (((m + 1 + 3 : ℕ) : ℝ) + 1) ^ 4
                ≤ 27 * (2 * (((m + 3 : ℕ) : ℝ) + 1) ^ 4) := by
                  push_cast; nlinarith [sq_nonneg ((m : ℝ) + 4), sq_nonneg (((m : ℝ) + 4) ^ 2)]
              _ ≤ 27 * (27 : ℝ) ^ (m + 3 - 1) := by gcongr
              _ = (27 : ℝ) ^ (m + 1 + 3 - 1) := by
                  rw [show m + 1 + 3 - 1 = (m + 3 - 1) + 1 by omega, pow_succ']
        have hpos_n : 0 < ((n : ℝ) + 1) ^ 4 := by positivity
        have hBn_nn : 0 ≤ beukersZetaThreeIntegral n := (beukersZetaThreeIntegral_pos n).le
        calc 4 * Real.pi ^ 2 * beukersZetaThreeIntegral n
            ≤ 4 * 10 * ((1 / 27 : ℝ) ^ (n - 1) * (1 / 4 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpi2 (by norm_num)) hBn_le hBn_nn (by norm_num)
          _ = 10 / (27 : ℝ) ^ (n - 1) := by rw [one_div_pow]; ring
          _ ≤ 10 / (2 * ((n : ℝ) + 1) ^ 4) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_dom
          _ ≤ 6 / ((n : ℝ) + 1) ^ 4 := by
              rw [div_le_div_iff₀ (by positivity) hpos_n]; linarith
    have h12 : 12 / ((n : ℝ) + 1) ^ 4 = 2 * (6 / ((n : ℝ) + 1) ^ 4) := by ring
    linarith [six_mul_auxIntegralR2_eq n, twelve_div_pow_four_lt_six_mul_auxIntegralR2 hn]

/-- Combined two-sided bounds on the rational linear-form integral $J_3(n)$ for every
$n \ge 1$:
$\frac{6}{(n + 1)^4} \le J_3(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$. -/
theorem zetaFiveApproxIntegral_bounds {n : ℕ} (hn : 1 ≤ n) :
    6 / ((n : ℝ) + 1) ^ 4 ≤ zetaFiveApproxIntegral n ∧
      zetaFiveApproxIntegral n ≤ 6 * Real.pi ^ 2 / ((n : ℝ) + 1 / 2) ^ 2 :=
  ⟨zetaFiveApproxIntegral_ge hn, zetaFiveApproxIntegral_le hn⟩

end Papers.arxiv_2101_11396

