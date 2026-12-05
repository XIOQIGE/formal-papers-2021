module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.WeakDegeneracy
public import Papers.arxiv_2103_08260.WeightExamples
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strong Interior Degeneration, `Theorem 1.1`, `Remark 1.1.1`, and Unified Integration by Parts

This module formalizes:
* the strong-degeneration example on `Ω = (0, 2)` with `a(x) = |x - 1|^(7/4)` (`main.tex:506-531`),
  including `y ∈ H¹_a(Ω)`, blow-up `lim_{x ↗ 1} y(x) = +∞`, exact flux formula on `(0, 1)` and
  `(1, 2)` (noting the corrected `+1/4` sign on `(0, 1)`), and `(1.0c)`,
* estimate `(1.1.2)` (`main.tex:572-579`),
* all five asymptotic and transmission assertions `(1.1.1a)`–`(1.1.1ee)` of `Theorem \ref{Th 1.1}`
  (`main.tex:534-553`),
* `Remark \ref{Rem 1.1.1}` (`main.tex:692-695`) and the unified boundary integration-by-parts
  identity `integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary` valid unconditionally for every
  `DegenerateWeight` (both weak and strong interior degeneration).

## Source correspondence

* `main.tex`:
  * Strong degeneration example and `(1.0c)` (lines 506–532).
  * Theorem `\label{Th 1.1}`, `(1.1.1a)`–`(1.1.1ee)`, and `(1.1.2)` (lines 534–650).
  * Relaxed transmission conditions `(1.1.6a)`–`(1.1.7b)` and Remark `\label{Rem 1.1.1}`
    (lines 652–695).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Asymptotics Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Estimate `(1.1.2)` and filter-integral helpers near `x₀ = 1` -/

section Helpers

variable {D : SpatialDomain} {W : DegenerateWeight D}

/-- Estimate `(1.1.2)` (`main.tex:572-579`):
`∫_Ω (x - 1)² (y_x)² dx ≤ (C_a² / 4) ‖y_x‖²_{L²(a)} ≤ (C_a² / 4) ‖y‖²_a`. -/
theorem integral_sq_sub_one_mul_deriv_sq_le (y : WeightedH1Jet D W) :
    IntegrableOn (fun x ↦ (x - 1) ^ 2 * (y.deriv x) ^ 2) D.omega ∧
      ∫ x in D.omega, (x - 1) ^ 2 * (y.deriv x) ^ 2 ≤
        (W.friedrichsCSq / 4) * ‖y.deriv‖ ^ 2 := by
  have hint_w : IntegrableOn (fun x ↦ W.a x * (y.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp y.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hmeas_der : AEStronglyMeasurable (y.deriv : ℝ → ℝ) (volume.restrict D.omega) :=
    (Lp.memLp y.deriv).aestronglyMeasurable.mono_ac
      (restrict_omega_absolutelyContinuous_weightedMeasure D W)
  have hmeas : AEStronglyMeasurable (fun x ↦ (x - 1) ^ 2 * (y.deriv x) ^ 2)
      (volume.restrict D.omega) :=
    (((continuousOn_id.sub continuousOn_const).pow 2).aestronglyMeasurable
      measurableSet_Ioo).mul (hmeas_der.pow 2)
  have hint : IntegrableOn (fun x ↦ (x - 1) ^ 2 * (y.deriv x) ^ 2) D.omega := by
    refine (hint_w.const_mul (W.friedrichsCSq / 4)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (W.sq_sub_one_le_friedrichsCSq_div_four_mul_a (Ioo_subset_Icc_self hx)) (sq_nonneg _)
  refine ⟨hint, ?_⟩
  rw [y.norm_deriv_sq_eq_integral, ← integral_const_mul]
  refine integral_mono_ae hint (hint_w.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (W.sq_sub_one_le_friedrichsCSq_div_four_mul_a (Ioo_subset_Icc_self hx)) (sq_nonneg _)

private lemma tendsto_setIntegral_Ioo_left {x₀ : ℝ} (hx₀1 : x₀ < 1) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo x₀ 1)) :
    Tendsto (fun b ↦ ∫ s in Ioo x₀ b, f s) (𝓝[<] 1) (𝓝 (∫ s in Ioo x₀ 1, f s)) := by
  rw [tendsto_iff_seq_tendsto]
  intro b hb_lt
  have hb_lim : Tendsto b atTop (𝓝 1) := hb_lt.mono_right nhdsWithin_le_nhds
  have hb_ev : ∀ᶠ n in atTop, b n ∈ Ioo x₀ 1 := by
    have h1 : ∀ᶠ n in atTop, x₀ < b n := hb_lim.eventually (lt_mem_nhds hx₀1)
    have h2 : ∀ᶠ n in atTop, b n < 1 := hb_lt.eventually (self_mem_nhdsWithin)
    exact h1.and h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb_ev
  let seq : ℕ → ℝ := fun n ↦ ∫ s in Ioo x₀ (b n), f s
  suffices hshift : Tendsto (fun n ↦ seq (n + N)) atTop (𝓝 (∫ s in Ioo x₀ 1, f s)) by
    exact (tendsto_add_atTop_iff_nat N).1 hshift
  dsimp only [seq]
  have hbn : ∀ n : ℕ, b (n + N) ∈ Ioo x₀ 1 := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hlim_shift : Tendsto (fun n ↦ b (n + N)) atTop (𝓝 1) :=
    hb_lim.comp (tendsto_add_atTop_nat N)
  simp_rw [← integral_indicator measurableSet_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖(Ioo x₀ 1).indicator f s‖)
    (fun n ↦ ((integrable_indicator_iff measurableSet_Ioo).2
      (hf.mono_set (Ioo_subset_Ioo_right (hbn n).2.le))).aestronglyMeasurable)
    (((integrable_indicator_iff measurableSet_Ioo).2 hf).norm)
    (fun n ↦ Eventually.of_forall fun s ↦ ?_)
    (Eventually.of_forall fun s ↦ ?_)
  · by_cases hs : s ∈ Ioo x₀ (b (n + N))
    · have hs1 : s ∈ Ioo x₀ 1 := ⟨hs.1, hs.2.trans (hbn n).2⟩
      rw [indicator_of_mem hs, indicator_of_mem hs1]
    · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
  · by_cases hs1 : s ∈ Ioo x₀ 1
    · rw [indicator_of_mem hs1]
      have hev : ∀ᶠ n in atTop, s < b (n + N) := hlim_shift.eventually (lt_mem_nhds hs1.2)
      exact tendsto_const_nhds.congr' (hev.mono fun n hsb ↦
        (indicator_of_mem (s := Ioo x₀ (b (n + N))) ⟨hs1.1, hsb⟩ f).symm)
    · rw [indicator_of_notMem hs1]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
        (indicator_of_notMem (s := Ioo x₀ (b (n + N)))
          (fun hs : s ∈ Ioo x₀ (b (n + N)) ↦ hs1 ⟨hs.1, hs.2.trans (hbn n).2⟩) f).symm)

private lemma tendsto_setIntegral_Ioo_right {x₀ : ℝ} (hx₀1 : 1 < x₀) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 1 x₀)) :
    Tendsto (fun a ↦ ∫ s in Ioo a x₀, f s) (𝓝[>] 1) (𝓝 (∫ s in Ioo 1 x₀, f s)) := by
  rw [tendsto_iff_seq_tendsto]
  intro a ha_gt
  have ha_lim : Tendsto a atTop (𝓝 1) := ha_gt.mono_right nhdsWithin_le_nhds
  have ha_ev : ∀ᶠ n in atTop, a n ∈ Ioo 1 x₀ :=
    (ha_gt.eventually self_mem_nhdsWithin).and (ha_lim.eventually (gt_mem_nhds hx₀1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha_ev
  let seq : ℕ → ℝ := fun n ↦ ∫ s in Ioo (a n) x₀, f s
  suffices hshift : Tendsto (fun n ↦ seq (n + N)) atTop (𝓝 (∫ s in Ioo 1 x₀, f s)) by
    exact (tendsto_add_atTop_iff_nat N).1 hshift
  dsimp only [seq]
  have han : ∀ n : ℕ, a (n + N) ∈ Ioo 1 x₀ := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hlim_shift : Tendsto (fun n ↦ a (n + N)) atTop (𝓝 1) :=
    ha_lim.comp (tendsto_add_atTop_nat N)
  simp_rw [← integral_indicator measurableSet_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖(Ioo 1 x₀).indicator f s‖)
    (fun n ↦ ((integrable_indicator_iff measurableSet_Ioo).2
      (hf.mono_set (Ioo_subset_Ioo_left (han n).1.le))).aestronglyMeasurable)
    (((integrable_indicator_iff measurableSet_Ioo).2 hf).norm)
    (fun n ↦ Eventually.of_forall fun s ↦ ?_)
    (Eventually.of_forall fun s ↦ ?_)
  · by_cases hs : s ∈ Ioo (a (n + N)) x₀
    · have hs1 : s ∈ Ioo 1 x₀ := ⟨(han n).1.trans hs.1, hs.2⟩
      rw [indicator_of_mem hs, indicator_of_mem hs1]
    · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
  · by_cases hs1 : s ∈ Ioo 1 x₀
    · rw [indicator_of_mem hs1]
      have hev : ∀ᶠ n in atTop, a (n + N) < s := hlim_shift.eventually (gt_mem_nhds hs1.1)
      exact tendsto_const_nhds.congr' (hev.mono fun n has ↦
        (indicator_of_mem (s := Ioo (a (n + N)) x₀) ⟨has, hs1.2⟩ f).symm)
    · rw [indicator_of_notMem hs1]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
        (indicator_of_notMem (s := Ioo (a (n + N)) x₀)
          (fun hs : s ∈ Ioo (a (n + N)) x₀ ↦ hs1 ⟨(han n).1.trans hs.1, hs.2⟩) f).symm)

private lemma not_integrableOn_one_sub_inv {a : ℝ} (ha1 : a < 1) :
    ¬ IntegrableOn (fun x ↦ (1 - x)⁻¹) (Ioo a 1) := fun hint ↦ by
  have hint_sub : IntegrableOn (fun x : ℝ ↦ (x - 1)⁻¹) (Ioo a 1) := by
    refine IntegrableOn.congr_fun (hint.neg) (fun x _ ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.neg_apply]
    rw [← neg_sub x 1, inv_neg, neg_neg]
  rcases (intervalIntegrable_sub_inv_iff (a := a) (b := 1) (c := 1)).1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le).2 hint_sub) with h | h
  · exact ha1.ne h
  · exact h right_mem_uIcc

private lemma not_integrableOn_sub_one_inv {b : ℝ} (hb1 : 1 < b) :
    ¬ IntegrableOn (fun x ↦ (x - 1)⁻¹) (Ioo 1 b) := fun hint ↦ by
  rcases (intervalIntegrable_sub_inv_iff (a := 1) (b := b) (c := 1)).1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb1.le).2 hint) with h | h
  · exact hb1.ne h
  · exact h left_mem_uIcc

private lemma eq_zero_of_tendsto_one_sub_mul_left {x₀ L : ℝ} (hx₀1 : x₀ < 1) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo x₀ 1)) (hg_nn : ∀ x ∈ Ioo x₀ 1, 0 ≤ g x)
    (ht : Tendsto (fun x ↦ (1 - x) * g x) (𝓝[<] 1) (𝓝 L)) :
    L = 0 := by
  have hL_nn : 0 ≤ L := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hx₀1] with x hx
    exact mul_nonneg (sub_pos.2 hx.2).le (hg_nn x hx)
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
  have hev : ∀ᶠ x in 𝓝[<] 1, L / 2 < (1 - x) * g x :=
    ht.eventually (lt_mem_nhds (half_lt_self hL_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hr_lt⟩ := hev
  let a : ℝ := max x₀ (1 - r / 2)
  have ha1 : a < 1 := max_lt hx₀1 (by linarith)
  have hsub : Ioo a 1 ⊆ Ioo x₀ 1 := Ioo_subset_Ioo_left (le_max_left _ _)
  have hint_inv : IntegrableOn (fun x ↦ (L / 2) * (1 - x)⁻¹) (Ioo a 1) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (L / 2) * (1 - x)⁻¹)
        (volume.restrict (Ioo a 1)) :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
        fun _ (hx : _ ∈ Ioo a 1) ↦ (sub_pos.2 hx.2).ne')).aestronglyMeasurable measurableSet_Ioo
    refine (hg_int.mono_set hsub).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    have hdist : dist x 1 < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx.2), neg_sub]
      linarith [hx.1, le_max_right x₀ (1 - r / 2)]
    have hgt := hr_lt hdist hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 h1x.le)),
      ← div_eq_mul_inv, div_le_iff₀ h1x, mul_comm]
    exact hgt.le
  have hint0 : IntegrableOn (fun x ↦ (1 - x)⁻¹) (Ioo a 1) := by
    refine IntegrableOn.congr_fun (hint_inv.const_mul (2 / L)) (fun x _ ↦ ?_) measurableSet_Ioo
    have hneL : L ≠ 0 := hL_pos.ne'
    change (2 / L) * ((L / 2) * (1 - x)⁻¹) = (1 - x)⁻¹
    field_simp [hneL]
  exact not_integrableOn_one_sub_inv ha1 hint0

private lemma eq_zero_of_tendsto_sub_one_mul_right {x₀ L : ℝ} (hx₀1 : 1 < x₀) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo 1 x₀)) (hg_nn : ∀ x ∈ Ioo 1 x₀, 0 ≤ g x)
    (ht : Tendsto (fun x ↦ (x - 1) * g x) (𝓝[>] 1) (𝓝 L)) :
    L = 0 := by
  have hL_nn : 0 ≤ L := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hx₀1] with x hx
    exact mul_nonneg (sub_pos.2 hx.1).le (hg_nn x hx)
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
  have hev : ∀ᶠ x in 𝓝[>] 1, L / 2 < (x - 1) * g x :=
    ht.eventually (lt_mem_nhds (half_lt_self hL_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hr_lt⟩ := hev
  let b : ℝ := min x₀ (1 + r / 2)
  have hb1 : 1 < b := lt_min hx₀1 (by linarith)
  have hsub : Ioo 1 b ⊆ Ioo 1 x₀ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hint_inv : IntegrableOn (fun x ↦ (L / 2) * (x - 1)⁻¹) (Ioo 1 b) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (L / 2) * (x - 1)⁻¹)
        (volume.restrict (Ioo 1 b)) :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        fun _ (hx : _ ∈ Ioo 1 b) ↦ (sub_pos.2 hx.1).ne')).aestronglyMeasurable measurableSet_Ioo
    refine (hg_int.mono_set hsub).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx1 : 0 < x - 1 := sub_pos.2 hx.1
    have hdist : dist x 1 < r := by
      rw [Real.dist_eq, abs_of_pos hx1]
      linarith [hx.2, min_le_right x₀ (1 + r / 2)]
    have hgt := hr_lt hdist hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hx1.le)),
      ← div_eq_mul_inv, div_le_iff₀ hx1, mul_comm]
    exact hgt.le
  have hint0 : IntegrableOn (fun x ↦ (x - 1)⁻¹) (Ioo 1 b) := by
    refine IntegrableOn.congr_fun (hint_inv.const_mul (2 / L)) (fun x _ ↦ ?_) measurableSet_Ioo
    have hneL : L ≠ 0 := hL_pos.ne'
    change (2 / L) * ((L / 2) * (x - 1)⁻¹) = (x - 1)⁻¹
    field_simp [hneL]
  exact not_integrableOn_sub_one_inv hb1 hint0

end Helpers

/-! ### `Theorem 1.1` (Strong interior degeneration `1/a ∉ L¹(Ω)`, `main.tex:534-553`) -/

section StrongDegenerationTheorem

variable {D : SpatialDomain} {W : DegenerateWeight D}

/-- Assertion `(1.1.1a)` (`Th 1.1`, `main.tex:538-539`): for every `y ∈ V¹_a(Ω)`,
`lim_{x ↗ 1} |x - 1| y²(x) = lim_{x ↘ 1} |x - 1| y²(x) = 0`. -/
theorem tendsto_abs_sub_one_mul_rep_sq_at_one (V : V1aSpace D W)
    {y : WeightedH1Jet D W} (hy : y ∈ V.submodule) :
    let yW : W1a D W := ⟨y, V.le_w1a hy⟩
    Tendsto (fun x ↦ |x - 1| * (leftRep D W yW x) ^ 2) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ |x - 1| * (rightRep D W yW x) ^ 2) (𝓝[>] 1) (𝓝 0) := by
  intro yW
  have hint_val : IntegrableOn (fun x ↦ (y.value x) ^ 2) D.omega :=
    (Lp.memLp y.value).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_der2 : IntegrableOn (fun x ↦ (x - 1) ^ 2 * (y.deriv x) ^ 2) D.omega :=
    (integral_sq_sub_one_mul_deriv_sq_le y).1
  have haeL2 : (fun x ↦ (leftRep D W yW x) ^ 2) =ᵐ[volume.restrict (Ioo D.c 1)]
      fun x ↦ (y.value x) ^ 2 :=
    (leftRep_ae_eq_value D W yW).mono fun _ hx ↦ congrArg (· ^ 2) hx
  have haeR2 : (fun x ↦ (rightRep D W yW x) ^ 2) =ᵐ[volume.restrict (Ioo 1 D.d)]
      fun x ↦ (y.value x) ^ 2 :=
    (rightRep_ae_eq_value D W yW).mono fun _ hx ↦ congrArg (· ^ 2) hx
  have hint_uL : IntegrableOn (fun x ↦ (leftRep D W yW x) ^ 2) (Ioo D.c 1) :=
    (hint_val.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le)).congr haeL2.symm
  have hint_uR : IntegrableOn (fun x ↦ (rightRep D W yW x) ^ 2) (Ioo 1 D.d) :=
    (hint_val.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le)).congr haeR2.symm
  have hmeas_der : AEStronglyMeasurable (y.deriv : ℝ → ℝ) (volume.restrict D.omega) :=
    (Lp.memLp y.deriv).aestronglyMeasurable.mono_ac
      (restrict_omega_absolutelyContinuous_weightedMeasure D W)
  let gL : ℝ → ℝ := fun s ↦ -(leftRep D W yW s) ^ 2 + 2 * (1 - s) * leftRep D W yW s * y.deriv s
  have hint_gL : IntegrableOn gL (Ioo D.c 1) := by
    have hdom : IntegrableOn (fun s ↦ 2 * (leftRep D W yW s) ^ 2 + (s - 1) ^ 2 * (y.deriv s) ^ 2)
        (Ioo D.c 1) :=
      (hint_uL.const_mul 2).add (hint_der2.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le))
    have hmeasL : AEStronglyMeasurable gL (volume.restrict (Ioo D.c 1)) := by
      have hc_u : ContinuousOn (leftRep D W yW) (Ioo D.c 1) :=
        (leftRep_continuousOn D W yW).mono Ioo_subset_Ico_self
      exact ((hc_u.pow 2).neg.aestronglyMeasurable measurableSet_Ioo).add
        ((((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hc_u)
          |>.aestronglyMeasurable measurableSet_Ioo).mul
          (hmeas_der.mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right D.one_lt_hd.le) le_rfl)))
    refine hdom.mono' hmeasL ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    dsimp only [gL]
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg (leftRep D W yW s - (1 - s) * y.deriv s),
        sq_nonneg (leftRep D W yW s + (1 - s) * y.deriv s)]
  have hftcL : ∀ b ∈ Ioo D.c 1,
      (1 - b) * (leftRep D W yW b) ^ 2 =
        (1 - D.c) * (leftRep D W yW D.c) ^ 2 + ∫ s in Ioo D.c b, gL s := by
    intro b hb
    have hac_u := leftRep_absolutelyContinuousOnInterval D W le_rfl hb.1.le hb.2 yW
    have hac_lin : AbsolutelyContinuousOnInterval (fun s ↦ 1 - s) D.c b :=
      ((LipschitzWith.const 1).sub LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_v : AbsolutelyContinuousOnInterval (fun s ↦ (1 - s) * (leftRep D W yW s) ^ 2) D.c b :=
      hac_lin.mul ((hac_u.mul hac_u).congr fun s _ ↦ (sq (leftRep D W yW s)).symm)
    have hae_u := ae_hasDerivAt_leftRep D W le_rfl hb.1 hb.2 yW
    have hae_v : ∀ᵐ s, s ∈ uIoc D.c b →
        HasDerivAt (fun t ↦ (1 - t) * (leftRep D W yW t) ^ 2) (gL s) s := by
      filter_upwards [hae_u] with s hs hmem
      have hd_sq : HasDerivAt (fun t ↦ (leftRep D W yW t) ^ 2)
          (2 * leftRep D W yW s * y.deriv s) s :=
        (((hs hmem).mul (hs hmem)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (leftRep D W yW t))).congr_deriv (by ring)
      exact (((hasDerivAt_id s).const_sub 1).mul hd_sq).congr_deriv (by dsimp [gL]; ring)
    have h := hac_v.integral_eq_sub_of_ae_hasDerivAt hae_v
    rw [intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo] at h
    linarith
  have htendL0 : Tendsto (fun b ↦ (1 - b) * (leftRep D W yW b) ^ 2) (𝓝[<] 1)
      (𝓝 ((1 - D.c) * (leftRep D W yW D.c) ^ 2 + ∫ s in Ioo D.c 1, gL s)) := by
    refine ((tendsto_setIntegral_Ioo_left D.hc_lt_one hint_gL).const_add _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with b hb
    exact (hftcL b hb).symm
  have hL0 := eq_zero_of_tendsto_one_sub_mul_left D.hc_lt_one hint_uL
    (fun _ _ ↦ sq_nonneg _) htendL0
  rw [hL0] at htendL0
  let gR : ℝ → ℝ := fun s ↦ (rightRep D W yW s) ^ 2 + 2 * (s - 1) * rightRep D W yW s * y.deriv s
  have hint_gR : IntegrableOn gR (Ioo 1 D.d) := by
    have hdom : IntegrableOn (fun s ↦ 2 * (rightRep D W yW s) ^ 2 + (s - 1) ^ 2 * (y.deriv s) ^ 2)
        (Ioo 1 D.d) :=
      (hint_uR.const_mul 2).add (hint_der2.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le))
    have hmeasR : AEStronglyMeasurable gR (volume.restrict (Ioo 1 D.d)) := by
      have hc_u : ContinuousOn (rightRep D W yW) (Ioo 1 D.d) :=
        (rightRep_continuousOn D W yW).mono Ioo_subset_Ioc_self
      exact ((hc_u.pow 2).aestronglyMeasurable measurableSet_Ioo).add
        ((((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul hc_u)
          |>.aestronglyMeasurable measurableSet_Ioo).mul
          (hmeas_der.mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_left D.hc_lt_one.le) le_rfl)))
    refine hdom.mono' hmeasR ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    dsimp only [gR]
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg (rightRep D W yW s - (s - 1) * y.deriv s),
        sq_nonneg (rightRep D W yW s + (s - 1) * y.deriv s)]
  have hftcR : ∀ a ∈ Ioo 1 D.d,
      (a - 1) * (rightRep D W yW a) ^ 2 =
        (D.d - 1) * (rightRep D W yW D.d) ^ 2 - ∫ s in Ioo a D.d, gR s := by
    intro a ha
    have hac_u := rightRep_absolutelyContinuousOnInterval D W ha.1 ha.2.le le_rfl yW
    have hac_lin : AbsolutelyContinuousOnInterval (fun s ↦ s - 1) a D.d :=
      (LipschitzWith.id.sub (LipschitzWith.const 1)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_v : AbsolutelyContinuousOnInterval (fun s ↦ (s - 1) * (rightRep D W yW s) ^ 2) a D.d :=
      hac_lin.mul ((hac_u.mul hac_u).congr fun s _ ↦ (sq (rightRep D W yW s)).symm)
    have hae_u := ae_hasDerivAt_rightRep D W ha.1 ha.2 le_rfl yW
    have hae_v : ∀ᵐ s, s ∈ uIoc a D.d →
        HasDerivAt (fun t ↦ (t - 1) * (rightRep D W yW t) ^ 2) (gR s) s := by
      filter_upwards [hae_u] with s hs hmem
      have hd_sq : HasDerivAt (fun t ↦ (rightRep D W yW t) ^ 2)
          (2 * rightRep D W yW s * y.deriv s) s :=
        (((hs hmem).mul (hs hmem)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (rightRep D W yW t))).congr_deriv (by ring)
      exact (((hasDerivAt_id s).sub_const 1).mul hd_sq).congr_deriv (by dsimp [gR]; ring)
    have h := hac_v.integral_eq_sub_of_ae_hasDerivAt hae_v
    rw [intervalIntegral.integral_of_le ha.2.le, integral_Ioc_eq_integral_Ioo] at h
    linarith
  have htendR0 : Tendsto (fun a ↦ (a - 1) * (rightRep D W yW a) ^ 2) (𝓝[>] 1)
      (𝓝 ((D.d - 1) * (rightRep D W yW D.d) ^ 2 - ∫ s in Ioo 1 D.d, gR s)) := by
    refine (tendsto_const_nhds.sub (tendsto_setIntegral_Ioo_right D.one_lt_hd hint_gR)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with a ha
    exact (hftcR a ha).symm
  have hR0 := eq_zero_of_tendsto_sub_one_mul_right D.one_lt_hd hint_uR
    (fun _ _ ↦ sq_nonneg _) htendR0
  rw [hR0] at htendR0
  refine ⟨htendL0.congr' ?_, htendR0.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
    rw [abs_of_neg (sub_neg.2 hx.2), neg_sub]
  · filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
    rw [abs_of_pos (sub_pos.2 hx.1)]

/-- Assertion `(1.1.1b)` (`Th 1.1`, `main.tex:540-541`): for every `y ∈ V¹_a(Ω)`, there exist
`x₁ ∈ (c, 1)` and `x₂ ∈ (1, d)` and a canonical representative `yRep` coinciding a.e. with `y` on
`(x₁, x₂)` such that `yRep(x) = o(|x - 1|^(-1/2))` as `x → 1` (`x ≠ 1`). -/
theorem exists_littleO_inv_sqrt_abs_sub_one (V : V1aSpace D W)
    {y : WeightedH1Jet D W} (hy : y ∈ V.submodule) :
    ∃ x₁ ∈ Ioo D.c 1, ∃ x₂ ∈ Ioo 1 D.d, ∃ yRep : ℝ → ℝ,
      (y.value : ℝ → ℝ) =ᵐ[volume.restrict (Ioo x₁ x₂)] yRep ∧
      yRep =o[𝓝[≠] 1] (fun x ↦ |x - 1| ^ (-(1 / 2 : ℝ))) := by
  let yW : W1a D W := ⟨y, V.le_w1a hy⟩
  let x₁ : ℝ := (D.c + 1) / 2
  let x₂ : ℝ := (1 + D.d) / 2
  have hx₁ : x₁ ∈ Ioo D.c 1 := ⟨by dsimp [x₁]; linarith [D.hc_lt_one],
    by dsimp [x₁]; linarith [D.hc_lt_one]⟩
  have hx₂ : x₂ ∈ Ioo 1 D.d := ⟨by dsimp [x₂]; linarith [D.one_lt_hd],
    by dsimp [x₂]; linarith [D.one_lt_hd]⟩
  let yRep : ℝ → ℝ := fun x ↦ if x < 1 then leftRep D W yW x else rightRep D W yW x
  have hsub : Ioo x₁ x₂ ⊆ D.omega := Ioo_subset_Ioo hx₁.1.le hx₂.2.le
  have hae : (y.value : ℝ → ℝ) =ᵐ[volume.restrict (Ioo x₁ x₂)] yRep :=
    (piecewiseRep_ae_eq_value D W yW).symm.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  obtain ⟨htL, htR⟩ := tendsto_abs_sub_one_mul_rep_sq_at_one V hy
  have ht_sq : Tendsto (fun x ↦ |x - 1| * (yRep x) ^ 2) (𝓝[≠] 1) (𝓝 0) := by
    rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    refine ⟨htL.congr' ?_, htR.congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      simp only [yRep, hx, ↓reduceIte]; rfl
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      simp only [yRep, not_lt.2 hx.le, ↓reduceIte]; rfl
  have ht_sqrt : Tendsto (fun x ↦ Real.sqrt (|x - 1| * (yRep x) ^ 2)) (𝓝[≠] 1) (𝓝 0) :=
    Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp ht_sq
  refine ⟨x₁, hx₁, x₂, hx₂, yRep, hae, ?_⟩
  rw [← Asymptotics.isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto']
  · refine ht_sqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 1)
    have hpos : 0 < |x - 1| := abs_pos.2 (sub_ne_zero.2 hx)
    rw [Real.norm_eq_abs, Real.sqrt_mul hpos.le, Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow,
      Real.rpow_neg hpos.le, div_inv_eq_mul, mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 1) h0
    exact False.elim ((Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hx)) _).ne' h0)

/-- Assertion `(1.1.1d)` (`Th 1.1`, `main.tex:542-543`): under strong degeneration
`1/a ∉ L¹(Ω)`, every `y ∈ V²_a(Ω)` satisfies `hy.2.fluxCont 1 = 0` and
`lim_{x ↗ 1} a(x) y'(x) = lim_{x ↘ 1} a(x) y'(x) = 0`. -/
theorem tendsto_flux_eq_zero_at_one_of_strong (hstrong : W.IsStrongDegeneration)
    (V : V1aSpace D W) {y : WeightedH1Jet D W} (hy : y ∈ v2aSubmodule V) :
    let yW : W1a D W := ⟨y, V.le_w1a hy.1⟩
    hy.2.fluxCont 1 = 0 ∧
      Tendsto (fun x ↦ W.a x * deriv (leftRep D W yW) x) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ W.a x * deriv (rightRep D W yW) x) (𝓝[>] 1) (𝓝 0) := by
  intro yW
  have hL0 : hy.2.fluxCont 1 = 0 := by
    by_contra hne
    let L : ℝ := hy.2.fluxCont 1
    have hL_pos : 0 < |L| := abs_pos.2 hne
    have hcont : ContinuousAt (fun x ↦ |hy.2.fluxCont x|) 1 :=
      continuous_abs.continuousAt.comp hy.2.continuous_fluxCont.continuousAt
    have hev : ∀ᶠ x in 𝓝 1, |L| / 2 < |hy.2.fluxCont x| :=
      hcont.eventually (lt_mem_nhds (half_lt_self hL_pos))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r₀, hr₀, hr₀_lt⟩ := hev
    let r : ℝ := min (r₀ / 2) (min ((1 - D.c) / 2) ((D.d - 1) / 2))
    have hr_pos : 0 < r := lt_min (by positivity)
      (lt_min (div_pos (sub_pos.2 D.hc_lt_one) zero_lt_two)
        (div_pos (sub_pos.2 D.one_lt_hd) zero_lt_two))
    have hr_le_r0 : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hr_c : D.c < 1 - r := by
      have : r ≤ (1 - D.c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [D.hc_lt_one]
    have hr_d : 1 + r < D.d := by
      have : r ≤ (D.d - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [D.one_lt_hd]
    have hint_mid : IntegrableOn (fun x ↦ (W.a x)⁻¹) (Ioo (1 - r) (1 + r)) := by
      have hint_w : IntegrableOn (fun x ↦ W.a x * (y.deriv x) ^ 2) D.omega := by
        rw [← integrable_weightedMeasure_iff]
        exact (Lp.memLp y.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
      have hsub_mid : Ioo (1 - r) (1 + r) ⊆ D.omega := Ioo_subset_Ioo hr_c.le hr_d.le
      have hdom : IntegrableOn (fun x ↦ (4 / L ^ 2) * (W.a x * (y.deriv x) ^ 2))
          (Ioo (1 - r) (1 + r)) :=
        (hint_w.mono_set hsub_mid).const_mul (4 / L ^ 2)
      have hmeas_inv : AEStronglyMeasurable (fun x ↦ (W.a x)⁻¹)
          (volume.restrict (Ioo (1 - r) (1 + r))) := by
        have h_eq : volume.restrict (Ioo (1 - r) (1 + r)) =
            volume.restrict (Ioo (1 - r) (1 + r) \ {1}) := by
          refine Measure.restrict_congr_set ?_
          filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
          exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
        rw [h_eq]
        have hsub_sdiff : Ioo (1 - r) (1 + r) \ {1} ⊆ D.omegaClosure :=
          fun x hx ↦ Ioo_subset_Icc_self (hsub_mid hx.1)
        exact ((W.a_continuousOn.mono hsub_sdiff).inv₀
          fun x hx ↦ (W.a_pos x (hsub_sdiff hx) hx.2).ne')
          |>.aestronglyMeasurable (isOpen_Ioo.sdiff isClosed_singleton).measurableSet
      refine hdom.mono' hmeas_inv ?_
      have hflux_ae := hy.2.fluxCont_ae_eq.filter_mono
        (ae_mono (Measure.restrict_mono hsub_mid le_rfl))
      filter_upwards [hflux_ae, ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hfx hx hx1
      have ha_pos : 0 < W.a x := W.a_pos x (Ioo_subset_Icc_self (hsub_mid hx)) hx1
      have hdist : dist x 1 < r₀ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1, hr_le_r0], by linarith [hx.2, hr_le_r0]⟩
      have hgt := hr₀_lt hdist
      have hsq_gt : L ^ 2 / 4 ≤ (hy.2.fluxCont x) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hgt.le 2
        rwa [div_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      have hL2_pos : 0 < L ^ 2 := sq_pos_of_ne_zero hne
      have hfx2 : (hy.2.fluxCont x) ^ 2 / W.a x = W.a x * (y.deriv x) ^ 2 := by
        rw [hfx]; field_simp [ha_pos.ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 ha_pos.le), ← hfx2]
      calc
        (W.a x)⁻¹ = (4 / L ^ 2) * ((L ^ 2 / 4) / W.a x) := by
          have hL_ne : L ≠ 0 := hne
          field_simp [hL_ne, ha_pos.ne']
        _ ≤ (4 / L ^ 2) * ((hy.2.fluxCont x) ^ 2 / W.a x) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_gt ha_pos.le) (by positivity)
    have hint_L : IntegrableOn (fun x ↦ (W.a x)⁻¹) (Ioo D.c (1 - r / 2)) := by
      have hc : ContinuousOn (fun x ↦ (W.a x)⁻¹) (Icc D.c (1 - r / 2)) :=
        (W.a_continuousOn.mono (Icc_subset_Icc_right (by linarith [D.one_lt_hd]))).inv₀
          fun x hx ↦ (W.a_pos x ⟨hx.1, by linarith [hx.2, D.one_lt_hd]⟩ (by linarith [hx.2])).ne'
      exact (hc.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    have hint_R : IntegrableOn (fun x ↦ (W.a x)⁻¹) (Ioo (1 + r / 2) D.d) := by
      have hc : ContinuousOn (fun x ↦ (W.a x)⁻¹) (Icc (1 + r / 2) D.d) :=
        (W.a_continuousOn.mono (Icc_subset_Icc_left (by linarith [D.hc_lt_one]))).inv₀
          fun x hx ↦ (W.a_pos x ⟨by linarith [hx.1, D.hc_lt_one], hx.2⟩ (by linarith [hx.1])).ne'
      exact (hc.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    have hcov : D.omega ⊆ Ioo D.c (1 - r / 2) ∪ Ioo (1 - r) (1 + r) ∪ Ioo (1 + r / 2) D.d := by
      intro x hx
      rcases lt_or_ge x (1 - r / 2) with h1 | h1
      · exact Or.inl (Or.inl ⟨hx.1, h1⟩)
      · rcases lt_or_ge (1 + r / 2) x with h2 | h2
        · exact Or.inr ⟨h2, hx.2⟩
        · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    exact (W.isStrongDegeneration_iff.1 hstrong)
      (((hint_L.union hint_mid).union hint_R).mono_set hcov)
  obtain ⟨htL, htR⟩ := tendsto_flux_at_one_of_mem_w2a (v2aSubmodule_le_w2aSubmodule V hy)
  rw [hL0] at htL htR
  exact ⟨hL0, htL, htR⟩

/-- Bound `(A.2)` (`main.tex:638`) under strong degeneration: for every `φ ∈ V²_a(Ω)` and every
`x ∈ Ω̄`, `|φ_flux(x)| ≤ √|x - 1| ‖(a φ_x)_x‖_{L²(Ω)}`. -/
theorem abs_fluxCont_le_sqrt_abs_sub_one_mul_norm (hstrong : W.IsStrongDegeneration)
    (V : V1aSpace D W) {φ : WeightedH1Jet D W} (hφ : φ ∈ v2aSubmodule V)
    {x : ℝ} (hx : x ∈ D.omegaClosure) :
    |hφ.2.fluxCont x| ≤ Real.sqrt |x - 1| * ‖hφ.2.fluxDeriv‖ := by
  have h1 := (tendsto_flux_eq_zero_at_one_of_strong hstrong V hφ).1
  have hint_eq := hφ.2.integral_fluxDeriv_eq_sub D.one_mem_omegaClosure hx
  rw [h1, sub_zero] at hint_eq
  rw [← hint_eq]
  rcases eq_or_ne x 1 with rfl | hne
  · simp
  have hsub_om : uIoo 1 x ⊆ D.omega := by
    rw [uIoo]
    exact Ioo_subset_Ioo (le_min D.hc_lt_one.le hx.1) (max_le D.one_lt_hd.le hx.2)
  have : IsFiniteMeasure (volume.restrict (uIoo 1 x)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoo, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hmem : MemLp (hφ.2.fluxDeriv : ℝ → ℝ) 2 (volume.restrict (uIoo 1 x)) :=
    (Lp.memLp hφ.2.fluxDeriv).mono_measure (Measure.restrict_mono hsub_om le_rfl)
  have h1_int : ∫ r in uIoo 1 x, ‖(hφ.2.fluxDeriv : ℝ → ℝ) r‖ ≤
      ((volume.restrict (uIoo 1 x) univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) *
        (eLpNorm (hφ.2.fluxDeriv : ℝ → ℝ) 2 (volume.restrict (uIoo 1 x))).toReal :=
    hmem.integral_norm_le_mul_eLpNorm one_le_two
  have hvol : ((volume.restrict (uIoo 1 x) univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) =
      Real.sqrt |x - 1| := by
    rw [Measure.restrict_apply_univ, uIoo, Real.volume_Ioo, max_sub_min_eq_abs, abs_sub_comm,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _),
      show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hnorm_le : (eLpNorm (hφ.2.fluxDeriv : ℝ → ℝ) 2 (volume.restrict (uIoo 1 x))).toReal ≤
      ‖hφ.2.fluxDeriv‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top hφ.2.fluxDeriv).ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub_om le_rfl))
  have habs_int : |∫ r in (1 : ℝ)..x, hφ.2.fluxDeriv r| ≤
      ∫ r in uIoo 1 x, ‖(hφ.2.fluxDeriv : ℝ → ℝ) r‖ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hlt.le,
        integral_Ioc_eq_integral_Ioo, uIoo_of_ge hlt.le]
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioo x 1))
          (hφ.2.fluxDeriv : ℝ → ℝ))
    · rw [intervalIntegral.integral_of_le hgt.le, integral_Ioc_eq_integral_Ioo, uIoo_of_le hgt.le]
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioo 1 x))
          (hφ.2.fluxDeriv : ℝ → ℝ))
  rw [hvol] at h1_int
  exact habs_int.trans (h1_int.trans
    (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)))

/-- Assertion `(1.1.1ee)` (`Th 1.1`, `main.tex:546-547`): under strong degeneration
`1/a ∉ L¹(Ω)`, for all `y ∈ V¹_a(Ω)` and `φ ∈ V²_a(Ω)`,
`lim_{x ↗ 1} a(x) φ'(x) y(x) = lim_{x ↘ 1} a(x) φ'(x) y(x) = 0`. -/
theorem tendsto_flux_mul_rep_at_one_of_strong (hstrong : W.IsStrongDegeneration)
    (V : V1aSpace D W) {y φ : WeightedH1Jet D W} (hy : y ∈ V.submodule)
    (hφ : φ ∈ v2aSubmodule V) :
    let yW : W1a D W := ⟨y, V.le_w1a hy⟩
    let φW : W1a D W := ⟨φ, V.le_w1a hφ.1⟩
    Tendsto (fun x ↦ W.a x * deriv (leftRep D W φW) x * leftRep D W yW x) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ W.a x * deriv (rightRep D W φW) x * rightRep D W yW x) (𝓝[>] 1) (𝓝 0) := by
  intro yW φW
  obtain ⟨htL, htR⟩ := tendsto_abs_sub_one_mul_rep_sq_at_one V hy
  have hsqrtL : Tendsto (fun x ↦ ‖hφ.2.fluxDeriv‖ *
      Real.sqrt (|x - 1| * (leftRep D W yW x) ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    simpa [Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp htL).const_mul ‖hφ.2.fluxDeriv‖
  have hsqrtR : Tendsto (fun x ↦ ‖hφ.2.fluxDeriv‖ *
      Real.sqrt (|x - 1| * (rightRep D W yW x) ^ 2)) (𝓝[>] 1) (𝓝 0) := by
    simpa [Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp htR).const_mul ‖hφ.2.fluxDeriv‖
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.2 ?_, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrtL
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
    rw [Real.norm_eq_abs, abs_mul, hφ.2.a_mul_deriv_leftRep (V.le_w1a hφ.1) hx,
      Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq_eq_abs, ← mul_assoc,
      mul_comm ‖hφ.2.fluxDeriv‖ (Real.sqrt |x - 1|)]
    exact mul_le_mul_of_nonneg_right
      (abs_fluxCont_le_sqrt_abs_sub_one_mul_norm hstrong V hφ
        ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩) (abs_nonneg _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrtR
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
    rw [Real.norm_eq_abs, abs_mul, hφ.2.a_mul_deriv_rightRep (V.le_w1a hφ.1) hx,
      Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq_eq_abs, ← mul_assoc,
      mul_comm ‖hφ.2.fluxDeriv‖ (Real.sqrt |x - 1|)]
    exact mul_le_mul_of_nonneg_right
      (abs_fluxCont_le_sqrt_abs_sub_one_mul_norm hstrong V hφ
        ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩) (abs_nonneg _)

/-- Assertion `(1.1.1e)` (`Th 1.1`, `main.tex:544-545`): for every `y ∈ V²_a(Ω)`,
`lim_{x ↗ 1} |x - 1| a(x) y'(x)² = lim_{x ↘ 1} |x - 1| a(x) y'(x)² = 0`. -/
theorem tendsto_abs_sub_one_mul_a_deriv_sq_at_one (V : V1aSpace D W)
    {y : WeightedH1Jet D W} (hy : y ∈ v2aSubmodule V) :
    let yW : W1a D W := ⟨y, V.le_w1a hy.1⟩
    Tendsto (fun x ↦ |x - 1| * W.a x * (deriv (leftRep D W yW) x) ^ 2) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ |x - 1| * W.a x * (deriv (rightRep D W yW) x) ^ 2) (𝓝[>] 1) (𝓝 0) := by
  intro yW
  let b₀ : ℝ := (max D.c W.x1Star + 1) / 2
  have hb₀_mem : b₀ ∈ Ioo D.c 1 ∧ W.x1Star < b₀ := by
    refine ⟨⟨by dsimp [b₀]; linarith [le_max_left D.c W.x1Star, D.hc_lt_one],
      by dsimp [b₀]; linarith [max_lt D.hc_lt_one W.hx1Star.2]⟩,
      by dsimp [b₀]; linarith [le_max_right D.c W.x1Star, W.hx1Star.2]⟩
  let a₀ : ℝ := (1 + min D.d W.x2Star) / 2
  have ha₀_mem : a₀ ∈ Ioo 1 D.d ∧ a₀ < W.x2Star := by
    refine ⟨⟨by dsimp [a₀]; linarith [lt_min D.one_lt_hd W.hx2Star.1],
      by dsimp [a₀]; linarith [min_le_left D.d W.x2Star, D.one_lt_hd]⟩,
      by dsimp [a₀]; linarith [min_le_right D.d W.x2Star, W.hx2Star.1]⟩
  have hint_w : IntegrableOn (fun x ↦ W.a x * (y.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp y.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_der2 : IntegrableOn (fun x ↦ (x - 1) ^ 2 * (y.deriv x) ^ 2) D.omega :=
    (integral_sq_sub_one_mul_deriv_sq_le y).1
  have hint_f2 : IntegrableOn (fun x ↦ (hy.2.fluxDeriv x) ^ 2) D.omega :=
    (Lp.memLp hy.2.fluxDeriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  -- Left half `(b₀, 1)`
  let qL : ℝ → ℝ := fun s ↦ (1 - s) / W.a s
  let qL' : ℝ → ℝ := fun s ↦ (-W.a s - (1 - s) * weightDeriv D W.a s) / (W.a s) ^ 2
  let vL : ℝ → ℝ := fun s ↦ qL s * (hy.2.fluxCont s) ^ 2
  let dvL : ℝ → ℝ := fun s ↦ qL' s * (hy.2.fluxCont s) ^ 2 +
    2 * qL s * hy.2.fluxCont s * hy.2.fluxDeriv s
  have hdvL_int : IntegrableOn dvL (Ioo b₀ 1) := by
    have hsubL : Ioo b₀ 1 ⊆ D.omega :=
      Ioo_subset_Ioo hb₀_mem.1.1.le D.one_lt_hd.le
    have hdomL : IntegrableOn (fun s ↦ (1 + W.mu1) * (W.a s * (y.deriv s) ^ 2) +
        ((s - 1) ^ 2 * (y.deriv s) ^ 2 + (hy.2.fluxDeriv s) ^ 2)) (Ioo b₀ 1) :=
      ((hint_w.mono_set hsubL).const_mul (1 + W.mu1)).add
        ((hint_der2.mono_set hsubL).add (hint_f2.mono_set hsubL))
    have hmeas_qL' : ContinuousOn qL' (Ioo b₀ 1) := by
      have hsub1 : Ioo b₀ 1 ⊆ D.omega1 := fun s hs ↦ ⟨hb₀_mem.1.1.le.trans hs.1.le, hs.2⟩
      refine ((W.a_continuousOn.mono (hsub1.trans D.omega1_subset_omegaClosure)).neg.sub
        ((continuousOn_const.sub continuousOn_id).mul
          (W.continuousOn_weightDeriv_left.mono hsub1))).div
        (((W.a_continuousOn.mono (hsub1.trans D.omega1_subset_omegaClosure)).pow 2)) fun s hs ↦ ?_
      exact pow_ne_zero 2 (W.a_pos s ⟨hb₀_mem.1.1.le.trans hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩
        hs.2.ne).ne'
    have hmeas_qL : ContinuousOn qL (Ioo b₀ 1) :=
      (continuousOn_const.sub continuousOn_id).div
        (W.a_continuousOn.mono fun s hs ↦
          ⟨hb₀_mem.1.1.le.trans hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩)
        fun s hs ↦ (W.a_pos s ⟨hb₀_mem.1.1.le.trans hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩
          hs.2.ne).ne'
    have hmeas_dvL : AEStronglyMeasurable dvL (volume.restrict (Ioo b₀ 1)) :=
      ((hmeas_qL'.mul (hy.2.continuous_fluxCont.continuousOn.pow 2)).aestronglyMeasurable
        measurableSet_Ioo).add
        ((((continuousOn_const.mul hmeas_qL).mul hy.2.continuous_fluxCont.continuousOn)
          |>.aestronglyMeasurable measurableSet_Ioo).mul
          ((Lp.memLp hy.2.fluxDeriv).aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hsubL le_rfl)))
    refine hdomL.mono' hmeas_dvL ?_
    filter_upwards [hy.2.fluxCont_ae_eq.filter_mono (ae_mono (Measure.restrict_mono hsubL le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with s hfs hs
    have ha_pos : 0 < W.a s :=
      W.a_pos s ⟨hb₀_mem.1.1.le.trans hs.1.le, hs.2.le.trans D.one_lt_hd.le⟩ hs.2.ne
    have h1s : 0 < 1 - s := sub_pos.2 hs.2
    have hrat : leftWeightRatio D W.a s ≤ W.mu1 :=
      W.leftWeightRatio_le_mu1 ⟨hb₀_mem.2.le.trans hs.1.le, hs.2⟩
    rw [leftWeightRatio_def, div_le_iff₀ ha_pos] at hrat
    have hterm1 : |qL' s * (hy.2.fluxCont s) ^ 2| ≤ (1 + W.mu1) * (W.a s * (y.deriv s) ^ 2) := by
      rw [hfs, abs_mul, abs_of_nonneg (sq_nonneg (W.a s * y.deriv s))]
      have hq_eq : |qL' s| * (W.a s * y.deriv s) ^ 2 =
          |-W.a s - (1 - s) * weightDeriv D W.a s| * (y.deriv s) ^ 2 := by
        dsimp only [qL']
        rw [abs_div, abs_pow, abs_of_pos ha_pos]
        field_simp [ha_pos.ne']
      rw [hq_eq]
      have habs_num : |-W.a s - (1 - s) * weightDeriv D W.a s| ≤ (1 + W.mu1) * W.a s := by
        have h1 := abs_add_le (-W.a s) (-((1 - s) * weightDeriv D W.a s))
        rw [← sub_eq_add_neg, abs_neg, abs_neg, abs_of_pos ha_pos, abs_mul,
          abs_of_pos h1s] at h1
        linarith
      calc
        |-W.a s - (1 - s) * weightDeriv D W.a s| * (y.deriv s) ^ 2
            ≤ ((1 + W.mu1) * W.a s) * (y.deriv s) ^ 2 :=
              mul_le_mul_of_nonneg_right habs_num (sq_nonneg _)
        _ = (1 + W.mu1) * (W.a s * (y.deriv s) ^ 2) := mul_assoc _ _ _
    have hterm2 : |2 * qL s * hy.2.fluxCont s * hy.2.fluxDeriv s| ≤
        (s - 1) ^ 2 * (y.deriv s) ^ 2 + (hy.2.fluxDeriv s) ^ 2 := by
      have hsimp : 2 * qL s * hy.2.fluxCont s * hy.2.fluxDeriv s =
          2 * ((1 - s) * y.deriv s) * hy.2.fluxDeriv s := by
        dsimp only [qL]; rw [hfs]; field_simp [ha_pos.ne']
      rw [hsimp]
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        nlinarith [sq_nonneg ((1 - s) * y.deriv s - hy.2.fluxDeriv s),
          sq_nonneg ((1 - s) * y.deriv s + hy.2.fluxDeriv s)]
    dsimp only [dvL, Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hftc_vL : ∀ b ∈ Ioo b₀ 1, vL b = vL b₀ + ∫ s in Ioo b₀ b, dvL s := by
    intro b hb
    have hsub_cc : Icc b₀ b ⊆ Ioo D.c 1 := fun s hs ↦
      ⟨hb₀_mem.1.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hqL'_cont : ContinuousOn qL' (Icc b₀ b) := by
      have hsub1 : Icc b₀ b ⊆ D.omega1 := fun s hs ↦ ⟨(hsub_cc hs).1.le, (hsub_cc hs).2⟩
      refine ((W.a_continuousOn.mono (hsub1.trans D.omega1_subset_omegaClosure)).neg.sub
        ((continuousOn_const.sub continuousOn_id).mul
          (W.continuousOn_weightDeriv_left.mono hsub1))).div
        ((W.a_continuousOn.mono (hsub1.trans D.omega1_subset_omegaClosure)).pow 2) fun s hs ↦ ?_
      exact pow_ne_zero 2 (W.a_pos s ⟨(hsub_cc hs).1.le, (hsub_cc hs).2.le.trans D.one_lt_hd.le⟩
        (hsub_cc hs).2.ne).ne'
    have hqL_deriv : ∀ s ∈ Icc b₀ b, HasDerivAt qL (qL' s) s := fun s hs ↦ by
      have hs_oo := hsub_cc hs
      have ha_ne : W.a s ≠ 0 :=
        (W.a_pos s ⟨hs_oo.1.le, hs_oo.2.le.trans D.one_lt_hd.le⟩ hs_oo.2.ne).ne'
      have hd := ((hasDerivAt_id s).const_sub 1).div (W.hasDerivAt_left hs_oo) ha_ne
      exact hd.congr_deriv (by dsimp [qL']; rw [W.weightDeriv_eq_deriv_left hs_oo]; ring)
    have hqL_ac : AbsolutelyContinuousOnInterval qL b₀ b := by
      have hqL_eq : ∀ s ∈ Icc b₀ b, qL s = qL b₀ + ∫ r in b₀..s, qL' r := fun s hs ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (fun t ht ↦ (hqL_deriv t ⟨ht.1, ht.2.trans hs.2⟩).continuousAt.continuousWithinAt)
          (fun t ht ↦ hqL_deriv t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
          ((hqL'_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        linarith
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ qL b₀) b₀ b :=
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
      have hprim : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in b₀..s, qL' r) b₀ b :=
        (hqL'_cont.intervalIntegrable_of_Icc hb.1.le)
          |>.absolutelyContinuousOnInterval_intervalIntegral'
            (by rw [uIcc_of_le hb.1.le]; exact left_mem_Icc.2 hb.1.le)
      refine (hconst.add hprim).congr fun s hs ↦ ?_
      rw [uIcc_of_le hb.1.le] at hs
      exact (hqL_eq s hs).symm
    have hflux_ac : AbsolutelyContinuousOnInterval hy.2.fluxCont b₀ b :=
      hy.2.absolutelyContinuousOnInterval_fluxCont.mono (by
        rw [uIcc_of_le hb.1.le, uIcc_of_le D.c_le_d]
        exact fun s hs ↦ ⟨(hsub_cc hs).1.le, (hsub_cc hs).2.le.trans D.one_lt_hd.le⟩)
    have hvL_ac : AbsolutelyContinuousOnInterval vL b₀ b :=
      hqL_ac.mul ((hflux_ac.mul hflux_ac).congr fun s _ ↦ (sq (hy.2.fluxCont s)).symm)
    have hae_vL : ∀ᵐ s, s ∈ uIoc b₀ b → HasDerivAt vL (dvL s) s := by
      filter_upwards [hy.2.ae_hasDerivAt_fluxCont] with s hs hmem
      rw [uIoc_of_le hb.1.le] at hmem
      have hmem_cd : s ∈ uIoc D.c D.d := by
        rw [uIoc_of_le D.c_le_d]
        exact ⟨hb₀_mem.1.1.trans hmem.1, (hmem.2.trans_lt (hb.2.trans D.one_lt_hd)).le⟩
      have hd_sq : HasDerivAt (fun t ↦ (hy.2.fluxCont t) ^ 2)
          (2 * hy.2.fluxCont s * hy.2.fluxDeriv s) s :=
        (((hs hmem_cd).mul (hs hmem_cd)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (hy.2.fluxCont t))).congr_deriv (by ring)
      exact ((hqL_deriv s ⟨hmem.1.le, hmem.2⟩).mul hd_sq).congr_deriv (by dsimp [dvL]; ring)
    have h := hvL_ac.integral_eq_sub_of_ae_hasDerivAt hae_vL
    rw [intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo] at h
    linarith
  have htend_vL : Tendsto (fun b ↦ (1 - b) * ((hy.2.fluxCont b) ^ 2 / W.a b)) (𝓝[<] 1)
      (𝓝 (vL b₀ + ∫ s in Ioo b₀ 1, dvL s)) := by
    refine ((tendsto_setIntegral_Ioo_left hb₀_mem.1.2 hdvL_int).const_add _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hb₀_mem.1.2] with b hb
    rw [← hftc_vL b hb]
    dsimp only [vL, qL]
    ring
  have hint_gfluxL : IntegrableOn (fun x ↦ (hy.2.fluxCont x) ^ 2 / W.a x) (Ioo b₀ 1) := by
    have hsubL : Ioo b₀ 1 ⊆ D.omega := Ioo_subset_Ioo hb₀_mem.1.1.le D.one_lt_hd.le
    refine (hint_w.mono_set hsubL).congr ?_
    filter_upwards [hy.2.fluxCont_ae_eq.filter_mono
      (ae_mono (Measure.restrict_mono hsubL le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with x hfx hx
    have ha_ne : W.a x ≠ 0 :=
      (W.a_pos x ⟨hb₀_mem.1.1.le.trans hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩ hx.2.ne).ne'
    rw [hfx]; field_simp [ha_ne]
  have hvL_lim0 := eq_zero_of_tendsto_one_sub_mul_left hb₀_mem.1.2 hint_gfluxL
    (fun x hx ↦ div_nonneg (sq_nonneg _)
      (W.a_nonneg_omegaClosure ⟨hb₀_mem.1.1.le.trans hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩))
    htend_vL
  rw [hvL_lim0] at htend_vL
  -- Right half `(1, a₀)`
  let qR : ℝ → ℝ := fun s ↦ (s - 1) / W.a s
  let qR' : ℝ → ℝ := fun s ↦ (W.a s - (s - 1) * weightDeriv D W.a s) / (W.a s) ^ 2
  let vR : ℝ → ℝ := fun s ↦ qR s * (hy.2.fluxCont s) ^ 2
  let dvR : ℝ → ℝ := fun s ↦ qR' s * (hy.2.fluxCont s) ^ 2 +
    2 * qR s * hy.2.fluxCont s * hy.2.fluxDeriv s
  have hdvR_int : IntegrableOn dvR (Ioo 1 a₀) := by
    have hsubR : Ioo 1 a₀ ⊆ D.omega :=
      Ioo_subset_Ioo D.hc_lt_one.le ha₀_mem.1.2.le
    have hdomR : IntegrableOn (fun s ↦ (1 + W.mu2) * (W.a s * (y.deriv s) ^ 2) +
        ((s - 1) ^ 2 * (y.deriv s) ^ 2 + (hy.2.fluxDeriv s) ^ 2)) (Ioo 1 a₀) :=
      ((hint_w.mono_set hsubR).const_mul (1 + W.mu2)).add
        ((hint_der2.mono_set hsubR).add (hint_f2.mono_set hsubR))
    have hmeas_qR' : ContinuousOn qR' (Ioo 1 a₀) := by
      have hsub2 : Ioo 1 a₀ ⊆ D.omega2 := fun s hs ↦ ⟨hs.1, hs.2.le.trans ha₀_mem.1.2.le⟩
      refine ((W.a_continuousOn.mono (hsub2.trans D.omega2_subset_omegaClosure)).sub
        ((continuousOn_id.sub continuousOn_const).mul
          (W.continuousOn_weightDeriv_right.mono hsub2))).div
        ((W.a_continuousOn.mono (hsub2.trans D.omega2_subset_omegaClosure)).pow 2) fun s hs ↦ ?_
      exact pow_ne_zero 2 (W.a_pos s ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le.trans ha₀_mem.1.2.le⟩
        hs.1.ne').ne'
    have hmeas_qR : ContinuousOn qR (Ioo 1 a₀) :=
      (continuousOn_id.sub continuousOn_const).div
        (W.a_continuousOn.mono fun s hs ↦
          ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le.trans ha₀_mem.1.2.le⟩)
        fun s hs ↦ (W.a_pos s ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le.trans ha₀_mem.1.2.le⟩
          hs.1.ne').ne'
    have hmeas_dvR : AEStronglyMeasurable dvR (volume.restrict (Ioo 1 a₀)) :=
      ((hmeas_qR'.mul (hy.2.continuous_fluxCont.continuousOn.pow 2)).aestronglyMeasurable
        measurableSet_Ioo).add
        ((((continuousOn_const.mul hmeas_qR).mul hy.2.continuous_fluxCont.continuousOn)
          |>.aestronglyMeasurable measurableSet_Ioo).mul
          ((Lp.memLp hy.2.fluxDeriv).aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hsubR le_rfl)))
    refine hdomR.mono' hmeas_dvR ?_
    filter_upwards [hy.2.fluxCont_ae_eq.filter_mono (ae_mono (Measure.restrict_mono hsubR le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with s hfs hs
    have ha_pos : 0 < W.a s :=
      W.a_pos s ⟨D.hc_lt_one.le.trans hs.1.le, hs.2.le.trans ha₀_mem.1.2.le⟩ hs.1.ne'
    have hs1 : 0 < s - 1 := sub_pos.2 hs.1
    have hrat : rightWeightRatio D W.a s ≤ W.mu2 :=
      W.rightWeightRatio_le_mu2 ⟨hs.1, hs.2.le.trans ha₀_mem.2.le⟩
    rw [rightWeightRatio_def, div_le_iff₀ ha_pos] at hrat
    have hterm1 : |qR' s * (hy.2.fluxCont s) ^ 2| ≤ (1 + W.mu2) * (W.a s * (y.deriv s) ^ 2) := by
      rw [hfs, abs_mul, abs_of_nonneg (sq_nonneg (W.a s * y.deriv s))]
      have hq_eq : |qR' s| * (W.a s * y.deriv s) ^ 2 =
          |W.a s - (s - 1) * weightDeriv D W.a s| * (y.deriv s) ^ 2 := by
        dsimp only [qR']
        rw [abs_div, abs_pow, abs_of_pos ha_pos]
        field_simp [ha_pos.ne']
      rw [hq_eq]
      have habs_num : |W.a s - (s - 1) * weightDeriv D W.a s| ≤ (1 + W.mu2) * W.a s := by
        have h1 := abs_sub (W.a s) ((s - 1) * weightDeriv D W.a s)
        rw [abs_of_pos ha_pos, abs_mul, abs_of_pos hs1] at h1
        linarith
      calc
        |W.a s - (s - 1) * weightDeriv D W.a s| * (y.deriv s) ^ 2
            ≤ ((1 + W.mu2) * W.a s) * (y.deriv s) ^ 2 :=
              mul_le_mul_of_nonneg_right habs_num (sq_nonneg _)
        _ = (1 + W.mu2) * (W.a s * (y.deriv s) ^ 2) := mul_assoc _ _ _
    have hterm2 : |2 * qR s * hy.2.fluxCont s * hy.2.fluxDeriv s| ≤
        (s - 1) ^ 2 * (y.deriv s) ^ 2 + (hy.2.fluxDeriv s) ^ 2 := by
      have hsimp : 2 * qR s * hy.2.fluxCont s * hy.2.fluxDeriv s =
          2 * ((s - 1) * y.deriv s) * hy.2.fluxDeriv s := by
        dsimp only [qR]; rw [hfs]; field_simp [ha_pos.ne']
      rw [hsimp]
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        nlinarith [sq_nonneg ((s - 1) * y.deriv s - hy.2.fluxDeriv s),
          sq_nonneg ((s - 1) * y.deriv s + hy.2.fluxDeriv s)]
    dsimp only [dvR, Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hftc_vR : ∀ a ∈ Ioo 1 a₀, vR a = vR a₀ - ∫ s in Ioo a a₀, dvR s := by
    intro a ha
    have hsub_cc : Icc a a₀ ⊆ Ioo 1 D.d := fun s hs ↦
      ⟨ha.1.trans_le hs.1, hs.2.trans_lt ha₀_mem.1.2⟩
    have hqR'_cont : ContinuousOn qR' (Icc a a₀) := by
      have hsub2 : Icc a a₀ ⊆ D.omega2 := fun s hs ↦ ⟨(hsub_cc hs).1, (hsub_cc hs).2.le⟩
      refine ((W.a_continuousOn.mono (hsub2.trans D.omega2_subset_omegaClosure)).sub
        ((continuousOn_id.sub continuousOn_const).mul
          (W.continuousOn_weightDeriv_right.mono hsub2))).div
        ((W.a_continuousOn.mono (hsub2.trans D.omega2_subset_omegaClosure)).pow 2) fun s hs ↦ ?_
      exact pow_ne_zero 2 (W.a_pos s ⟨D.hc_lt_one.le.trans (hsub_cc hs).1.le, (hsub_cc hs).2.le⟩
        (hsub_cc hs).1.ne').ne'
    have hqR_deriv : ∀ s ∈ Icc a a₀, HasDerivAt qR (qR' s) s := fun s hs ↦ by
      have hs_oo := hsub_cc hs
      have ha_ne : W.a s ≠ 0 :=
        (W.a_pos s ⟨D.hc_lt_one.le.trans hs_oo.1.le, hs_oo.2.le⟩ hs_oo.1.ne').ne'
      have hd := ((hasDerivAt_id s).sub_const 1).div (W.hasDerivAt_right hs_oo) ha_ne
      exact hd.congr_deriv (by dsimp [qR']; rw [W.weightDeriv_eq_deriv_right hs_oo]; ring)
    have hqR_ac : AbsolutelyContinuousOnInterval qR a a₀ := by
      have hqR_eq : ∀ s ∈ Icc a a₀, qR s = qR a + ∫ r in a..s, qR' r := fun s hs ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (fun t ht ↦ (hqR_deriv t ⟨ht.1, ht.2.trans hs.2⟩).continuousAt.continuousWithinAt)
          (fun t ht ↦ hqR_deriv t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
          ((hqR'_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        linarith
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ qR a) a a₀ :=
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
      have hprim : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in a..s, qR' r) a a₀ :=
        (hqR'_cont.intervalIntegrable_of_Icc ha.2.le)
          |>.absolutelyContinuousOnInterval_intervalIntegral'
            (by rw [uIcc_of_le ha.2.le]; exact left_mem_Icc.2 ha.2.le)
      refine (hconst.add hprim).congr fun s hs ↦ ?_
      rw [uIcc_of_le ha.2.le] at hs
      exact (hqR_eq s hs).symm
    have hflux_ac : AbsolutelyContinuousOnInterval hy.2.fluxCont a a₀ :=
      hy.2.absolutelyContinuousOnInterval_fluxCont.mono (by
        rw [uIcc_of_le ha.2.le, uIcc_of_le D.c_le_d]
        exact fun s hs ↦ ⟨D.hc_lt_one.le.trans (hsub_cc hs).1.le, (hsub_cc hs).2.le⟩)
    have hvR_ac : AbsolutelyContinuousOnInterval vR a a₀ :=
      hqR_ac.mul ((hflux_ac.mul hflux_ac).congr fun s _ ↦ (sq (hy.2.fluxCont s)).symm)
    have hae_vR : ∀ᵐ s, s ∈ uIoc a a₀ → HasDerivAt vR (dvR s) s := by
      filter_upwards [hy.2.ae_hasDerivAt_fluxCont] with s hs hmem
      rw [uIoc_of_le ha.2.le] at hmem
      have hmem_cd : s ∈ uIoc D.c D.d := by
        rw [uIoc_of_le D.c_le_d]
        exact ⟨D.hc_lt_one.trans (ha.1.trans hmem.1), hmem.2.trans ha₀_mem.1.2.le⟩
      have hd_sq : HasDerivAt (fun t ↦ (hy.2.fluxCont t) ^ 2)
          (2 * hy.2.fluxCont s * hy.2.fluxDeriv s) s :=
        (((hs hmem_cd).mul (hs hmem_cd)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (hy.2.fluxCont t))).congr_deriv (by ring)
      exact ((hqR_deriv s ⟨hmem.1.le, hmem.2⟩).mul hd_sq).congr_deriv (by dsimp [dvR]; ring)
    have h := hvR_ac.integral_eq_sub_of_ae_hasDerivAt hae_vR
    rw [intervalIntegral.integral_of_le ha.2.le, integral_Ioc_eq_integral_Ioo] at h
    linarith
  have htend_vR : Tendsto (fun a ↦ (a - 1) * ((hy.2.fluxCont a) ^ 2 / W.a a)) (𝓝[>] 1)
      (𝓝 (vR a₀ - ∫ s in Ioo 1 a₀, dvR s)) := by
    refine (tendsto_const_nhds.sub
      (tendsto_setIntegral_Ioo_right ha₀_mem.1.1 hdvR_int)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha₀_mem.1.1] with a ha
    rw [← hftc_vR a ha]
    dsimp only [vR, qR]
    ring
  have hint_gfluxR : IntegrableOn (fun x ↦ (hy.2.fluxCont x) ^ 2 / W.a x) (Ioo 1 a₀) := by
    have hsubR : Ioo 1 a₀ ⊆ D.omega := Ioo_subset_Ioo D.hc_lt_one.le ha₀_mem.1.2.le
    refine (hint_w.mono_set hsubR).congr ?_
    filter_upwards [hy.2.fluxCont_ae_eq.filter_mono
      (ae_mono (Measure.restrict_mono hsubR le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with x hfx hx
    have ha_ne : W.a x ≠ 0 :=
      (W.a_pos x ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le.trans ha₀_mem.1.2.le⟩ hx.1.ne').ne'
    rw [hfx]; field_simp [ha_ne]
  have hvR_lim0 := eq_zero_of_tendsto_sub_one_mul_right ha₀_mem.1.1 hint_gfluxR
    (fun x hx ↦ div_nonneg (sq_nonneg _)
      (W.a_nonneg_omegaClosure ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le.trans ha₀_mem.1.2.le⟩))
    htend_vR
  rw [hvR_lim0] at htend_vR
  refine ⟨htend_vL.congr' ?_, htend_vR.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
    have ha_ne : W.a x ≠ 0 :=
      (W.a_pos x ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩ hx.2.ne).ne'
    have hfx := hy.2.a_mul_deriv_leftRep (V.le_w1a hy.1) hx
    dsimp only [yW]
    rw [abs_of_neg (sub_neg.2 hx.2), neg_sub, ← hfx]
    field_simp [ha_ne]
  · filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
    have ha_ne : W.a x ≠ 0 :=
      (W.a_pos x ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩ hx.1.ne').ne'
    have hfx := hy.2.a_mul_deriv_rightRep (V.le_w1a hy.1) hx
    dsimp only [yW]
    rw [abs_of_pos (sub_pos.2 hx.1), ← hfx]
    field_simp [ha_ne]

end StrongDegenerationTheorem
/-! ### `Remark 1.1.1` and Unified Boundary Integration by Parts (`main.tex:652-695`) -/

section UnifiedIntegrationByParts

variable {D : SpatialDomain} {W : DegenerateWeight D}

/-- `Remark 1.1.1` (`main.tex:692-695`): for any weight `W` (weak or strong degeneration) and any
`φ ∈ W²_a(Ω)`, `y ∈ W¹_a(Ω)`, the jump of the boundary flux product `a(x) φ'(x) y(x)` across the
interior degeneration point `x₀ = 1` vanishes identically: under weak degeneration (`(1.1.6a)`–
`(1.1.6b)`) both one-sided limits exist and agree, while under strong degeneration (`(1.1.7a)`–
`(1.1.7b)`) both one-sided limits vanish individually. -/
theorem tendsto_flux_mul_rep_jump_eq_zero {φ y : WeightedH1Jet D W}
    (hφ : φ ∈ w2aSubmodule D W) (hy : y ∈ w1aSubmodule D W) :
    let yW : W1a D W := ⟨y, hy⟩
    ∃ L : ℝ,
      Tendsto (fun x ↦ hφ.2.fluxCont x * leftRep D W yW x) (𝓝[<] 1) (𝓝 L) ∧
      Tendsto (fun x ↦ hφ.2.fluxCont x * rightRep D W yW x) (𝓝[>] 1) (𝓝 L) := by
  intro yW
  rcases W.isWeakDegeneration_or_isStrongDegeneration with hweak | hstrong
  · have hy_h1a : y ∈ h1aSubmodule D W := by rwa [h1aSubmodule_eq_w1aSubmodule hweak]
    obtain ⟨htL, htR⟩ := tendsto_rep_at_one_of_weak hweak hy_h1a
    have hcontL : Tendsto hφ.2.fluxCont (𝓝[<] 1) (𝓝 (hφ.2.fluxCont 1)) :=
      hφ.2.continuous_fluxCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcontR : Tendsto hφ.2.fluxCont (𝓝[>] 1) (𝓝 (hφ.2.fluxCont 1)) :=
      hφ.2.continuous_fluxCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨hφ.2.fluxCont 1 * weakGlobalRepL hweak yW ⟨1, D.one_mem_omegaClosure⟩,
      hcontL.mul htL, hcontR.mul htR⟩
  · let V := V1aSpace.ofW1a D W
    have hφV : φ ∈ v2aSubmodule V := ⟨hφ.1, hφ.2⟩
    obtain ⟨htL, htR⟩ := tendsto_flux_mul_rep_at_one_of_strong hstrong V hy hφV
    refine ⟨0, htL.congr' ?_, htR.congr' ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
      rw [hφ.2.a_mul_deriv_leftRep hφ.1 hx]
    · filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
      rw [hφ.2.a_mul_deriv_rightRep hφ.1 hx]

/-- Unified boundary integration-by-parts formula across `x₀ = 1` valid unconditionally for every
`DegenerateWeight` (both weak and strong interior degeneration): for all `φ ∈ W²_a(Ω)` and
`y ∈ W¹_a(Ω)`,
`∫_Ω (a φ_x)_x y dx + ∫_Ω a φ_x y_x dx = (a φ_x)(d) y(d) - (a φ_x)(c) y(c)`. -/
theorem integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary {φ y : WeightedH1Jet D W}
    (hφ : φ ∈ w2aSubmodule D W) (hy : y ∈ w1aSubmodule D W) :
    let yW : W1a D W := ⟨y, hy⟩
    (∫ x in D.omega, hφ.2.fluxDeriv x * y.value x) +
        (∫ x in D.omega, W.a x * (φ.deriv x * y.deriv x)) =
      hφ.2.fluxCont D.d * traceRightL D W yW - hφ.2.fluxCont D.c * traceLeftL D W yW := by
  intro yW
  obtain ⟨L, htL_lim, htR_lim⟩ := tendsto_flux_mul_rep_jump_eq_zero hφ hy
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - D.c) / ((n : ℝ) + 2)
  let a : ℕ → ℝ := fun n ↦ 1 + (D.d - 1) / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Ioo D.c 1 := fun n ↦ by
    have hpos : 0 < (1 - D.c) / ((n : ℝ) + 2) := div_pos (sub_pos.2 D.hc_lt_one) (by positivity)
    have hlt : (1 - D.c) / ((n : ℝ) + 2) < 1 - D.c :=
      div_lt_self (sub_pos.2 D.hc_lt_one) (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo 1 D.d := fun n ↦ by
    have hpos : 0 < (D.d - 1) / ((n : ℝ) + 2) := div_pos (sub_pos.2 D.one_lt_hd) (by positivity)
    have hlt : (D.d - 1) / ((n : ℝ) + 2) < D.d - 1 :=
      div_lt_self (sub_pos.2 D.one_lt_hd) (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb_tend : Tendsto b atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hb_mem n).2)
    have h0 : Tendsto (fun n : ℕ ↦ (1 - D.c) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have ha_tend : Tendsto a atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (ha_mem n).1)
    have h0 : Tendsto (fun n : ℕ ↦ (D.d - 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hint_prod1 : IntegrableOn (fun x ↦ hφ.2.fluxDeriv x * y.value x) D.omega :=
    (Lp.memLp hφ.2.fluxDeriv).integrable_mul (Lp.memLp y.value)
  have hint_prod2 : IntegrableOn (fun x ↦ W.a x * (φ.deriv x * y.deriv x)) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp φ.deriv).integrable_mul (Lp.memLp y.deriv)
  have hibpL : ∀ n : ℕ,
      (∫ s in Ioo D.c (b n), hφ.2.fluxDeriv s * y.value s) +
          (∫ s in Ioo D.c (b n), W.a s * (φ.deriv s * y.deriv s)) =
        hφ.2.fluxCont (b n) * leftRep D W yW (b n) - hφ.2.fluxCont D.c * traceLeftL D W yW := by
    intro n
    have hbn := hb_mem n
    have hac_f : AbsolutelyContinuousOnInterval hφ.2.fluxCont D.c (b n) :=
      hφ.2.absolutelyContinuousOnInterval_fluxCont.mono (by
        rw [uIcc_of_le hbn.1.le, uIcc_of_le D.c_le_d]
        exact Icc_subset_Icc_right (hbn.2.le.trans D.one_lt_hd.le))
    have hac_y := leftRep_absolutelyContinuousOnInterval D W le_rfl hbn.1.le hbn.2 yW
    have hae_f : ∀ᵐ s, s ∈ uIoc D.c (b n) → HasDerivAt hφ.2.fluxCont (hφ.2.fluxDeriv s) s := by
      filter_upwards [hφ.2.ae_hasDerivAt_fluxCont] with s hs hmem
      rw [uIoc_of_le hbn.1.le] at hmem
      exact hs (by
        rw [uIoc_of_le D.c_le_d]
        exact ⟨hmem.1, hmem.2.trans (hbn.2.le.trans D.one_lt_hd.le)⟩)
    have hae_y := ae_hasDerivAt_leftRep D W le_rfl hbn.1 hbn.2 yW
    have h := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hac_f hac_y hae_f hae_y
    rw [leftRep_c, intervalIntegral.integral_of_le hbn.1.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hbn.1.le, integral_Ioc_eq_integral_Ioo] at h
    have hsub_oo : Ioo D.c (b n) ⊆ D.omega :=
      Ioo_subset_Ioo_right (hbn.2.le.trans D.one_lt_hd.le)
    have hc1 : ∫ s in Ioo D.c (b n), hφ.2.fluxDeriv s * leftRep D W yW s =
        ∫ s in Ioo D.c (b n), hφ.2.fluxDeriv s * y.value s := by
      refine integral_congr_ae ?_
      filter_upwards [(leftRep_ae_eq_value D W yW).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hbn.2.le) le_rfl))] with s hs
      rw [hs]
    have hc2 : ∫ s in Ioo D.c (b n), hφ.2.fluxCont s * y.deriv s =
        ∫ s in Ioo D.c (b n), W.a s * (φ.deriv s * y.deriv s) := by
      refine integral_congr_ae ?_
      filter_upwards [hφ.2.fluxCont_ae_eq.filter_mono
        (ae_mono (Measure.restrict_mono hsub_oo le_rfl))] with s hs
      rw [hs, mul_assoc]
    rw [← hc1, ← hc2]
    linarith
  have hibpR : ∀ n : ℕ,
      (∫ s in Ioo (a n) D.d, hφ.2.fluxDeriv s * y.value s) +
          (∫ s in Ioo (a n) D.d, W.a s * (φ.deriv s * y.deriv s)) =
        hφ.2.fluxCont D.d * traceRightL D W yW - hφ.2.fluxCont (a n) * rightRep D W yW (a n) := by
    intro n
    have han := ha_mem n
    have hac_f : AbsolutelyContinuousOnInterval hφ.2.fluxCont (a n) D.d :=
      hφ.2.absolutelyContinuousOnInterval_fluxCont.mono (by
        rw [uIcc_of_le han.2.le, uIcc_of_le D.c_le_d]
        exact Icc_subset_Icc_left (D.hc_lt_one.le.trans han.1.le))
    have hac_y := rightRep_absolutelyContinuousOnInterval D W han.1 han.2.le le_rfl yW
    have hae_f : ∀ᵐ s, s ∈ uIoc (a n) D.d → HasDerivAt hφ.2.fluxCont (hφ.2.fluxDeriv s) s := by
      filter_upwards [hφ.2.ae_hasDerivAt_fluxCont] with s hs hmem
      rw [uIoc_of_le han.2.le] at hmem
      exact hs (by
        rw [uIoc_of_le D.c_le_d]
        exact ⟨(D.hc_lt_one.le.trans han.1.le).trans_lt hmem.1, hmem.2⟩)
    have hae_y := ae_hasDerivAt_rightRep D W han.1 han.2 le_rfl yW
    have h := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hac_f hac_y hae_f hae_y
    rw [rightRep_d, intervalIntegral.integral_of_le han.2.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le han.2.le, integral_Ioc_eq_integral_Ioo] at h
    have hsub_oo : Ioo (a n) D.d ⊆ D.omega :=
      Ioo_subset_Ioo_left (D.hc_lt_one.le.trans han.1.le)
    have hc1 : ∫ s in Ioo (a n) D.d, hφ.2.fluxDeriv s * rightRep D W yW s =
        ∫ s in Ioo (a n) D.d, hφ.2.fluxDeriv s * y.value s := by
      refine integral_congr_ae ?_
      filter_upwards [(rightRep_ae_eq_value D W yW).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left han.1.le) le_rfl))] with s hs
      rw [hs]
    have hc2 : ∫ s in Ioo (a n) D.d, hφ.2.fluxCont s * y.deriv s =
        ∫ s in Ioo (a n) D.d, W.a s * (φ.deriv s * y.deriv s) := by
      refine integral_congr_ae ?_
      filter_upwards [hφ.2.fluxCont_ae_eq.filter_mono
        (ae_mono (Measure.restrict_mono hsub_oo le_rfl))] with s hs
      rw [hs, mul_assoc]
    rw [← hc1, ← hc2]
    linarith
  have htLHS_L1 := (tendsto_setIntegral_Ioo_left D.hc_lt_one
    (hint_prod1.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le))).comp hb_tend
  have htLHS_L2 := (tendsto_setIntegral_Ioo_left D.hc_lt_one
    (hint_prod2.mono_set (Ioo_subset_Ioo_right D.one_lt_hd.le))).comp hb_tend
  have htLHS_R1 := (tendsto_setIntegral_Ioo_right D.one_lt_hd
    (hint_prod1.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le))).comp ha_tend
  have htLHS_R2 := (tendsto_setIntegral_Ioo_right D.one_lt_hd
    (hint_prod2.mono_set (Ioo_subset_Ioo_left D.hc_lt_one.le))).comp ha_tend
  have htLHS := (htLHS_L1.add htLHS_L2).add (htLHS_R1.add htLHS_R2)
  have htRHS : Tendsto (fun n ↦
      (hφ.2.fluxCont (b n) * leftRep D W yW (b n) - hφ.2.fluxCont D.c * traceLeftL D W yW) +
        (hφ.2.fluxCont D.d * traceRightL D W yW - hφ.2.fluxCont (a n) * rightRep D W yW (a n)))
      atTop (𝓝 ((L - hφ.2.fluxCont D.c * traceLeftL D W yW) +
        (hφ.2.fluxCont D.d * traceRightL D W yW - L))) :=
    ((htL_lim.comp hb_tend).sub tendsto_const_nhds).add
      (tendsto_const_nhds.sub (htR_lim.comp ha_tend))
  have heq_lim := tendsto_nhds_unique htLHS (htRHS.congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [hibpL n, hibpR n])
  rw [integral_omega_eq_add_halves hint_prod1, integral_omega_eq_add_halves hint_prod2]
  linarith

end UnifiedIntegrationByParts

end Papers.arxiv_2103_08260
