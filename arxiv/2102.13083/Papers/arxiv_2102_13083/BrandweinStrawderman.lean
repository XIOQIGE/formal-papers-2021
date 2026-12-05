module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Papers.arxiv_2102_13083.BrandweinStrawdermanHelpers
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
/-!
# Brandwein-Strawderman Sphere-Average Monotonicity Lemma and Dimension Sharpness

This module formalizes Lemma A.5 (``, originally due to Brandwein and
Strawderman 1978, pp. 394-395) from `manuscrit.tex`, together
with explicit dimension-sharpness counterexamples in dimensions `d = 1` and `d = 3`.

## Main declarations

- `Papers.arxiv_2102_13083.monotoneOn_sphereAverage_sq_mul_div_norm_sq`: for
  `4 ≤ Module.finrank ℝ E`, `θ : E`, and any nonnegative monotone function `β` on `[0, ∞)`, the
  sphere average `r ↦ ∫ u, r ^ 2 * (β (‖θ + r • u‖ ^ 2) / ‖θ + r • u‖ ^ 2)` is monotone
  nondecreasing on `Set.Ioi 0`.
- `Papers.arxiv_2102_13083.not_monotoneOn_sphereAverage_sq_mul_div_norm_sq_fin_one`: dimension-`1`
  counterexample with `β = 1` and `θ = EuclideanSpace.single 0 1` (`20 / 9` at `r = 2` vs.
  `45 / 32` at `r = 3`).
- `Papers.arxiv_2102_13083.not_monotoneOn_sphereAverage_sq_mul_div_norm_sq_fin_three`:
  dimension-`3`
  counterexample with `β = 1` and `θ = EuclideanSpace.single 0 1`, using Archimedes' theorem
  (`Real.log 3` at `r = 2` vs. `(3 / 2) * Real.log 2` at `r = 3`).

## Source correspondence

- `manuscrit.tex`, Appendix Lemma `` (used in
  lines 303-308 and 429-435):
  `Papers.arxiv_2102_13083.monotoneOn_sphereAverage_sq_mul_div_norm_sq`.

## Formalization notes

- Lemma `` in `manuscrit.tex` omits the standing
  dimension requirement `d ≥ 4` (which is present in Brandwein-Strawderman 1978 and in the
  surrounding theorems of the paper); `not_monotoneOn_sphereAverage_sq_mul_div_norm_sq_fin_one`
  and `not_monotoneOn_sphereAverage_sq_mul_div_norm_sq_fin_three` show the conclusion fails for
  `d = 1` and `d = 3`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace Interval ENNReal

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### 1. Layer-Cake Step Reduction -/

section LayerCake

/-- Layer-cake monotonicity for `J(α, r, β)` for every `α ∈ (0, 1]` and nonnegative bounded
monotone `β` on `[0, ∞)`. -/
private lemma monotoneOn_J {α : ℝ} (hα : α ∈ Ioc 0 1) {β : ℝ → ℝ}
    (hβ_nn : ∀ t ≥ 0, 0 ≤ β t) (hβ_mono : MonotoneOn β (Ici 0)) (hβ_bdd : BddAbove (β '' Ici 0)) :
    MonotoneOn
      (fun r : ℝ ↦ ∫ s in Ioo (-1 : ℝ) 1,
        √(1 - s ^ 2) * (r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s))))
      (Ioi 0) := by
  obtain ⟨M₀, hM₀⟩ := hβ_bdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hβ_le_M : ∀ w ≥ 0, β w ≤ M := fun w hw ↦
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  let βm : ℝ → ℝ := fun w ↦ if 0 ≤ w then β w else β 0
  have hβm_mono : Monotone βm := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := le_trans hx hxy
      simp only [βm, ite_eq_left hx, ite_eq_left hy]
      exact hβ_mono hx hy hxy
    · by_cases hy : 0 ≤ y
      · simp only [βm, ite_eq_right hx, ite_eq_left hy]
        exact hβ_mono (le_refl 0) hy hy
      · simp only [βm, ite_eq_right hx, ite_eq_right hy, le_refl]
  have hβm_meas : Measurable βm := hβm_mono.measurable
  have hJ_ofReal : ∀ r > 0,
      ENNReal.ofReal (∫ s in Ioo (-1 : ℝ) 1,
        √(1 - s ^ 2) * (r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s)))) =
      ∫⁻ c in Ioc (0 : ℝ) M, ENNReal.ofReal
        (∫ s in Ioo (-1 : ℝ) 1,
          (if c ≤ β (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) *
            (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)))) := by
    intro r hr
    let k : ℝ → ℝ := fun s ↦ √(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s))
    have hk_int : IntegrableOn k (Ioo (-1) 1) := integrableOn_sqrt_one_sub_sq_div_bsDenom hα hr
    have hfun_int : IntegrableOn
        (fun s ↦ k s * βm (1 + r ^ 2 + 2 * r * α * s)) (Ioo (-1) 1) := by
      refine (hk_int.const_mul M).mono' ?_ ?_
      · exact hk_int.1.mul (hβm_meas.comp (by fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hD := bsDenom_s_pos hα hr hs
        have hk_nn : 0 ≤ k s := mul_nonneg (sqrt_nonneg _) (div_nonneg (sq_nonneg _) hD.2.le)
        have hβ_w : βm (1 + r ^ 2 + 2 * r * α * s) = β (1 + r ^ 2 + 2 * r * α * s) := by
          simp [βm, hD.2.le]
        rw [hβ_w, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn,
          abs_of_nonneg (hβ_nn _ hD.2.le), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hβ_le_M _ hD.2.le) hk_nn
    have hcongr_lhs :
        (∫ s in Ioo (-1 : ℝ) 1,
          √(1 - s ^ 2) * (r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s)))) =
        ∫ s in Ioo (-1 : ℝ) 1, k s * βm (1 + r ^ 2 + 2 * r * α * s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hD := bsDenom_s_pos hα hr hs
      simp only [k, βm, ite_eq_left hD.2.le]
      ring
    have hnn_lhs : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun s ↦ k s * βm (1 + r ^ 2 + 2 * r * α * s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hD := bsDenom_s_pos hα hr hs
      exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (div_nonneg (sq_nonneg _) hD.2.le))
        (by simp [βm, hD.2.le, hβ_nn])
    rw [hcongr_lhs, ofReal_integral_eq_lintegral_ofReal hfun_int hnn_lhs]
    have hlayer_s : ∀ s ∈ Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (k s * βm (1 + r ^ 2 + 2 * r * α * s)) =
          ∫⁻ c in Ioc (0 : ℝ) M,
            ENNReal.ofReal (k s) *
              {p : ℝ × ℝ | p.2 ≤ βm (1 + r ^ 2 + 2 * r * α * p.1)}.indicator
                (fun _ ↦ (1 : ℝ≥0∞)) (s, c) := by
      intro s hs
      have hD := bsDenom_s_pos hα hr hs
      have hk_nn : 0 ≤ k s := mul_nonneg (sqrt_nonneg _) (div_nonneg (sq_nonneg _) hD.2.le)
      have hβ_w : βm (1 + r ^ 2 + 2 * r * α * s) = β (1 + r ^ 2 + 2 * r * α * s) := by
        simp [βm, hD.2.le]
      have hβ_le' : βm (1 + r ^ 2 + 2 * r * α * s) ≤ M := by
        rw [hβ_w]; exact hβ_le_M _ hD.2.le
      rw [ENNReal.ofReal_mul hk_nn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hinter : Iic (βm (1 + r ^ 2 + 2 * r * α * s)) ∩ Ioc (0 : ℝ) M =
          Ioc 0 (βm (1 + r ^ 2 + 2 * r * α * s)) := by
        ext c
        simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨hcle, hc0, _⟩ ↦ ⟨hc0, hcle⟩,
          fun ⟨hc0, hcle⟩ ↦ ⟨hcle, hc0, le_trans hcle hβ_le'⟩⟩
      have hrew : (fun c ↦ {p : ℝ × ℝ | p.2 ≤ βm (1 + r ^ 2 + 2 * r * α * p.1)}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (s, c)) =
          (Iic (βm (1 + r ^ 2 + 2 * r * α * s))).indicator (fun _ ↦ 1) := by
        ext c
        simp [indicator_apply]
      rw [hrew, setLIntegral_indicator measurableSet_Iic, hinter, setLIntegral_one,
        Real.volume_Ioc, sub_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hlayer_s]
    have hm_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ βm (1 + r ^ 2 + 2 * r * α * p.1)} :=
      measurableSet_le measurable_snd (hβm_meas.comp (by fun_prop))
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (k p.1) *
          {p : ℝ × ℝ | p.2 ≤ βm (1 + r ^ 2 + 2 * r * α * p.1)}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) p) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (measurable_const.indicator hm_set)
    rw [lintegral_lintegral_swap hm_prod.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun c hc ↦ ?_
    have hstep_int : IntegrableOn
        (fun s ↦ (if c ≤ βm (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) * k s)
        (Ioo (-1) 1) := by
      refine hk_int.mono' ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        have hms : MeasurableSet {s : ℝ | c ≤ βm (1 + r ^ 2 + 2 * r * α * s)} :=
          measurableSet_le measurable_const (hβm_meas.comp (by fun_prop))
        refine (Measurable.ite hms measurable_const measurable_const).mul (by fun_prop)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hD := bsDenom_s_pos hα hr hs
        have hk_nn : 0 ≤ k s := mul_nonneg (sqrt_nonneg _) (div_nonneg (sq_nonneg _) hD.2.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
        split_ifs <;> simp [hk_nn]
    have hstep_nn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun s ↦ (if c ≤ βm (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) * k s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hD := bsDenom_s_pos hα hr hs
      have hk_nn : 0 ≤ k s := mul_nonneg (sqrt_nonneg _) (div_nonneg (sq_nonneg _) hD.2.le)
      split_ifs <;> simp [hk_nn]
    have hcongr_c :
        (∫ s in Ioo (-1 : ℝ) 1,
          (if c ≤ β (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) *
            (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)))) =
        ∫ s in Ioo (-1 : ℝ) 1,
          (if c ≤ βm (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) * k s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hD := bsDenom_s_pos hα hr hs
      simp [k, βm, hD.2.le]
    rw [hcongr_c, ofReal_integral_eq_lintegral_ofReal hstep_int hstep_nn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    by_cases hcs : c ≤ βm (1 + r ^ 2 + 2 * r * α * s)
    · simp [hcs, mul_one]
    · simp [hcs]
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hstep_mono : ∀ c ∈ Ioc (0 : ℝ) M,
      (∫ s in Ioo (-1 : ℝ) 1,
        (if c ≤ β (1 + r₁ ^ 2 + 2 * r₁ * α * s) then (1 : ℝ) else 0) *
          (√(1 - s ^ 2) * (r₁ ^ 2 / (1 + r₁ ^ 2 + 2 * r₁ * α * s)))) ≤
      ∫ s in Ioo (-1 : ℝ) 1,
        (if c ≤ β (1 + r₂ ^ 2 + 2 * r₂ * α * s) then (1 : ℝ) else 0) *
          (√(1 - s ^ 2) * (r₂ ^ 2 / (1 + r₂ ^ 2 + 2 * r₂ * α * s))) := by
    intro c _
    let S_c : Set ℝ := {w : ℝ | 0 ≤ w ∧ c ≤ β w}
    by_cases hne : S_c.Nonempty
    · let w₀ : ℝ := sInf S_c
      have hcongr : ∀ r > 0,
          (∫ s in Ioo (-1 : ℝ) 1,
            (if c ≤ β (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) *
              (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)))) =
          ∫ s in Ioo (-1 : ℝ) 1,
            (if (w₀ - 1 - r ^ 2) / (2 * r * α) < s then (1 : ℝ) else 0) *
              (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s))) := by
        intro r hr
        let t₀ : ℝ := (w₀ - 1 - r ^ 2) / (2 * r * α)
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(volume.ae_ne t₀)] with s hne_t₀ hs
        have hD := bsDenom_s_pos hα hr hs
        have h2rα : 0 < 2 * r * α := mul_pos (mul_pos two_pos hr) hα.1
        have hlt_iff : w₀ < 1 + r ^ 2 + 2 * r * α * s ↔ t₀ < s := by
          dsimp [t₀]
          rw [div_lt_iff₀ h2rα]
          constructor <;> intro h <;> linarith
        have hne_w₀ : 1 + r ^ 2 + 2 * r * α * s ≠ w₀ := by
          intro heq
          apply hne_t₀
          dsimp [t₀]
          rw [eq_div_iff h2rα.ne']
          linarith
        rcases lt_or_gt_of_ne hne_w₀ with hw_lt | hw_gt
        · have hnot : ¬(c ≤ β (1 + r ^ 2 + 2 * r * α * s)) := by
            intro hmem
            have hle : w₀ ≤ 1 + r ^ 2 + 2 * r * α * s :=
              csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hD.2.le, hmem⟩
            linarith
          have hnt : ¬(t₀ < s) := mt hlt_iff.mpr hw_lt.not_gt
          dsimp only [t₀] at hnt
          simp [hnot, hnt]
        · obtain ⟨w', hw', hw'_lt⟩ := exists_lt_of_csInf_lt hne hw_gt
          have hmem : c ≤ β (1 + r ^ 2 + 2 * r * α * s) :=
            le_trans hw'.2 (hβ_mono hw'.1 hD.2.le hw'_lt.le)
          have ht : t₀ < s := hlt_iff.mp hw_gt
          dsimp only [t₀] at ht
          simp [hmem, ht]
      rw [hcongr r₁ hr₁, hcongr r₂ hr₂, integral_J_step_cos_subst α r₁ _,
        integral_J_step_cos_subst α r₂ _]
      rcases eq_or_lt_of_le hα.2 with rfl | hα1
      · simpa only [mul_one] using monotoneOn_J_step_one w₀ hr₁ hr₂ hr₁₂
      · exact monotoneOn_J_step_of_lt_one ⟨hα.1, hα1⟩ w₀ hr₁ hr₂ hr₁₂
    · have hzero : ∀ r > 0,
          (∫ s in Ioo (-1 : ℝ) 1,
            (if c ≤ β (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) *
              (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)))) = 0 := by
        intro r hr
        have heq0 : EqOn
            (fun s ↦ (if c ≤ β (1 + r ^ 2 + 2 * r * α * s) then (1 : ℝ) else 0) *
              (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s))))
            0 (Ioo (-1) 1) := by
          intro s hs
          have hD := bsDenom_s_pos hα hr hs
          have hnot : ¬(c ≤ β (1 + r ^ 2 + 2 * r * α * s)) := fun hc ↦
            hne ⟨1 + r ^ 2 + 2 * r * α * s, hD.2.le, hc⟩
          simp [hnot]
        rw [setIntegral_congr_fun measurableSet_Ioo heq0]
        simp
      rw [hzero r₁ hr₁, hzero r₂ hr₂]
  have hle_ofReal :
      ENNReal.ofReal (∫ s in Ioo (-1 : ℝ) 1,
        √(1 - s ^ 2) *
          (r₁ ^ 2 * (β (1 + r₁ ^ 2 + 2 * r₁ * α * s) / (1 + r₁ ^ 2 + 2 * r₁ * α * s)))) ≤
      ENNReal.ofReal (∫ s in Ioo (-1 : ℝ) 1,
        √(1 - s ^ 2) *
          (r₂ ^ 2 * (β (1 + r₂ ^ 2 + 2 * r₂ * α * s) / (1 + r₂ ^ 2 + 2 * r₂ * α * s)))) := by
    rw [hJ_ofReal r₁ hr₁, hJ_ofReal r₂ hr₂]
    exact setLIntegral_mono' measurableSet_Ioc fun c hc ↦
      ENNReal.ofReal_le_ofReal (hstep_mono c hc)
  have hr₂_nn : 0 ≤ ∫ s in Ioo (-1 : ℝ) 1,
      √(1 - s ^ 2) *
        (r₂ ^ 2 * (β (1 + r₂ ^ 2 + 2 * r₂ * α * s) / (1 + r₂ ^ 2 + 2 * r₂ * α * s))) := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hD := bsDenom_s_pos hα hr₂ hs
    exact mul_nonneg (sqrt_nonneg _)
      (mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le))
  exact (ENNReal.ofReal_le_ofReal_iff hr₂_nn).mp hle_ofReal

end LayerCake

/-! ### 2. Beta Mixture, Dimensional Reduction, and Lemma A.5 (`d ≥ 4`) -/

section BetaReduction

private lemma bsDenom_one_pos {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (-1) 1) :
    2 * r * (1 + s) ≤ 1 + r ^ 2 + 2 * r * s ∧ 0 < 1 + r ^ 2 + 2 * r * s := by
  simpa only [mul_one] using bsDenom_s_pos (α := 1) ⟨zero_lt_one, le_rfl⟩ hr hs

/-- Beta mixture identity: for `-1 < p` and `t ∈ (-1, 1)`,
`∫ α in Ioo |t| 1, √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α) =
  (1 - t ^ 2) ^ (3 / 2 + p) * Β(3 / 2, p + 1)`. -/
private lemma integral_mixture_beta {p t : ℝ} (hp : -1 < p) (ht : t ∈ Ioo (-1) 1) :
    IntegrableOn (fun α : ℝ ↦ √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α)) (Ioo |t| 1) ∧
      ∫ α in Ioo |t| 1, √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α) =
        (1 - t ^ 2) ^ (3 / 2 + p) * ProbabilityTheory.beta (3 / 2) (p + 1) := by
  let L : ℝ := 1 - t ^ 2
  have hL : 0 < L := by dsimp [L]; nlinarith [ht.1, ht.2]
  have hL' : 1 - t ^ 2 ≠ 0 := hL.ne'
  let f : ℝ → ℝ := fun α ↦ (α ^ 2 - t ^ 2) / L
  let f' : ℝ → ℝ := fun α ↦ (2 * α) / L
  let g : ℝ → ℝ := fun u ↦ u ^ ((3 / 2 : ℝ) - 1) * (1 - u) ^ ((p + 1) - 1)
  have ht1 : |t| ≤ 1 := (abs_lt.mpr ht).le
  have hf_cont : ContinuousOn f [[|t|, 1]] := by fun_prop
  have hff' : ∀ α ∈ Ioo (min |t| 1) (max |t| 1), HasDerivAt f (f' α) α := fun α _ ↦ by
    simpa [f, f'] using (((hasDerivAt_pow 2 α).sub_const (t ^ 2)).div_const L)
  have hf'_nn : ∀ α ∈ Ioo (min |t| 1) (max |t| 1), 0 ≤ f' α := fun α hα ↦ by
    rw [min_eq_left ht1] at hα
    exact div_nonneg (mul_nonneg zero_le_two (le_trans (abs_nonneg t) hα.1.le)) hL.le
  have hfg_eq : EqOn
      (fun α ↦ (g ∘ f) α * f' α)
      (fun α ↦ L ^ (-(3 / 2 + p)) * (√(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α)))
      (Ioo |t| 1) := by
    intro α hα
    have hα_pos : 0 < α := lt_of_le_of_lt (abs_nonneg t) hα.1
    have hα2_gt : t ^ 2 < α ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t, hα.1]
    have hα2_lt : α ^ 2 < 1 := by nlinarith [hα.1, hα.2, abs_nonneg t]
    have ha_pos : 0 < α ^ 2 - t ^ 2 := sub_pos.mpr hα2_gt
    have hb_pos : 0 < 1 - α ^ 2 := sub_pos.mpr hα2_lt
    have h1mf : 1 - f α = (1 - α ^ 2) / L := by dsimp [f, L]; field_simp [hL']; ring
    have hexp1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    have hexp2 : (p + 1) - 1 = p := by ring
    dsimp [Function.comp_def, g, f']
    rw [hexp1, hexp2, h1mf, div_rpow ha_pos.le hL.le, div_rpow hb_pos.le hL.le,
      ← sqrt_eq_rpow]
    have hpowL : L ^ (1 / 2 : ℝ) * L ^ p * L = L ^ (3 / 2 + p) := by
      nth_rw 3 [← rpow_one L]
      rw [← rpow_add hL, ← rpow_add hL]
      congr 1; ring
    rw [rpow_neg hL.le, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      √(α ^ 2 - t ^ 2) * (L ^ (1 / 2 : ℝ))⁻¹ * ((1 - α ^ 2) ^ p * (L ^ p)⁻¹) * (2 * α * L⁻¹)
          = (L ^ (1 / 2 : ℝ) * L ^ p * L)⁻¹ * (√(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α)) := by
        rw [mul_inv, mul_inv]; ring
      _ = (L ^ (3 / 2 + p))⁻¹ * (√(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α)) := by rw [hpowL]
  have hf_t : f |t| = 0 := by simp [f]
  have hf_1 : f 1 = 1 := by dsimp [f, L]; rw [one_pow]; exact div_self hL'
  have hg_int : IntervalIntegrable g volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num) (by linarith)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcomp_int : IntervalIntegrable (fun α ↦ (g ∘ f) α * f' α) volume |t| 1 :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hf_cont hff' hf'_nn).mpr (by simpa [hf_t, hf_1] using hg_int)
  have hk_int : IntegrableOn
      (fun α ↦ √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α)) (Ioo |t| 1) := by
    have h1 : IntegrableOn (fun α ↦ L ^ (3 / 2 + p) * ((g ∘ f) α * f' α)) (Ioo |t| 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht1).mp hcomp_int).const_mul
        (L ^ (3 / 2 + p))
    refine h1.congr_fun (fun α hα ↦ ?_) measurableSet_Ioo
    have heq : (g ∘ f) α * f' α =
        L ^ (-(3 / 2 + p)) * (√(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α)) := hfg_eq hα
    dsimp only
    rw [heq, ← mul_assoc, rpow_neg hL.le, mul_inv_cancel₀ (rpow_pos_of_pos hL _).ne',
      one_mul]
  refine ⟨hk_int, ?_⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    hf_cont hff' hf'_nn
  rw [hf_t, hf_1, TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by linarith),
    intervalIntegral.integral_of_le ht1, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hfg_eq, integral_const_mul] at hsub
  have hval := congrArg (fun x ↦ L ^ (3 / 2 + p) * x) hsub
  rw [← mul_assoc, rpow_neg hL.le, mul_inv_cancel₀ (rpow_pos_of_pos hL _).ne', one_mul] at hval
  exact hval

/-- Integrability of `(1 + r ^ 2 + 2 * r * t)⁻¹` under the centered Beta law of order
`(d - 1) / 2` for `d ≥ 4` and `r > 0`. -/
private lemma integrable_inv_centered_beta {d : ℕ} (hd : 4 ≤ d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ ↦ (1 + r ^ 2 + 2 * r * t)⁻¹)
      ((ProbabilityTheory.betaMeasure (((d : ℝ) - 1) / 2)
        (((d : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha : 3 / 2 ≤ a := by
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hbase : Integrable (fun x : ℝ ↦ x ^ (-1 : ℝ) * (1 - x) ^ (0 : ℝ))
      (ProbabilityTheory.betaMeasure a a) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha_pos ha_pos).mpr
      ⟨by linarith, by linarith⟩
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (hbase.const_mul (4 * r)⁻¹).mono' (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a a] with x hx
  have hden : 4 * r * x ≤ 1 + r ^ 2 + 2 * r * (-1 + 2 * x) := by
    have h0 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
    linarith
  have hpos : 0 < 4 * r * x := mul_pos (mul_pos (by norm_num) hr) hx.1
  have hinv_le : (1 + r ^ 2 + 2 * r * (-1 + 2 * x))⁻¹ ≤ (4 * r * x)⁻¹ :=
    (inv_le_inv₀ (lt_of_lt_of_le hpos hden) hpos).mpr hden
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith)),
    rpow_neg_one, rpow_zero, mul_one]
  simpa only [mul_inv] using hinv_le

/-- Monotonicity of the centered-Beta integral in `r > 0` for `d ≥ 4`. -/
private lemma monotoneOn_centeredBeta_sq_mul_div {d : ℕ} (hd : 4 ≤ d) {β : ℝ → ℝ}
    (hβ_nn : ∀ t ≥ 0, 0 ≤ β t) (hβ_mono : MonotoneOn β (Ici 0)) (hβ_bdd : BddAbove (β '' Ici 0)) :
    MonotoneOn
      (fun r : ℝ ↦ ∫ t : ℝ, r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
        ∂((ProbabilityTheory.betaMeasure (((d : ℝ) - 1) / 2)
          (((d : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)))
      (Ioi 0) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  let μd := (ProbabilityTheory.betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x)
  have ha_ge : 3 / 2 ≤ a := by
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hbeta_pos : 0 < ProbabilityTheory.beta (1 / 2) a :=
    ProbabilityTheory.beta_pos (by norm_num) ha_pos
  have ⟨M₀, hM₀⟩ := hβ_bdd
  let M : ℝ := max M₀ 1
  have hβ_le_M : ∀ w ≥ 0, β w ≤ M := fun w hw ↦ le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  let βm : ℝ → ℝ := fun w ↦ if 0 ≤ w then β w else β 0
  have hβm_mono : Monotone βm := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := le_trans hx hxy
      simp only [βm, ite_eq_left hx, ite_eq_left hy]
      exact hβ_mono hx hy hxy
    · by_cases hy : 0 ≤ y
      · simp only [βm, ite_eq_right hx, ite_eq_left hy]
        exact hβ_mono (le_refl 0) hy hy
      · simp only [βm, ite_eq_right hx, ite_eq_right hy, le_refl]
  have hβm_meas : Measurable βm := hβm_mono.measurable
  have hμ_Ioo : ∀ᵐ t ∂μd, t ∈ Ioo (-1 : ℝ) 1 := by
    refine (ae_map_iff (by fun_prop : Measurable fun x : ℝ ↦ -1 + 2 * x).aemeasurable
      measurableSet_Ioo).mpr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a a] with x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hto_lint : ∀ r > 0,
      ENNReal.ofReal (∫ t : ℝ, r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
        ∂μd) =
      ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) a)⁻¹ *
        ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) *
          (r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t)))) := by
    intro r hr
    let h : ℝ → ℝ := fun t ↦ r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
    let hm : ℝ → ℝ := fun t ↦ r ^ 2 * (βm (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
    have h_ae : h =ᵐ[μd] hm := by
      filter_upwards [hμ_Ioo] with t ht
      have hD := bsDenom_one_pos hr ht
      simp [h, hm, βm, hD.2.le]
    have h_int : Integrable hm μd := by
      refine ((integrable_inv_centered_beta hd hr).const_mul (r ^ 2 * M)).mono' ?_ ?_
      · exact (by fun_prop : Measurable (fun _ ↦ r ^ 2 : ℝ → ℝ)).aestronglyMeasurable.mul
          ((hβm_meas.comp (by fun_prop)).div (by fun_prop)).aestronglyMeasurable
      · filter_upwards [hμ_Ioo] with t ht
        have hD := bsDenom_one_pos hr ht
        have hβ_w : βm (1 + r ^ 2 + 2 * r * t) = β (1 + r ^ 2 + 2 * r * t) := by
          simp [βm, hD.2.le]
        have hnn : 0 ≤ hm t := by
          dsimp [hm]; rw [hβ_w]
          exact mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        dsimp [hm]; rw [hβ_w]
        calc
          r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
              ≤ r ^ 2 * (M / (1 + r ^ 2 + 2 * r * t)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hβ_le_M _ hD.2.le) hD.2.le) (sq_nonneg _)
          _ = r ^ 2 * M * (1 + r ^ 2 + 2 * r * t)⁻¹ := by rw [div_eq_mul_inv]; ring
    have hnn_hm : 0 ≤ᵐ[μd] hm := by
      filter_upwards [hμ_Ioo] with t ht
      have hD := bsDenom_one_pos hr ht
      dsimp [hm]; simp only [βm, ite_eq_left hD.2.le]
      exact mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)
    rw [integral_congr_ae h_ae, ofReal_integral_eq_lintegral_ofReal h_int hnn_hm]
    have hcongr_l : ∫⁻ t, ENNReal.ofReal (hm t) ∂μd = ∫⁻ t, ENNReal.ofReal (h t) ∂μd :=
      lintegral_congr_ae (h_ae.mono fun t ht ↦ by dsimp only; rw [ht])
    rw [hcongr_l]
    have hdens := TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a
    have hμd_eq : μd = volume.withDensity ((Ioo (-1 : ℝ) 1).indicator fun t ↦
        ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a)) := hdens
    rw [hμd_eq, lintegral_withDensity_eq_lintegral_mul₀'
        ((Measurable.indicator (by fun_prop) measurableSet_Ioo).aemeasurable)]
    swap
    · have hmeas_h : Measurable hm := (by fun_prop : Measurable (fun _ ↦ r ^ 2)).mul
        ((hβm_meas.comp (by fun_prop)).div (by fun_prop))
      refine (ENNReal.measurable_ofReal.comp hmeas_h).aemeasurable.congr ?_
      have h_ae_with : h =ᵐ[volume.withDensity ((Ioo (-1 : ℝ) 1).indicator fun t ↦
          ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a))] hm := by
        rw [← hμd_eq]; exact h_ae
      exact h_ae_with.symm.mono fun t ht ↦ by dsimp only [Function.comp_def]; rw [ht]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have hD := bsDenom_one_pos hr ht
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hnn_h : 0 ≤ h t :=
        mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)
      rw [Pi.mul_apply, indicator_of_mem ht, indicator_of_mem ht, div_eq_mul_inv,
        ENNReal.ofReal_mul (rpow_nonneg h1t _),
        mul_comm (ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1))), mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (rpow_nonneg h1t _)]
    · simp [ht]
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rcases eq_or_lt_of_le hd with rfl | hd5
  · -- Dimension `d = 4`: directly `J(1, r, β)`
    have ha1 : a - 1 = 1 / 2 := by dsimp [a]; norm_num
    have h4 : ∀ r > 0,
        ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) *
          (r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t)))) =
        ENNReal.ofReal (∫ s in Ioo (-1 : ℝ) 1, √(1 - s ^ 2) *
          (r ^ 2 * (β (1 + r ^ 2 + 2 * r * 1 * s) / (1 + r ^ 2 + 2 * r * 1 * s)))) := by
      intro r hr
      have hint_s : IntegrableOn
          (fun s ↦ √(1 - s ^ 2) * (r ^ 2 * (βm (1 + r ^ 2 + 2 * r * s) / (1 + r ^ 2 + 2 * r * s))))
          (Ioo (-1) 1) := by
        have hk :=
          (integrableOn_sqrt_one_sub_sq_div_bsDenom (r := r) ⟨zero_lt_one, le_rfl⟩ hr).const_mul M
        refine hk.mono' ?_ ?_
        · have hm1 : Measurable (fun s : ℝ ↦ √(1 - s ^ 2) * r ^ 2) :=
            ((continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
              continuous_const).measurable
          have hm2 :
              Measurable (fun s : ℝ ↦ βm (1 + r ^ 2 + 2 * r * s) / (1 + r ^ 2 + 2 * r * s)) :=
            (hβm_meas.comp (by fun_prop)).div (by fun_prop)
          exact (hm1.mul hm2).aestronglyMeasurable.congr
            (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; ring)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hD := bsDenom_one_pos hr hs
          have hβ_w : βm (1 + r ^ 2 + 2 * r * s) = β (1 + r ^ 2 + 2 * r * s) := by
            simp [βm, hD.2.le]
          rw [hβ_w, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrt_nonneg _)
            (mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)))]
          calc
            √(1 - s ^ 2) * (r ^ 2 * (β (1 + r ^ 2 + 2 * r * s) / (1 + r ^ 2 + 2 * r * s)))
                ≤ √(1 - s ^ 2) * (r ^ 2 * (M / (1 + r ^ 2 + 2 * r * s))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (hβ_le_M _ hD.2.le) hD.2.le) (sq_nonneg _))
                (sqrt_nonneg _)
            _ = M * (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * 1 * s))) := by ring
      have hnn_s : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun s ↦ √(1 - s ^ 2) *
            (r ^ 2 * (βm (1 + r ^ 2 + 2 * r * s) / (1 + r ^ 2 + 2 * r * s))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hD := bsDenom_one_pos hr hs
        exact mul_nonneg (sqrt_nonneg _) (mul_nonneg (sq_nonneg _)
          (div_nonneg (by simp [βm, hD.2.le, hβ_nn]) hD.2.le))
      have hceq :
          (∫ s in Ioo (-1 : ℝ) 1, √(1 - s ^ 2) *
            (r ^ 2 * (β (1 + r ^ 2 + 2 * r * 1 * s) / (1 + r ^ 2 + 2 * r * 1 * s)))) =
          ∫ s in Ioo (-1 : ℝ) 1, √(1 - s ^ 2) *
            (r ^ 2 * (βm (1 + r ^ 2 + 2 * r * s) / (1 + r ^ 2 + 2 * r * s))) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hD := bsDenom_one_pos hr hs
        simp [βm, hD.2.le]
      rw [hceq, ofReal_integral_eq_lintegral_ofReal hint_s hnn_s]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hD := bsDenom_one_pos hr hs
      rw [ha1, ← Real.sqrt_eq_rpow]
      simp [βm, hD.2.le]
    have hmono := monotoneOn_J (α := 1) ⟨zero_lt_one, le_rfl⟩ hβ_nn hβ_mono hβ_bdd hr₁ hr₂ hr₁₂
    have hofReal_le : ENNReal.ofReal (∫ t : ℝ, r₁ ^ 2 *
        (β (1 + r₁ ^ 2 + 2 * r₁ * t) / (1 + r₁ ^ 2 + 2 * r₁ * t)) ∂μd) ≤
        ENNReal.ofReal (∫ t : ℝ, r₂ ^ 2 *
          (β (1 + r₂ ^ 2 + 2 * r₂ * t) / (1 + r₂ ^ 2 + 2 * r₂ * t)) ∂μd) := by
      rw [hto_lint r₁ hr₁, hto_lint r₂ hr₂, h4 r₁ hr₁, h4 r₂ hr₂]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmono) (by positivity)
    have hr₂_nn : 0 ≤ ∫ t : ℝ, r₂ ^ 2 *
        (β (1 + r₂ ^ 2 + 2 * r₂ * t) / (1 + r₂ ^ 2 + 2 * r₂ * t)) ∂μd := by
      refine integral_nonneg_of_ae (hμ_Ioo.mono fun t ht ↦ ?_)
      have hD := bsDenom_one_pos hr₂ ht
      exact mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)
    exact (ENNReal.ofReal_le_ofReal_iff hr₂_nn).mp hofReal_le
  · -- Dimension `d ≥ 5`: Beta mixture representation over `α ∈ (0, 1)`
    let p : ℝ := ((d : ℝ) - 6) / 2
    have hp : -1 < p := by
      have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd5
      dsimp [p]; linarith
    have hexp : 3 / 2 + p = a - 1 := by dsimp [p, a]; ring
    have hbp_pos : 0 < ProbabilityTheory.beta (3 / 2) (p + 1) :=
      ProbabilityTheory.beta_pos (by norm_num) (by linarith)
    have h5 : ∀ r > 0,
        ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) *
          (r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t)))) =
        ENNReal.ofReal (ProbabilityTheory.beta (3 / 2) (p + 1))⁻¹ *
          ∫⁻ α in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - α ^ 2) ^ p * (2 * α) * α ^ 2) *
              ENNReal.ofReal (∫ s in Ioo (-1 : ℝ) 1, √(1 - s ^ 2) *
                (r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s)))) := by
      intro r hr
      let h : ℝ → ℝ := fun t ↦ r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
      let hm : ℝ → ℝ := fun t ↦ r ^ 2 * (βm (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
      have hmix : ∀ t ∈ Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) * h t) =
            ENNReal.ofReal (ProbabilityTheory.beta (3 / 2) (p + 1))⁻¹ *
              ∫⁻ α in Ioo (0 : ℝ) 1,
                {u : ℝ × ℝ | |u.1| < u.2}.indicator
                  (fun u ↦ ENNReal.ofReal (√(u.2 ^ 2 - u.1 ^ 2) * (1 - u.2 ^ 2) ^ p *
                    (2 * u.2) * hm u.1))
                  (t, α) := by
        intro t ht
        have hD := bsDenom_one_pos hr ht
        have hht_nn : 0 ≤ h t := mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)
        have hht_eq : h t = hm t := by simp [h, hm, βm, hD.2.le]
        obtain ⟨hmix_int, hmix_eq⟩ := integral_mixture_beta hp ht
        rw [hexp] at hmix_eq
        have h1t_eq : (1 - t ^ 2) ^ (a - 1) = (ProbabilityTheory.beta (3 / 2) (p + 1))⁻¹ *
            ∫ α in Ioo |t| 1, √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α) := by
          rw [hmix_eq, mul_comm _ (ProbabilityTheory.beta _ _), ← mul_assoc,
            inv_mul_cancel₀ hbp_pos.ne', one_mul]
        have hmix_nn : 0 ≤ᵐ[volume.restrict (Ioo |t| 1)]
            fun α ↦ √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
          have hα0 : 0 ≤ α := le_trans (abs_nonneg t) hα.1.le
          have hα1 : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2, abs_nonneg t]
          exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg hα1 _)) (by linarith)
        rw [h1t_eq, mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hbp_pos.le),
          mul_comm (∫ α in Ioo |t| 1, _), ENNReal.ofReal_mul hht_nn,
          ofReal_integral_eq_lintegral_ofReal hmix_int hmix_nn,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hinter : Ioi |t| ∩ Ioo (0 : ℝ) 1 = Ioo |t| 1 := by
          ext α; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
          exact ⟨fun ⟨h2, h1⟩ ↦ ⟨h2, h1.2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨lt_of_le_of_lt (abs_nonneg t) h1, h2⟩⟩⟩
        rw [← hinter, ← setLIntegral_indicator measurableSet_Ioi]
        refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
        by_cases hlt : |t| < α
        · have hα_pos : 0 ≤ α := hα.1.le
          have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
          have hnn_k : 0 ≤ √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α) :=
            mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg h1α _)) (by linarith)
          rw [indicator_of_mem (s := Ioi |t|) hlt,
            indicator_of_mem (s := {u : ℝ × ℝ | |u.1| < u.2}) hlt,
            ← hht_eq, ENNReal.ofReal_mul hnn_k, mul_comm]
        · have hmem' : α ∉ Ioi |t| := hlt
          have hmem'' : (t, α) ∉ {u : ℝ × ℝ | |u.1| < u.2} := hlt
          simp [hmem', hmem'']
      rw [setLIntegral_congr_fun measurableSet_Ioo hmix,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hm_set : MeasurableSet {u : ℝ × ℝ | |u.1| < u.2} :=
        measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd
      have hm_hm : Measurable hm := (by fun_prop : Measurable (fun _ ↦ r ^ 2)).mul
        ((hβm_meas.comp (by fun_prop)).div (by fun_prop))
      have hm_prod : Measurable (fun u : ℝ × ℝ ↦ {v : ℝ × ℝ | |v.1| < v.2}.indicator
          (fun v ↦ ENNReal.ofReal (√(v.2 ^ 2 - v.1 ^ 2) * (1 - v.2 ^ 2) ^ p *
            (2 * v.2) * hm v.1)) u) :=
        Measurable.indicator (ENNReal.measurable_ofReal.comp
          ((by fun_prop : Measurable (fun v : ℝ × ℝ ↦ √(v.2 ^ 2 - v.1 ^ 2) *
            (1 - v.2 ^ 2) ^ p * (2 * v.2))).mul (hm_hm.comp measurable_fst))) hm_set
      rw [lintegral_lintegral_swap hm_prod.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
      have hα_pos : 0 < α := hα.1
      have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
      have hw_nn : 0 ≤ (1 - α ^ 2) ^ p * (2 * α) :=
        mul_nonneg (rpow_nonneg h1α _) (by linarith)
      have hrew_t :
          (∫⁻ t in Ioo (-1 : ℝ) 1, {u : ℝ × ℝ | |u.1| < u.2}.indicator
            (fun u ↦ ENNReal.ofReal (√(u.2 ^ 2 - u.1 ^ 2) * (1 - u.2 ^ 2) ^ p *
              (2 * u.2) * hm u.1)) (t, α)) =
          ENNReal.ofReal ((1 - α ^ 2) ^ p * (2 * α)) *
            ∫⁻ t in Ioo (-α) α, ENNReal.ofReal (√(α ^ 2 - t ^ 2) * hm t) := by
        rw [← lintegral_indicator measurableSet_Ioo]
        have heq_f :
            (fun t ↦ (Ioo (-1 : ℝ) 1).indicator (fun t ↦ {u : ℝ × ℝ | |u.1| < u.2}.indicator
              (fun u ↦ ENNReal.ofReal (√(u.2 ^ 2 - u.1 ^ 2) * (1 - u.2 ^ 2) ^ p *
                (2 * u.2) * hm u.1)) (t, α)) t) =
            (Ioo (-α) α).indicator (fun t ↦ ENNReal.ofReal ((1 - α ^ 2) ^ p * (2 * α)) *
              ENNReal.ofReal (√(α ^ 2 - t ^ 2) * hm t)) := by
          ext t
          by_cases ht_Ioo : t ∈ Ioo (-α) α
          · have ht1 : t ∈ Ioo (-1 : ℝ) 1 :=
              ⟨by linarith [ht_Ioo.1, hα.2], by linarith [ht_Ioo.2, hα.2]⟩
            have hlt : |t| < α := abs_lt.mpr ht_Ioo
            rw [indicator_of_mem ht1, indicator_of_mem hlt, indicator_of_mem ht_Ioo]
            have hid : √(α ^ 2 - t ^ 2) * (1 - α ^ 2) ^ p * (2 * α) * hm t =
                ((1 - α ^ 2) ^ p * (2 * α)) * (√(α ^ 2 - t ^ 2) * hm t) := by ring
            rw [hid, ENNReal.ofReal_mul hw_nn]
          · rw [indicator_of_notMem ht_Ioo]
            by_cases ht1 : t ∈ Ioo (-1 : ℝ) 1
            · have hnot : ¬(|t| < α) := fun h ↦ ht_Ioo (abs_lt.mp h)
              simp [ht1, hnot]
            · simp [ht1]
        rw [heq_f, lintegral_indicator measurableSet_Ioo,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hrew_t]
      have hinner_int : IntegrableOn (fun t ↦ √(α ^ 2 - t ^ 2) * hm t) (Ioo (-α) α) := by
        have hdom : IntegrableOn (fun _ : ℝ ↦ α * (r ^ 2 * M / ((1 - α) * (1 + r ^ 2))))
            (Ioo (-α) α) := integrableOn_const (hs := measure_Ioo_lt_top.ne)
        refine hdom.mono'
          ((by fun_prop : Measurable (fun t ↦ √(α ^ 2 - t ^ 2))).mul hm_hm).aestronglyMeasurable
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hα.2], by linarith [ht.2, hα.2]⟩
        have hD := bsDenom_one_pos hr ht1
        have hD_lb : (1 - α) * (1 + r ^ 2) ≤ 1 + r ^ 2 + 2 * r * t := by
          have hid : 1 + r ^ 2 + 2 * r * t =
              (1 - α) * (1 + r ^ 2) + α * (1 - r) ^ 2 + 2 * r * (α + t) := by ring
          have h2 : 0 ≤ α * (1 - r) ^ 2 := mul_nonneg hα_pos.le (sq_nonneg _)
          have h3 : 0 ≤ 2 * r * (α + t) := mul_nonneg (by positivity) (by linarith [ht.1])
          linarith
        have hD_lb_pos : 0 < (1 - α) * (1 + r ^ 2) :=
          mul_pos (sub_pos.mpr hα.2) (by positivity)
        have hβ_w : βm (1 + r ^ 2 + 2 * r * t) = β (1 + r ^ 2 + 2 * r * t) := by
          simp [βm, hD.2.le]
        have hnn : 0 ≤ √(α ^ 2 - t ^ 2) * hm t := by
          dsimp [hm]; rw [hβ_w]
          exact mul_nonneg (sqrt_nonneg _)
            (mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hsqrt_le : √(α ^ 2 - t ^ 2) ≤ α := by
          calc √(α ^ 2 - t ^ 2) ≤ √(α ^ 2) := sqrt_le_sqrt (by nlinarith [sq_nonneg t])
            _ = α := sqrt_sq hα_pos.le
        have hhm_le : hm t ≤ r ^ 2 * M / ((1 - α) * (1 + r ^ 2)) := by
          dsimp [hm]; rw [hβ_w]
          calc
            r ^ 2 * (β (1 + r ^ 2 + 2 * r * t) / (1 + r ^ 2 + 2 * r * t))
                ≤ r ^ 2 * (M / (1 + r ^ 2 + 2 * r * t)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (hβ_le_M _ hD.2.le) hD.2.le) (sq_nonneg _)
            _ = r ^ 2 * M / (1 + r ^ 2 + 2 * r * t) := by ring
            _ ≤ r ^ 2 * M / ((1 - α) * (1 + r ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) hD_lb_pos hD_lb
        have hhm_nn : 0 ≤ hm t := by
          dsimp [hm]; rw [hβ_w]
          exact mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)
        exact mul_le_mul hsqrt_le hhm_le hhm_nn hα_pos.le
      have hinner_nn : 0 ≤ᵐ[volume.restrict (Ioo (-α) α)]
          fun t ↦ √(α ^ 2 - t ^ 2) * hm t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hα.2], by linarith [ht.2, hα.2]⟩
        have hD := bsDenom_one_pos hr ht1
        dsimp [hm]; simp only [βm, ite_eq_left hD.2.le]
        exact mul_nonneg (sqrt_nonneg _) (mul_nonneg (sq_nonneg _)
          (div_nonneg (hβ_nn _ hD.2.le) hD.2.le))
      have hsubst :
          (∫ t in Ioo (-α) α, √(α ^ 2 - t ^ 2) * hm t) =
          α ^ 2 * ∫ s in Ioo (-1 : ℝ) 1, √(1 - s ^ 2) *
            (r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s))) := by
        have hc := intervalIntegral.integral_comp_mul_left
          (fun t ↦ √(α ^ 2 - t ^ 2) * hm t) (a := -1) (b := 1) hα_pos.ne'
        simp only [mul_neg_one, mul_one, smul_eq_mul] at hc
        rw [intervalIntegral.integral_of_le (by linarith : -α ≤ α),
          integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo] at hc
        have hmul := congrArg (fun x ↦ α * x) hc
        rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at hmul
        rw [← hmul]
        calc
          α * ∫ s in Ioo (-1 : ℝ) 1, √(α ^ 2 - (α * s) ^ 2) * hm (α * s)
              = ∫ s in Ioo (-1 : ℝ) 1, α * (√(α ^ 2 - (α * s) ^ 2) * hm (α * s)) :=
            (integral_const_mul α _).symm
          _ = ∫ s in Ioo (-1 : ℝ) 1, α ^ 2 * (√(1 - s ^ 2) *
                (r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s)))) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hD := bsDenom_s_pos ⟨hα_pos, hα.2.le⟩ hr hs
            have hsqrt_s : √(α ^ 2 - (α * s) ^ 2) = α * √(1 - s ^ 2) := by
              rw [show α ^ 2 - (α * s) ^ 2 = α ^ 2 * (1 - s ^ 2) by ring,
                sqrt_mul (sq_nonneg α), sqrt_sq hα_pos.le]
            have hm_s : hm (α * s) =
                r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s)) := by
              dsimp [hm]
              have harg : 1 + r ^ 2 + 2 * r * (α * s) = 1 + r ^ 2 + 2 * r * α * s := by ring
              rw [harg]
              simp [βm, hD.2.le]
            rw [hsqrt_s, hm_s]
            ring
          _ = α ^ 2 * ∫ s in Ioo (-1 : ℝ) 1, √(1 - s ^ 2) *
                (r ^ 2 * (β (1 + r ^ 2 + 2 * r * α * s) / (1 + r ^ 2 + 2 * r * α * s))) :=
            integral_const_mul _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hinner_int hinner_nn, hsubst,
        ENNReal.ofReal_mul (sq_nonneg α), ← mul_assoc,
        ← ENNReal.ofReal_mul hw_nn]
    have hofReal_le : ENNReal.ofReal (∫ t : ℝ, r₁ ^ 2 *
        (β (1 + r₁ ^ 2 + 2 * r₁ * t) / (1 + r₁ ^ 2 + 2 * r₁ * t)) ∂μd) ≤
        ENNReal.ofReal (∫ t : ℝ, r₂ ^ 2 *
          (β (1 + r₂ ^ 2 + 2 * r₂ * t) / (1 + r₂ ^ 2 + 2 * r₂ * t)) ∂μd) := by
      rw [hto_lint r₁ hr₁, hto_lint r₂ hr₂, h5 r₁ hr₁, h5 r₂ hr₂]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      refine setLIntegral_mono' measurableSet_Ioo fun α hα ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ENNReal.ofReal_le_ofReal
        (monotoneOn_J ⟨hα.1, hα.2.le⟩ hβ_nn hβ_mono hβ_bdd hr₁ hr₂ hr₁₂)
    have hr₂_nn : 0 ≤ ∫ t : ℝ, r₂ ^ 2 *
        (β (1 + r₂ ^ 2 + 2 * r₂ * t) / (1 + r₂ ^ 2 + 2 * r₂ * t)) ∂μd := by
      refine integral_nonneg_of_ae (hμ_Ioo.mono fun t ht ↦ ?_)
      have hD := bsDenom_one_pos hr₂ ht
      exact mul_nonneg (sq_nonneg _) (div_nonneg (hβ_nn _ hD.2.le) hD.2.le)
    exact (ENNReal.ofReal_le_ofReal_iff hr₂_nn).mp hofReal_le

end BetaReduction

/-- Bounded case of Lemma A.5: for any finite-dimensional real inner product space `E` of dimension
at least `4`, any base point `θ : E`, and any nonnegative, bounded, nondecreasing function `β` on
`[0, ∞)`, the sphere average `r ↦ ∫ u, r ^ 2 * (β (‖θ + r • u‖ ^ 2) / ‖θ + r • u‖ ^ 2)` is
monotone nondecreasing on `Set.Ioi 0`. -/
private lemma monotoneOn_sphereAverage_sq_mul_div_norm_sq_of_bdd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) (θ : E)
    {β : ℝ → ℝ} (hβ_nn : ∀ t ≥ 0, 0 ≤ β t) (hβ_mono : MonotoneOn β (Set.Ici 0))
    (hβ_bdd : BddAbove (β '' Set.Ici 0)) :
    MonotoneOn
      (fun r : ℝ ↦ ∫ u : Metric.sphere (0 : E) 1,
        r ^ 2 * (β (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E)
      (Set.Ioi 0) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  by_cases hθ : θ = 0
  · subst hθ
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    have hev : ∀ r > 0, (∫ u : Metric.sphere (0 : E) 1,
        r ^ 2 * (β (‖(0 : E) + r • (u : E)‖ ^ 2) / ‖(0 : E) + r • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E) = β (r ^ 2) := by
      intro r hr
      have hcon : (fun u : Metric.sphere (0 : E) 1 ↦
          r ^ 2 * (β (‖(0 : E) + r • (u : E)‖ ^ 2) / ‖(0 : E) + r • (u : E)‖ ^ 2)) =
          fun _ ↦ β (r ^ 2) := by
        ext u
        have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
        have hnorm : ‖(0 : E) + r • (u : E)‖ = r := by
          rw [zero_add, norm_smul, hu, Real.norm_of_nonneg hr.le, mul_one]
        rw [hnorm]
        field_simp [hr.ne']
      rw [hcon, integral_const, probReal_univ, one_smul]
    dsimp only
    rw [hev r₁ hr₁, hev r₂ hr₂]
    exact hβ_mono (sq_nonneg _) (sq_nonneg _) (pow_le_pow_left₀ (le_of_lt hr₁) hr₁₂ 2)
  · let c : ℝ := ‖θ‖
    have hc : 0 < c := norm_pos_iff.mpr hθ
    let e : E := c⁻¹ • θ
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne']
    let βt : ℝ → ℝ := fun w ↦ β (c ^ 2 * w)
    have hβt_nn : ∀ w ≥ 0, 0 ≤ βt w := fun w hw ↦ hβ_nn _ (mul_nonneg (sq_nonneg _) hw)
    have hβt_mono : MonotoneOn βt (Ici 0) := fun w₁ hw₁ w₂ hw₂ hw ↦
      hβ_mono (mul_nonneg (sq_nonneg _) hw₁) (mul_nonneg (sq_nonneg _) hw₂)
        (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
    have hβt_bdd : BddAbove (βt '' Ici 0) := by
      obtain ⟨M, hM⟩ := hβ_bdd
      exact ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hM ⟨c ^ 2 * w, mul_nonneg (sq_nonneg _) hw, rfl⟩⟩
    let βtm : ℝ → ℝ := fun w ↦ if 0 ≤ w then βt w else βt 0
    have hβtm_mono : Monotone βtm := by
      intro x y hxy
      by_cases hx : 0 ≤ x
      · have hy : 0 ≤ y := le_trans hx hxy
        simp only [βtm, ite_eq_left hx, ite_eq_left hy]
        exact hβt_mono hx hy hxy
      · by_cases hy : 0 ≤ y
        · simp only [βtm, ite_eq_right hx, ite_eq_left hy]
          exact hβt_mono (le_refl 0) hy hy
        · simp only [βtm, ite_eq_right hx, ite_eq_right hy, le_refl]
    have hβtm_meas : Measurable βtm := hβtm_mono.measurable
    let d := Module.finrank ℝ E
    have hd2 : 2 ≤ d := by omega
    have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd2 e
    rw [he] at hmap
    simp only [one_mul] at hmap
    have heq_beta : ∀ r > 0,
        (∫ u : Metric.sphere (0 : E) 1,
          r ^ 2 * (β (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E) =
        ∫ t : ℝ, (r / c) ^ 2 *
          (βt (1 + (r / c) ^ 2 + 2 * (r / c) * t) / (1 + (r / c) ^ 2 + 2 * (r / c) * t))
          ∂((ProbabilityTheory.betaMeasure (((d : ℝ) - 1) / 2)
            (((d : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)) := by
      intro r hr
      let R : ℝ := r / c
      have hR : 0 < R := div_pos hr hc
      have hrew : ∀ u : Metric.sphere (0 : E) 1,
          r ^ 2 * (β (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2) =
          R ^ 2 *
            (βtm (1 + R ^ 2 + 2 * R * ⟪e, (u : E)⟫) / (1 + R ^ 2 + 2 * R * ⟪e, (u : E)⟫)) := by
        intro u
        have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
        have hnorm_sq : ‖θ + r • (u : E)‖ ^ 2 =
            c ^ 2 * (1 + R ^ 2 + 2 * R * ⟪e, (u : E)⟫) := by
          have hθe : ⟪θ, (u : E)⟫ = c * ⟪e, (u : E)⟫ := by
            dsimp [e]
            rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
          rw [norm_add_sq_real, norm_smul, hu, Real.norm_of_nonneg hr.le, mul_one,
            real_inner_smul_right, hθe]
          dsimp [c, R]
          field_simp [hc.ne']
          ring
        have harg_nn : 0 ≤ 1 + R ^ 2 + 2 * R * ⟪e, (u : E)⟫ := by
          have h1 : ‖θ + r • (u : E)‖ ^ 2 ≥ 0 := sq_nonneg _
          rw [hnorm_sq] at h1
          exact nonneg_of_mul_nonneg_right h1 (pow_pos hc 2)
        have hβ_eq : β (‖θ + r • (u : E)‖ ^ 2) =
            βtm (1 + R ^ 2 + 2 * R * ⟪e, (u : E)⟫) := by
          rw [hnorm_sq]
          simp [βtm, harg_nn, βt]
        rw [hβ_eq, hnorm_sq]
        by_cases h0 : 1 + R ^ 2 + 2 * R * ⟪e, (u : E)⟫ = 0
        · simp [h0]
        · dsimp [R]
          field_simp [hc.ne', h0]
      simp_rw [hrew]
      have hmeas_φ : AEMeasurable (fun u : Metric.sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫)
          (TauCeti.Probability.uniformSphereMeasure E) := by fun_prop
      have hmeas_f : AEStronglyMeasurable
          (fun t : ℝ ↦ R ^ 2 * (βtm (1 + R ^ 2 + 2 * R * t) / (1 + R ^ 2 + 2 * R * t)))
          ((TauCeti.Probability.uniformSphereMeasure E).map
            (fun u : Metric.sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫)) :=
        ((by fun_prop : Measurable (fun _ : ℝ ↦ R ^ 2)).mul
          ((hβtm_meas.comp (by fun_prop)).div (by fun_prop))).aestronglyMeasurable
      have him := integral_map hmeas_φ hmeas_f
      rw [hmap] at him
      rw [← him]
      refine integral_congr_ae ?_
      have hIoo : ∀ᵐ t ∂((ProbabilityTheory.betaMeasure (((d : ℝ) - 1) / 2)
          (((d : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)), t ∈ Ioo (-1 : ℝ) 1 := by
        refine (ae_map_iff (by fun_prop : Measurable fun x : ℝ ↦ -1 + 2 * x).aemeasurable
          measurableSet_Ioo).mpr ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (((d : ℝ) - 1) / 2)
          (((d : ℝ) - 1) / 2)] with x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      filter_upwards [hIoo] with t ht
      have hD := bsDenom_one_pos hR ht
      simp [βtm, hD.2.le, R]
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    dsimp only
    rw [heq_beta r₁ hr₁, heq_beta r₂ hr₂]
    exact monotoneOn_centeredBeta_sq_mul_div hd hβt_nn hβt_mono hβt_bdd
      (div_pos hr₁ hc) (div_pos hr₂ hc) (div_le_div_of_nonneg_right hr₁₂ hc.le)

/-- **Lemma A.5 (Brandwein & Strawderman 1978, pp. 394-395)**: for any finite-dimensional real
inner product space `E` of dimension at least `4`, any base point `θ : E`, and any nonnegative,
nondecreasing function `β` on `[0, ∞)`, the sphere average
`r ↦ ∫ u, r ^ 2 * (β (‖θ + r • u‖ ^ 2) / ‖θ + r • u‖ ^ 2)` is monotone nondecreasing on
`Set.Ioi 0`. -/
theorem monotoneOn_sphereAverage_sq_mul_div_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) (θ : E)
    {β : ℝ → ℝ} (hβ_nn : ∀ t ≥ 0, 0 ≤ β t) (hβ_mono : MonotoneOn β (Set.Ici 0)) :
    MonotoneOn
      (fun r : ℝ ↦ ∫ u : Metric.sphere (0 : E) 1,
        r ^ 2 * (β (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E)
      (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  let M : ℝ := β ((‖θ‖ + r₂) ^ 2)
  let β' : ℝ → ℝ := fun t ↦ min (β t) M
  have hβ'_nn : ∀ t ≥ 0, 0 ≤ β' t := fun t ht ↦
    le_min (hβ_nn t ht) (hβ_nn _ (sq_nonneg _))
  have hβ'_mono : MonotoneOn β' (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ ht ↦
    min_le_min (hβ_mono ht₁ ht₂ ht) le_rfl
  have hβ'_bdd : BddAbove (β' '' Set.Ici 0) :=
    ⟨M, by rintro _ ⟨t, _, rfl⟩; exact min_le_right _ _⟩
  have hcongr : ∀ {r : ℝ}, 0 < r → r ≤ r₂ →
      (∫ u : Metric.sphere (0 : E) 1,
        r ^ 2 * (β (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E) =
      ∫ u : Metric.sphere (0 : E) 1,
        r ^ 2 * (β' (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    intro r hr hrr₂
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hnorm : ‖θ + r • (u : E)‖ ≤ ‖θ‖ + r₂ := by
      calc
        ‖θ + r • (u : E)‖ ≤ ‖θ‖ + ‖r • (u : E)‖ := norm_add_le _ _
        _ = ‖θ‖ + r := by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
        _ ≤ ‖θ‖ + r₂ := by linarith
    have hsq : ‖θ + r • (u : E)‖ ^ 2 ≤ (‖θ‖ + r₂) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hβ_eq : β' (‖θ + r • (u : E)‖ ^ 2) = β (‖θ + r • (u : E)‖ ^ 2) :=
      min_eq_left (hβ_mono (sq_nonneg _) (sq_nonneg _) hsq)
    dsimp only
    rw [hβ_eq]
  dsimp only
  rw [hcongr hr₁ hr₁₂, hcongr hr₂ le_rfl]
  exact monotoneOn_sphereAverage_sq_mul_div_norm_sq_of_bdd hd θ hβ'_nn hβ'_mono hβ'_bdd
    hr₁ hr₂ hr₁₂

/-! ### 3. Dimension-Sharpness Counterexamples (`d = 1` and `d = 3`) -/

section Counterexamples

/-- **Dimension-1 sharpness counterexample**: in dimension `d = 1` (`EuclideanSpace ℝ (Fin 1)`),
with `θ = EuclideanSpace.single 0 1` and `β = fun _ ↦ 1`, the sphere average takes value `20 / 9` at
`r = 2` and `45 / 32 < 20 / 9` at `r = 3`, so it is not monotone on `Set.Ioi 0`. -/
theorem not_monotoneOn_sphereAverage_sq_mul_div_norm_sq_fin_one :
    ¬ MonotoneOn
        (fun r : ℝ ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          r ^ 2 * ((1 : ℝ) / ‖EuclideanSpace.single 0 (1 : ℝ) +
            r • (u : EuclideanSpace ℝ (Fin 1))‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)))
        (Set.Ioi 0) := by
  let θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hθ : ‖θ‖ = 1 := by simp [θ]
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure_of_finrank_eq_one hdim e
  have heval : ∀ r : ℝ, 0 < r → r ≠ 1 →
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        r ^ 2 * ((1 : ℝ) / ‖θ + r • (u : EuclideanSpace ℝ (Fin 1))‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) =
      (1 / 2 : ℝ) * (r ^ 2 / (1 + r ^ 2 - 2 * r)) +
        (1 / 2 : ℝ) * (r ^ 2 / (1 + r ^ 2 + 2 * r)) := by
    intro r hr _
    have hrew : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        r ^ 2 * ((1 : ℝ) / ‖θ + r • (u : EuclideanSpace ℝ (Fin 1))‖ ^ 2) =
        r ^ 2 / (1 + r ^ 2 + 2 * r * ⟪(e : EuclideanSpace ℝ (Fin 1)),
          (u : EuclideanSpace ℝ (Fin 1))⟫) := by
      intro u
      have hu : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := norm_eq_of_mem_sphere u
      have hsq : ‖θ + r • (u : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          1 + r ^ 2 + 2 * r * ⟪(e : EuclideanSpace ℝ (Fin 1)),
            (u : EuclideanSpace ℝ (Fin 1))⟫ := by
        rw [norm_add_sq_real, norm_smul, hu, Real.norm_of_nonneg hr.le, mul_one,
          real_inner_smul_right, hθ]
        dsimp [e]
        ring
      rw [hsq, mul_one_div]
    simp_rw [hrew]
    have hmeas_f : Measurable (fun t : ℝ ↦ r ^ 2 / (1 + r ^ 2 + 2 * r * t)) :=
      measurable_const.div (by fun_prop)
    have him := integral_map (μ := TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin 1)))
      (φ := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        ⟪(e : EuclideanSpace ℝ (Fin 1)), (u : EuclideanSpace ℝ (Fin 1))⟫)
      (f := fun t : ℝ ↦ r ^ 2 / (1 + r ^ 2 + 2 * r * t))
      (by fun_prop) hmeas_f.aestronglyMeasurable
    rw [hmap] at him
    rw [← him, TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul]
    ring
  intro hmono
  have hle := hmono (by norm_num : (2 : ℝ) ∈ Ioi 0) (by norm_num : (3 : ℝ) ∈ Ioi 0) (by norm_num)
  dsimp only at hle
  rw [heval 2 (by norm_num) (by norm_num), heval 3 (by norm_num) (by norm_num)] at hle
  norm_num at hle

/-- **Dimension-3 sharpness counterexample**: in dimension `d = 3` (`EuclideanSpace ℝ (Fin 3)`),
with `θ = EuclideanSpace.single 0 1` and `β = fun _ ↦ 1`, Archimedes' theorem gives `Real.log 3`
at `r = 2` and `(3 / 2) * Real.log 2 < Real.log 3` at `r = 3`, so the sphere average is not
monotone on `Set.Ioi 0`. -/
theorem not_monotoneOn_sphereAverage_sq_mul_div_norm_sq_fin_three :
    ¬ MonotoneOn
        (fun r : ℝ ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          r ^ 2 * ((1 : ℝ) / ‖EuclideanSpace.single 0 (1 : ℝ) +
            r • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
        (Set.Ioi 0) := by
  let θ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hθ : ‖θ‖ = 1 := by simp [θ]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hmap := map_inner_uniformSphereMeasure_of_finrank_eq_three hdim hθ
  have heval : ∀ r : ℝ, 1 < r →
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        r ^ 2 * ((1 : ℝ) / ‖θ + r • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      (r / 4) * (Real.log ((r + 1) ^ 2) - Real.log ((r - 1) ^ 2)) := by
    intro r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hrew : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        r ^ 2 * ((1 : ℝ) / ‖θ + r • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2) =
        r ^ 2 * (1 + r ^ 2 + 2 * r * ⟪θ, (u : EuclideanSpace ℝ (Fin 3))⟫)⁻¹ := by
      intro u
      have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
      have hsq : ‖θ + r • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          1 + r ^ 2 + 2 * r * ⟪θ, (u : EuclideanSpace ℝ (Fin 3))⟫ := by
        rw [norm_add_sq_real, norm_smul, hu, Real.norm_of_nonneg hr0.le, mul_one,
          real_inner_smul_right, hθ]
        ring
      rw [hsq, one_div]
    simp_rw [hrew]
    have him := integral_map (μ := TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin 3)))
      (φ := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪θ, (u : EuclideanSpace ℝ (Fin 3))⟫)
      (f := fun t : ℝ ↦ r ^ 2 * (1 + r ^ 2 + 2 * r * t)⁻¹)
      (by fun_prop) (by fun_prop)
    rw [hmap] at him
    rw [← him, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
      smul_eq_mul, intervalIntegral.integral_const_mul]
    have hD_pos : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < 1 + r ^ 2 + 2 * r * t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have h1 : (r - 1) ^ 2 ≤ 1 + r ^ 2 + 2 * r * t := by nlinarith [ht.1]
      exact lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr)) h1
    let F : ℝ → ℝ := fun t ↦ (2 * r)⁻¹ * Real.log (1 + r ^ 2 + 2 * r * t)
    have hF_deriv : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 + r ^ 2 + 2 * r * t)⁻¹) t := by
      intro t ht
      have hd : HasDerivAt (fun x ↦ 1 + r ^ 2 + 2 * r * x) (2 * r) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * r)).const_add (1 + r ^ 2)
      have hl := ((hasDerivAt_log (hD_pos t ht).ne').comp t hd).const_mul (2 * r)⁻¹
      refine hl.congr_deriv ?_
      field_simp [hr0.ne', (hD_pos t ht).ne']
    have hint : IntervalIntegrable (fun t ↦ (1 + r ^ 2 + 2 * r * t)⁻¹) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
      exact (hD_pos t (by rwa [uIcc_of_le (by norm_num)])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    dsimp [F]
    have hp1 : 1 + r ^ 2 + 2 * r * 1 = (r + 1) ^ 2 := by ring
    have hm1 : 1 + r ^ 2 + 2 * r * (-1) = (r - 1) ^ 2 := by ring
    rw [hp1, hm1]
    field_simp [hr0.ne']
    ring
  intro hmono
  have hle := hmono (by norm_num : (2 : ℝ) ∈ Ioi 0) (by norm_num : (3 : ℝ) ∈ Ioi 0) (by norm_num)
  dsimp only at hle
  rw [heval 2 (by norm_num), heval 3 (by norm_num)] at hle
  have hval2 : (2 / 4 : ℝ) * (Real.log ((2 + 1) ^ 2) - Real.log ((2 - 1) ^ 2)) = Real.log 3 := by
    rw [show ((2 + 1 : ℝ) ^ 2) = (3 : ℝ) ^ 2 by norm_num,
      show ((2 - 1 : ℝ) ^ 2) = (1 : ℝ) by norm_num, Real.log_pow, Real.log_one, sub_zero]
    push_cast; ring
  have hval3 : (3 / 4 : ℝ) * (Real.log ((3 + 1) ^ 2) - Real.log ((3 - 1) ^ 2)) =
      (3 / 2 : ℝ) * Real.log 2 := by
    rw [show ((3 + 1 : ℝ) ^ 2) = (2 : ℝ) ^ 4 by norm_num,
      show ((3 - 1 : ℝ) ^ 2) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hval2, hval3] at hle
  have hlog_lt : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

end Counterexamples

end Papers.arxiv_2102_13083
