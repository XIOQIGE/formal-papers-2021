module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Aimar, Ivana Gómez, "Approximating the
   identity of convolution with random mean and random variance", arXiv:2101.07867v1 (2021),
   https://arxiv.org/abs/2101.07867 (published 2022, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125701). Original preprint copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07867.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity

import Papers.arxiv_2101_07867.JointDistributionBounds
import Papers.arxiv_2101_07867.NonincreasingProfileBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof-Step Counterexamples and Sharp Bounds

Counterexamples and sharp adjusted bounds for the two intermediate proof-step inequalities in
`main.tex` (`arXiv:2101.07867v1`, Theorem 3.5 at line 386 and Theorem 3.8 at line 460).

## Main declarations

- `erratum1_counterexample`, `erratum1_repair`: Counterexample (`n = 1`, `α = β = 1`) refuting
  the pointwise kernel bound at `main.tex` line 386 (`K₁(0) = 1 > 0` and
  `K₁(1/4) ≥ 3/4 > 1/2`), paired with the sharp inequality carrying `unitBallVolume n` and
  `Metric.ball 0 (α + β)`.
- `erratum2_counterexample`, `erratum2_normalized_counterexample`, `erratum2_repair`:
  Counterexamples (`n = 1`, `φ = 𝟙_{(0, 4]}` and normalized `φ₁ = (1/8) 𝟙_{(0, 4]}`) refuting
  the dyadic series inequality at `main.tex` line 460 (`98 > 17` and `49/4 > 17/8`), paired with
  the sharp comparison carrying `φ(1) * 6^n + 20^n * ∑' l, φ(2^(l+1)) * 2^(2*l*n)`.

## Source correspondence

- `main.tex`, Theorem 3.5 (line 386) and Theorem 3.8 (line 460).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Helpers1D

private noncomputable def toEuc1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private noncomputable def ofEuc1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x.ofLp 0

private lemma norm_toEuc1 (t : ℝ) : ‖toEuc1 t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [toEuc1, Real.sqrt_sq_eq_abs]

private lemma norm_eq_abs_ofEuc1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |ofEuc1 x| := by
  rw [EuclideanSpace.norm_eq]
  simp [ofEuc1, Real.sqrt_sq_eq_abs]

private lemma measurable_ofEuc1 : Measurable ofEuc1 :=
  (continuous_apply (0 : Fin 1)).measurable.comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable

private lemma measurePreserving_ofEuc1 :
    MeasurePreserving ofEuc1 (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma volume_ball_euc1 (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    volume (Metric.ball c r) = ENNReal.ofReal (2 * r) := by
  have hpre : Metric.ball c r = ofEuc1 ⁻¹' Set.Ioo (ofEuc1 c - r) (ofEuc1 c + r) := by
    ext y
    rw [Metric.mem_ball, dist_eq_norm, norm_eq_abs_ofEuc1, Set.mem_preimage, Set.mem_Ioo]
    change |ofEuc1 y - ofEuc1 c| < r ↔ _
    rw [abs_sub_lt_iff]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpre, measurePreserving_ofEuc1.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]
  congr 1
  ring

private lemma volume_closedBall_euc1 (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (2 * r) := by
  have hpre : Metric.closedBall c r = ofEuc1 ⁻¹' Set.Icc (ofEuc1 c - r) (ofEuc1 c + r) := by
    ext y
    rw [Metric.mem_closedBall, dist_eq_norm, norm_eq_abs_ofEuc1, Set.mem_preimage, Set.mem_Icc]
    change |ofEuc1 y - ofEuc1 c| ≤ r ↔ _
    rw [abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpre, measurePreserving_ofEuc1.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]
  congr 1
  ring

end Helpers1D

section Erratum1

/-- Kernel profile `φ = 𝟙_{(0, 1)}` used in the `n = 1` counterexample to the unscaled kernel
inequality. -/
noncomputable def erratum1Profile : ℝ → ℝ :=
  Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))

/-- Joint density `γ₁(s, y) = (1/2) 𝟙_{[0, 1] × [-1, 1]}(s, y)` on `ℝ × ℝ¹` (`α = β = 1`). -/
noncomputable def erratum1Density (p : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator
    (fun _ ↦ (1 / 2 : ℝ)) p

/-- Scale majorant `g₁(s) = (1/2) 𝟙_{[0, 1]}(s)` dominating `erratum1Density (s, y)`. -/
noncomputable def erratum1Majorant (s : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) s

/-- Joint probability measure `Π₁` on `ℝ × ℝ¹` with density `erratum1Density`. -/
noncomputable def erratum1Law : Measure (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (erratum1Density p))

private lemma measurable_erratum1Density : Measurable erratum1Density :=
  measurable_const.indicator (measurableSet_Icc.prod measurableSet_closedBall)

private lemma isProbabilityMeasure_erratum1Law : IsProbabilityMeasure erratum1Law := by
  refine ⟨?_⟩
  rw [erratum1Law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hs : MeasurableSet
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hrew : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (erratum1Density p)) =
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator
        (fun _ ↦ ENNReal.ofReal (1 / 2)) := by
    ext p
    by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 <;>
      simp [erratum1Density, hp]
  rw [hrew, lintegral_indicator hs, setLIntegral_const, Measure.prod_prod, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, volume_closedBall_euc1 0 1, mul_one, one_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma averagedKernelENNReal_erratum1_ge {x : EuclideanSpace ℝ (Fin 1)} {a : ℝ}
    (ha1 : a ≤ 1)
    (hball : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      Metric.ball x s ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ENNReal.ofReal a ≤ averagedKernelENNReal erratum1Profile erratum1Law x := by
  rw [averagedKernelENNReal_def, erratum1Law]
  have hφ_meas : Measurable erratum1Profile := measurable_const.indicator measurableSet_Ioo
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (dilateRadialKernel 1 erratum1Profile p.1 (x - p.2))) := by
    simp only [dilateRadialKernel_apply]
    exact ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const 1).mul
      (hφ_meas.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst)))
  rw [lintegral_withDensity_eq_lintegral_mul (f := fun p ↦ ENNReal.ofReal (erratum1Density p)) _
    (ENNReal.measurable_ofReal.comp measurable_erratum1Density) hmeas_ker]
  simp only [Pi.mul_apply]
  have hmeas_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (erratum1Density p) *
        ENNReal.ofReal (dilateRadialKernel 1 erratum1Profile p.1 (x - p.2))) :=
    (ENNReal.measurable_ofReal.comp measurable_erratum1Density).mul hmeas_ker
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  have hslice : ∀ s ∈ Set.Ioo (0 : ℝ) a, (1 : ℝ≥0∞) ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (erratum1Density (s, y)) *
        ENNReal.ofReal (dilateRadialKernel 1 erratum1Profile s (x - y)) := fun s hs ↦ by
    have hs_pos : 0 < s := hs.1
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ha1⟩
    have hsing : (volume : Measure (EuclideanSpace ℝ (Fin 1))) ({x} : Set _) = 0 := by
      have hpre : ({x} : Set (EuclideanSpace ℝ (Fin 1))) = Metric.closedBall x 0 := by
        simp [Metric.closedBall_zero]
      rw [hpre, volume_closedBall_euc1 x 0]
      simp
    have hae_y : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), y ≠ x :=
      ae_iff.mpr (by simp [hsing])
    have hge_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        (Metric.ball x s).indicator (fun _ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * s⁻¹)) y ≤
          ENNReal.ofReal (erratum1Density (s, y)) *
            ENNReal.ofReal (dilateRadialKernel 1 erratum1Profile s (x - y)) := by
      filter_upwards [hae_y] with y hyx
      by_cases hy : y ∈ Metric.ball x s
      · have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := hball s hs hy
        have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
        have hlt : ‖x - y‖ < s := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
        have hdiv_mem : ‖x - y‖ / s ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hnorm_pos hs_pos, (div_lt_one hs_pos).mpr hlt⟩
        rw [Set.indicator_of_mem hy]
        simp [erratum1Density, hs_icc, hy_cb, erratum1Profile, hdiv_mem]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal ((1 / 2 : ℝ) * s⁻¹ * (2 * s)) := by
          have hs_ne : s ≠ 0 := hs_pos.ne'
          rw [show (1 / 2 : ℝ) * s⁻¹ * (2 * s) = 1 by field_simp [hs_ne], ENNReal.ofReal_one]
      _ = ∫⁻ y, (Metric.ball x s).indicator (fun _ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * s⁻¹)) y := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
            volume_ball_euc1 x s, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ y, ENNReal.ofReal (erratum1Density (s, y)) *
            ENNReal.ofReal (dilateRadialKernel 1 erratum1Profile s (x - y)) :=
          lintegral_mono_ae hge_ae
  calc
    ENNReal.ofReal a = ∫⁻ _s in Set.Ioo (0 : ℝ) a, (1 : ℝ≥0∞) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul]
    _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) a, ∫⁻ y, ENNReal.ofReal (erratum1Density (s, y)) *
          ENNReal.ofReal (dilateRadialKernel 1 erratum1Profile s (x - y)) :=
        setLIntegral_mono' measurableSet_Ioo hslice
    _ ≤ ∫⁻ s, ∫⁻ y, ENNReal.ofReal (erratum1Density (s, y)) *
          ENNReal.ofReal (dilateRadialKernel 1 erratum1Profile s (x - y)) :=
        setLIntegral_le_lintegral _ _

/-- Counterexample (`n = 1`, `α = β = 1`, `γ₁ = (1/2) 𝟙_{[0, 1] × [-1, 1]}`) refuting the
unscaled kernel bound `K₁(x) ≤ ‖γ‖_{L¹(L^∞)} 𝟙_{(0, α+β)}(‖x‖)`: `erratum1Law` is a
probability measure with `∫₀^∞ g₁ = 1/2`, yet `K₁(0) ≥ 1 > 0` (contradicting vanishing at `0`)
and at `x₀ = (1/4)` (`0 < ‖x₀‖ < 2`), `K₁(x₀) ≥ 3/4 > 1/2` (contradicting omission of
`V₁ = 2`). -/
theorem erratum1_counterexample :
    IsProbabilityMeasure erratum1Law ∧
    (∀ p ∉ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      erratum1Density p = 0) ∧
    IntegrableOn erratum1Majorant (Set.Ioi 0) ∧
    (∀ s > 0, ∀ y, erratum1Density (s, y) ≤ erratum1Majorant s) ∧
    (∫ s in Set.Ioi (0 : ℝ), erratum1Majorant s = 1 / 2) ∧
    ¬ (averagedKernelENNReal erratum1Profile erratum1Law 0 ≤
      ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), erratum1Majorant s) *
        (Set.Ioo (0 : ℝ) (1 + 1)).indicator 1 ‖(0 : EuclideanSpace ℝ (Fin 1))‖) ∧
    ∃ x₀ : EuclideanSpace ℝ (Fin 1), 0 < ‖x₀‖ ∧ ‖x₀‖ < 1 + 1 ∧
      ¬ (averagedKernelENNReal erratum1Profile erratum1Law x₀ ≤
        ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), erratum1Majorant s) *
          (Set.Ioo (0 : ℝ) (1 + 1)).indicator 1 ‖x₀‖) := by
  have hprob := isProbabilityMeasure_erratum1Law
  have hsupp : ∀ p ∉ Set.Icc (0 : ℝ) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, erratum1Density p = 0 := by
    intro p hp
    exact Set.indicator_of_notMem hp _
  have hmaj_eq : Set.EqOn erratum1Majorant (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ 1 / 2))
      (Set.Ioi (0 : ℝ)) := by
    intro s hs
    by_cases hs1 : s ≤ 1
    · have hm1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.le, hs1⟩
      have hm2 : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs, hs1⟩
      simp [erratum1Majorant, hm1, hm2]
    · have hm1 : s ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hs1 h.2
      have hm2 : s ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hs1 h.2
      simp [erratum1Majorant, hm1, hm2]
  have hint_ind : IntegrableOn (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)))
      (Set.Ioi 0) :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  have hint_maj : IntegrableOn erratum1Majorant (Set.Ioi 0) :=
    hint_ind.congr_fun (fun s hs ↦ (hmaj_eq hs).symm) measurableSet_Ioi
  have hle_maj : ∀ s > 0, ∀ y, erratum1Density (s, y) ≤ erratum1Majorant s := by
    intro s hs y
    by_cases hp : (s, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    · rw [erratum1Density, Set.indicator_of_mem hp, erratum1Majorant, Set.indicator_of_mem hp.1]
    · rw [hsupp _ hp]
      exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) s
  have hint_val : ∫ s in Set.Ioi (0 : ℝ), erratum1Majorant s = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hmaj_eq, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self), setIntegral_const, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hk0 : (1 : ℝ≥0∞) ≤ averagedKernelENNReal erratum1Profile erratum1Law 0 := by
    simpa using averagedKernelENNReal_erratum1_ge (a := 1) le_rfl fun s hs y hy ↦
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hy).le.trans hs.2.le)
  have hfail0 : ¬ (averagedKernelENNReal erratum1Profile erratum1Law 0 ≤
      ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), erratum1Majorant s) *
        (Set.Ioo (0 : ℝ) (1 + 1)).indicator 1 ‖(0 : EuclideanSpace ℝ (Fin 1))‖) := by
    have hnot : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ∉ Set.Ioo (0 : ℝ) (1 + 1) := by simp
    rw [Set.indicator_of_notMem hnot, mul_zero]
    intro h0
    have h1 : (1 : ℝ≥0∞) ≤ 0 := hk0.trans h0
    norm_num at h1
  let x₀ : EuclideanSpace ℝ (Fin 1) := toEuc1 (1 / 4)
  have hx₀_norm : ‖x₀‖ = 1 / 4 := by
    rw [norm_toEuc1, abs_of_pos (by norm_num)]
  have hx₀_mem : ‖x₀‖ ∈ Set.Ioo (0 : ℝ) (1 + 1) := by rw [hx₀_norm]; constructor <;> norm_num
  have hkx₀ : ENNReal.ofReal (3 / 4) ≤ averagedKernelENNReal erratum1Profile erratum1Law x₀ := by
    refine averagedKernelENNReal_erratum1_ge (by norm_num) fun s hs y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hyx : ‖y - x₀‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by simp
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ s + 1 / 4 := by linarith [hx₀_norm]
      _ ≤ 1 := by linarith [hs.2]
  have hfailx₀ : ¬ (averagedKernelENNReal erratum1Profile erratum1Law x₀ ≤
      ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), erratum1Majorant s) *
        (Set.Ioo (0 : ℝ) (1 + 1)).indicator 1 ‖x₀‖) := by
    rw [hint_val, Set.indicator_of_mem hx₀_mem, Pi.one_apply, mul_one]
    intro hle
    have hlt : ENNReal.ofReal (1 / 2) < ENNReal.ofReal (3 / 4) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact not_lt.mpr (hkx₀.trans hle) hlt
  exact ⟨hprob, hsupp, hint_maj, hle_maj, hint_val, hfail0, x₀,
    hx₀_norm ▸ by norm_num, hx₀_norm ▸ by norm_num, hfailx₀⟩

/-- Sharp kernel bound repairing the `main.tex` line 386 inequality for all `n ≥ 1`, `α, β > 0`:
`K₁(u) ≤ V_n (∫₀^∞ g) 𝟙_{B(0, α + β)}(u)` for every `u ∈ ℝⁿ` (including `u = 0`). -/
theorem erratum1_repair
    {n : ℕ} [NeZero n] {α β : ℝ}
    {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hγ_nonneg : ∀ p, 0 ≤ γ p)
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) α ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) β → γ p = 0)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hγ_le : ∀ s > 0, ∀ y, γ (s, y) ≤ g s)
    (u : EuclideanSpace ℝ (Fin n)) :
    averagedKernelENNReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
      ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p))) u ≤
      ENNReal.ofReal (unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s) *
        (Metric.ball 0 (α + β)).indicator 1 u :=
  averagedKernelENNReal_selfSimilar_base_bound hγ_meas hγ_nonneg hγ_supp hg_int hγ_le u

end Erratum1

section Erratum2

/-- Radial profile `φ = 𝟙_{(0, 4]}` refuting the unscaled dyadic series comparison at
`main.tex` line 460 (`98 ≤ 17` is false), while satisfying all theorem hypotheses at `n = 1`. -/
noncomputable def erratum2Profile : ℝ → ℝ :=
  Set.indicator (Set.Ioc (0 : ℝ) 4) (fun _ ↦ (1 : ℝ))

/-- Counterexample (`n = 1`, `φ = 𝟙_{(0, 4]}`) verifying all nonincreasing finite-moment profile
hypotheses and refuting the unscaled dyadic inequality `main.tex` line 460 (`98 > 17`). -/
theorem erratum2_counterexample :
    Measurable erratum2Profile ∧
    (∀ ρ > 0, 0 ≤ erratum2Profile ρ) ∧
    (∃ M : ℝ, ∀ ρ > 0, erratum2Profile ρ ≤ M) ∧
    AntitoneOn erratum2Profile (Set.Ioi 0) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 1 * erratum2Profile ‖x‖) ∧
    (∑' k : ℕ, erratum2Profile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
      ((2 : ℝ) ^ (k + 1) + 1) ^ 1 = 98) ∧
    (erratum2Profile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
      ∑' l : ℕ, erratum2Profile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1) = 17) ∧
    ¬ (∑' k : ℕ, erratum2Profile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
        ((2 : ℝ) ^ (k + 1) + 1) ^ 1 ≤
      erratum2Profile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
        ∑' l : ℕ, erratum2Profile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1)) := by
  have hmeas : Measurable erratum2Profile := measurable_const.indicator measurableSet_Ioc
  have hnonneg : ∀ ρ > 0, 0 ≤ erratum2Profile ρ := fun ρ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ρ
  have hbdd : ∃ M : ℝ, ∀ ρ > 0, erratum2Profile ρ ≤ M := ⟨1, fun ρ _ ↦ by
    by_cases h : ρ ∈ Set.Ioc (0 : ℝ) 4 <;> simp [erratum2Profile, h]⟩
  have hmono : AntitoneOn erratum2Profile (Set.Ioi 0) := by
    intro a _ b hb hab
    by_cases ha4 : a ≤ 4
    · have ha_mem : a ∈ Set.Ioc (0 : ℝ) 4 := ⟨‹a ∈ Set.Ioi 0›, ha4⟩
      by_cases hb4 : b ≤ 4
      · have hb_mem : b ∈ Set.Ioc (0 : ℝ) 4 := ⟨hb, hb4⟩
        simp [erratum2Profile, ha_mem, hb_mem]
      · have hb_not : b ∉ Set.Ioc (0 : ℝ) 4 := fun h ↦ hb4 h.2
        simp [erratum2Profile, ha_mem, hb_not]
    · have ha_not : a ∉ Set.Ioc (0 : ℝ) 4 := fun h ↦ ha4 h.2
      have hb_not : b ∉ Set.Ioc (0 : ℝ) 4 := fun h ↦ ha4 (hab.trans h.2)
      simp [erratum2Profile, ha_not, hb_not]
  have hmom : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 1 * erratum2Profile ‖x‖) := by
    have hvol4 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4) ≠ ⊤ := by
      rw [volume_closedBall_euc1 0 4]
      exact ENNReal.ofReal_ne_top
    have hmc4 : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4) :=
      measurableSet_closedBall
    refine Integrable.mono' ((integrableOn_const (C := (1 : ℝ)) hvol4).integrable_indicator hmc4
        |>.const_mul 4)
      ((measurable_norm.pow_const 1).mul (hmeas.comp measurable_norm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hp_nn : 0 ≤ erratum2Profile ‖x‖ := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 1) hp_nn)]
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4
    · rw [Set.indicator_of_mem hx]
      have hx4 : ‖x‖ ≤ 4 := mem_closedBall_zero_iff.mp hx
      have hp1 : erratum2Profile ‖x‖ ≤ 1 := by
        by_cases hm : ‖x‖ ∈ Set.Ioc (0 : ℝ) 4 <;> simp [erratum2Profile, hm]
      simpa using mul_le_mul hx4 hp1 hp_nn (by norm_num)
    · have hx4 : ¬ ‖x‖ ≤ 4 := fun h ↦ hx (mem_closedBall_zero_iff.mpr h)
      have hnot : ‖x‖ ∉ Set.Ioc (0 : ℝ) 4 := fun h ↦ hx4 h.2
      simp [erratum2Profile, hnot, hx]
  have hpow_gt4 : ∀ k : ℕ, 3 ≤ k → (4 : ℝ) < (2 : ℝ) ^ k := fun k hk ↦ by
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right (n := 2) (by norm_num) hk
    linarith
  have hlhs : ∑' k : ℕ, erratum2Profile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
      ((2 : ℝ) ^ (k + 1) + 1) ^ 1 = 98 := by
    rw [tsum_eq_sum (s := Finset.range 3) (fun k hk ↦ by
      have hk3 : 3 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
      have hnot : (2 : ℝ) ^ k ∉ Set.Ioc (0 : ℝ) 4 := fun h ↦ not_lt.mpr h.2 (hpow_gt4 k hk3)
      simp [erratum2Profile, hnot])]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hm1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have hm2 : (2 : ℝ) ∈ Set.Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have hm4 : (4 : ℝ) ∈ Set.Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have h4eq : ((2 : ℝ) ^ 2) = 4 := by norm_num
    simp [erratum2Profile, h4eq, hm1, hm2, hm4]
    norm_num
  have hrhs : erratum2Profile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
      ∑' l : ℕ, erratum2Profile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1) = 17 := by
    rw [tsum_eq_sum (s := Finset.range 2) (fun l hl ↦ by
      have hl3 : 3 ≤ l + 1 := by
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hl)
        omega
      have hnot : (2 : ℝ) ^ (l + 1) ∉ Set.Ioc (0 : ℝ) 4 := fun h ↦
        not_lt.mpr h.2 (hpow_gt4 (l + 1) hl3)
      simp [erratum2Profile, hnot])]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_one, mul_zero,
      pow_zero, pow_one]
    have hm1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have hm2 : (2 : ℝ) ∈ Set.Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have hm4 : (4 : ℝ) ∈ Set.Ioc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
    have h4eq : ((2 : ℝ) ^ 2) = 4 := by norm_num
    simp [erratum2Profile, h4eq, hm1, hm2, hm4]
    norm_num
  refine ⟨hmeas, hnonneg, hbdd, hmono, hmom, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Normalized radial profile `φ₁ = (1 / 8) 𝟙_{(0, 4]}` in dimension `n = 1`, satisfying both
the standing unit-mass normalization `ω₁ ∫₀^∞ φ₁(ρ) dρ = 1` and all nonincreasing finite-moment
hypotheses while refuting `main.tex` line 460 (`49 / 4 > 17 / 8`). -/
noncomputable def erratum2NormalizedProfile (ρ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * erratum2Profile ρ

/-- Normalized counterexample (`n = 1`, `φ₁ = (1 / 8) 𝟙_{(0, 4]}`) satisfying
`IsNormalizedRadialProfile 1`, boundedness, monotonicity, and finite first moment while refuting
the unscaled dyadic inequality at `main.tex` line 460 (`49 / 4 > 17 / 8`). -/
theorem erratum2_normalized_counterexample :
    IsNormalizedRadialProfile 1 erratum2NormalizedProfile ∧
    (∃ M : ℝ, ∀ ρ > 0, erratum2NormalizedProfile ρ ≤ M) ∧
    AntitoneOn erratum2NormalizedProfile (Set.Ioi 0) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖x‖ ^ 1 * erratum2NormalizedProfile ‖x‖) ∧
    (∑' k : ℕ, erratum2NormalizedProfile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
      ((2 : ℝ) ^ (k + 1) + 1) ^ 1 = 49 / 4) ∧
    (erratum2NormalizedProfile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
      ∑' l : ℕ, erratum2NormalizedProfile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1) =
        17 / 8) ∧
    ¬ (∑' k : ℕ, erratum2NormalizedProfile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
        ((2 : ℝ) ^ (k + 1) + 1) ^ 1 ≤
      erratum2NormalizedProfile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
        ∑' l : ℕ, erratum2NormalizedProfile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1)) := by
  obtain ⟨hmeas, hnonneg, ⟨M, hM⟩, hmono, hmom, hlhs, hrhs, _⟩ := erratum2_counterexample
  have hmeas_n : Measurable erratum2NormalizedProfile := measurable_const.mul hmeas
  have hnonneg_n : ∀ ρ > 0, 0 ≤ erratum2NormalizedProfile ρ := fun ρ hρ ↦
    mul_nonneg (by norm_num) (hnonneg ρ hρ)
  have hzero_n : ∀ ρ ≤ 0, erratum2NormalizedProfile ρ = 0 := fun ρ hρ ↦ by
    have hnot : ρ ∉ Set.Ioc (0 : ℝ) 4 := fun h ↦ not_lt_of_ge hρ h.1
    simp [erratum2NormalizedProfile, erratum2Profile, hnot]
  have hint_prof : IntegrableOn erratum2Profile (Set.Ioi (0 : ℝ)) :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  have hint_n : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (1 - 1) * erratum2NormalizedProfile ρ)
      (Set.Ioi (0 : ℝ)) := by
    have h1 : (fun ρ : ℝ ↦ ρ ^ (1 - 1) * erratum2NormalizedProfile ρ) =
        fun ρ ↦ (1 / 8 : ℝ) * erratum2Profile ρ := by
      ext ρ; simp [erratum2NormalizedProfile]
    rw [h1]
    exact hint_prof.const_mul (1 / 8 : ℝ)
  have hint_prof_val : ∫ ρ in Set.Ioi (0 : ℝ), erratum2Profile ρ = 4 := by
    rw [erratum2Profile, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, mul_one]
  have hω1 : unitSphereMeasure 1 = 2 := by
    rw [unitSphereMeasure_eq_nat_mul_unitBallVolume, unitBallVolume_def, Measure.real,
      volume_ball_euc1 0 1, mul_one, ENNReal.toReal_ofReal (by norm_num), Nat.cast_one, one_mul]
  have hnorm_eq : unitSphereMeasure 1 *
      ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (1 - 1) * erratum2NormalizedProfile ρ = 1 := by
    simp only [Nat.sub_self, pow_zero, one_mul, erratum2NormalizedProfile,
      integral_const_mul, hint_prof_val, hω1]
    norm_num
  have hprof_norm : IsNormalizedRadialProfile 1 erratum2NormalizedProfile :=
    isNormalizedRadialProfile_iff.mpr ⟨hmeas_n, hnonneg_n, hzero_n, hint_n, hnorm_eq⟩
  have hbdd_n : ∃ M₁ : ℝ, ∀ ρ > 0, erratum2NormalizedProfile ρ ≤ M₁ :=
    ⟨(1 / 8 : ℝ) * M, fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hM ρ hρ) (by norm_num)⟩
  have hmono_n : AntitoneOn erratum2NormalizedProfile (Set.Ioi 0) :=
    fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left (hmono ha hb hab) (by norm_num)
  have hmom_n : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖x‖ ^ 1 * erratum2NormalizedProfile ‖x‖) := by
    simpa [erratum2NormalizedProfile, mul_left_comm] using hmom.const_mul (1 / 8 : ℝ)
  have hlhs_n : ∑' k : ℕ, erratum2NormalizedProfile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
      ((2 : ℝ) ^ (k + 1) + 1) ^ 1 = 49 / 4 := by
    have hrew : (fun k : ℕ ↦ erratum2NormalizedProfile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
        ((2 : ℝ) ^ (k + 1) + 1) ^ 1) =
        fun k : ℕ ↦ (1 / 8 : ℝ) * (erratum2Profile ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ 1 *
          ((2 : ℝ) ^ (k + 1) + 1) ^ 1) := by
      ext k; simp only [erratum2NormalizedProfile]; ring
    rw [hrew, tsum_mul_left, hlhs]
    norm_num
  have hrhs_n : erratum2NormalizedProfile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
      ∑' l : ℕ, erratum2NormalizedProfile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1) =
        17 / 8 := by
    have hrew : (fun l : ℕ ↦
        erratum2NormalizedProfile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1)) =
        fun l : ℕ ↦ (1 / 8 : ℝ) * (erratum2Profile ((2 : ℝ) ^ (l + 1)) *
          (2 : ℝ) ^ (2 * l * 1)) := by
      ext l; simp only [erratum2NormalizedProfile]; ring
    rw [hrew, tsum_mul_left]
    have h1 : erratum2NormalizedProfile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
        (1 / 8 : ℝ) *
          ∑' l : ℕ, erratum2Profile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1) =
        (1 / 8 : ℝ) * (erratum2Profile 1 * (2 : ℝ) ^ 1 * (6 : ℝ) ^ 1 +
          ∑' l : ℕ, erratum2Profile ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * 1)) := by
      simp only [erratum2NormalizedProfile]; ring
    rw [h1, hrhs]
    norm_num
  refine ⟨hprof_norm, hbdd_n, hmono_n, hmom_n, hlhs_n, hrhs_n, ?_⟩
  rw [hlhs_n, hrhs_n]
  norm_num

/-- Sharp dyadic comparison repairing `main.tex` line 460 for all `n ≥ 1`: the shifted sum is
bounded by `φ(1) 6^n + 20^n ∑' l, φ(2^(l+1)) 2^(2 l n)`, which is at most
`φ(1) 6^n + 20^n ∫₀^∞ ρ^(2n-1) φ(ρ) dρ < ∞`. -/
theorem erratum2_repair {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ)
    (hφ_mono : AntitoneOn φ (Set.Ioi 0))
    (hφ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ n * φ ‖x‖)) :
    Summable (fun k : ℕ ↦ φ ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ n *
      ((2 : ℝ) ^ (k + 1) + 1) ^ n) ∧
    Summable (fun l : ℕ ↦ φ ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * n)) ∧
    (∑' k : ℕ, φ ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ n * ((2 : ℝ) ^ (k + 1) + 1) ^ n ≤
      φ 1 * (6 : ℝ) ^ n + (20 : ℝ) ^ n * ∑' l : ℕ, φ ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * n)) ∧
    (φ 1 * (6 : ℝ) ^ n + (20 : ℝ) ^ n * ∑' l : ℕ, φ ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * n) ≤
      φ 1 * (6 : ℝ) ^ n + (20 : ℝ) ^ n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ) := by
  obtain ⟨hsumm_a, _⟩ := dyadic_tail_summable_and_bound hφ_nonneg hφ_mono hφ_mom
  have hint_mom : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 * n - 1) * φ ρ) (Set.Ioi (0 : ℝ)) := by
    have h0 := (integrable_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (f := fun ρ : ℝ ↦ ρ ^ n * φ ρ)).mp hφ_mom
    rw [finrank_euclideanSpace_fin] at h0
    have h_eq : (fun ρ : ℝ ↦ ρ ^ (n - 1) • (ρ ^ n * φ ρ)) =
        fun ρ : ℝ ↦ ρ ^ (2 * n - 1) * φ ρ := by
      ext ρ
      rw [smul_eq_mul, ← mul_assoc, ← pow_add]
      congr 2
      have hn : 1 ≤ n := NeZero.pos n
      omega
    rwa [h_eq] at h0
  have hdisj : Pairwise (fun k₁ k₂ : ℕ ↦
      Disjoint (Set.Ioc ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ (k₁ + 1)))
        (Set.Ioc ((2 : ℝ) ^ k₂) ((2 : ℝ) ^ (k₂ + 1)))) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_iff]
    intro ρ ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := by
        exact_mod_cast Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [h1.2, h2.1]
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := by
        exact_mod_cast Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [h1.1, h2.2]
  have hpiece : ∀ k : ℕ, φ ((2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (2 * k * n) ≤
      ∫ ρ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ρ ^ (2 * n - 1) * φ ρ := fun k ↦ by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hsub : Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ hmem ↦ lt_trans h2k_pos hmem.1
    have hint_k := hint_mom.mono_set hsub
    have hint_c : IntegrableOn
        (fun _ : ℝ ↦ ((2 : ℝ) ^ k) ^ (2 * n - 1) * φ ((2 : ℝ) ^ (k + 1)))
        (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono_int := setIntegral_mono_on hint_c hint_k measurableSet_Ioc fun ρ hρ ↦
      mul_le_mul (pow_le_pow_left₀ h2k_pos.le hρ.1.le (2 * n - 1))
        (hφ_mono (lt_trans h2k_pos hρ.1) h2k1_pos hρ.2) (hφ_nonneg _ h2k1_pos)
        (pow_nonneg (lt_trans h2k_pos hρ.1).le _)
    have hconst_eq : (∫ _ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          ((2 : ℝ) ^ k) ^ (2 * n - 1) * φ ((2 : ℝ) ^ (k + 1))) =
        φ ((2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (2 * k * n) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        show (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k = (2 : ℝ) ^ k by ring,
        ENNReal.toReal_ofReal h2k_pos.le, ← mul_assoc, ← pow_succ',
        show 2 * n - 1 + 1 = 2 * n by have := NeZero.pos n; omega,
        ← pow_mul, mul_comm]
      congr 1
      ring_nf
    exact hconst_eq.symm.trans_le hmono_int
  have hsum_u : ∀ u : Finset ℕ,
      ∑ k ∈ u, φ ((2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (2 * k * n) ≤
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ := fun u ↦ by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ u) ↦ hpiece k
    have h2 : (∑ k ∈ u, ∫ ρ in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          ρ ^ (2 * n - 1) * φ ρ) =
        ∫ ρ in ⋃ k ∈ u, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ρ ^ (2 * n - 1) * φ ρ :=
      (integral_biUnion_finset u (fun _ _ ↦ measurableSet_Ioc) (fun _ _ _ _ hne ↦ hdisj hne)
        (fun k _ ↦ hint_mom.mono_set fun _ hmem ↦ lt_trans (by positivity) hmem.1)).symm
    have h3 : (∫ ρ in ⋃ k ∈ u, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          ρ ^ (2 * n - 1) * φ ρ) ≤
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ := by
      have hsub_u : ⋃ k ∈ u, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ⊆ Set.Ioi (0 : ℝ) :=
        Set.iUnion₂_subset fun k _ _ hmem ↦
          lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hmem.1
      refine setIntegral_mono_set hint_mom ?_ hsub_u.eventuallySubset
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun ρ hρ ↦
        mul_nonneg (pow_nonneg hρ.le _) (hφ_nonneg ρ hρ)
    exact (h1.trans_eq h2).trans h3
  have hnonneg_b : ∀ l : ℕ, 0 ≤ φ ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * n) := fun l ↦
    mul_nonneg (hφ_nonneg _ (by positivity)) (by positivity)
  have hsumm_b : Summable (fun l : ℕ ↦ φ ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * n)) :=
    summable_of_sum_le hnonneg_b hsum_u
  have htsum_b : (∑' l : ℕ, φ ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * n)) ≤
      ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * n - 1) * φ ρ :=
    Real.tsum_le_of_sum_le hnonneg_b hsum_u
  let a : ℕ → ℝ :=
    fun k ↦ φ ((2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1)) ^ n * ((2 : ℝ) ^ (k + 1) + 1) ^ n
  have ha_shift : ∀ k : ℕ,
      a (k + 1) ≤ (20 : ℝ) ^ n * (φ ((2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (2 * k * n)) := fun k ↦ by
    dsimp only [a]
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h4 : (2 : ℝ) ^ (k + 1 + 1) = 4 * (2 : ℝ) ^ k := by ring
    have h5 : (2 : ℝ) ^ (k + 1 + 1) + 1 ≤ 5 * (2 : ℝ) ^ k := by linarith
    have hp1 : ((2 : ℝ) ^ (k + 1 + 1)) ^ n = (4 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n := by
      rw [h4, mul_pow]
    have hp2 : ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n ≤ (5 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n := by
      calc ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n
          ≤ (5 * (2 : ℝ) ^ k) ^ n := pow_le_pow_left₀ (by positivity) h5 n
        _ = (5 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n := mul_pow _ _ _
    have hp12 : ((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n ≤
        (20 : ℝ) ^ n * (2 : ℝ) ^ (2 * k * n) := by
      calc ((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n
          ≤ ((4 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n) * ((5 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n) :=
            mul_le_mul_of_nonneg_left hp2 (by positivity) |>.trans_eq (by rw [hp1])
        _ = ((4 : ℝ) ^ n * (5 : ℝ) ^ n) * (((2 : ℝ) ^ k) ^ n * ((2 : ℝ) ^ k) ^ n) := by ring
        _ = (20 : ℝ) ^ n * (2 : ℝ) ^ (2 * k * n) := by
            rw [← mul_pow, show (4 : ℝ) * 5 = 20 by norm_num, ← pow_mul, ← pow_add]
            congr 2
            ring
    calc φ ((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n
        = φ ((2 : ℝ) ^ (k + 1)) *
            (((2 : ℝ) ^ (k + 1 + 1)) ^ n * ((2 : ℝ) ^ (k + 1 + 1) + 1) ^ n) := by ring
      _ ≤ φ ((2 : ℝ) ^ (k + 1)) * ((20 : ℝ) ^ n * (2 : ℝ) ^ (2 * k * n)) :=
          mul_le_mul_of_nonneg_left hp12 (hφ_nonneg _ (by positivity))
      _ = (20 : ℝ) ^ n * (φ ((2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (2 * k * n)) := by ring
  have hsumm_shift : Summable (fun k : ℕ ↦ a (k + 1)) := (summable_nat_add_iff 1).mpr hsumm_a
  have ha0 : a 0 = φ 1 * (6 : ℝ) ^ n := by
    dsimp only [a]
    rw [pow_zero, zero_add, pow_one,
      show φ 1 * (2 : ℝ) ^ n * ((2 : ℝ) + 1) ^ n = φ 1 * ((2 : ℝ) * 3) ^ n by
        rw [mul_pow]; ring]
    norm_num
  have ha0' : φ ((2 : ℝ) ^ 0) * ((2 : ℝ) ^ (0 + 1)) ^ n * ((2 : ℝ) ^ (0 + 1) + 1) ^ n =
      φ 1 * (6 : ℝ) ^ n := ha0
  have hseries_le : ∑' k : ℕ, a k ≤
      φ 1 * (6 : ℝ) ^ n +
        (20 : ℝ) ^ n * ∑' l : ℕ, φ ((2 : ℝ) ^ (l + 1)) * (2 : ℝ) ^ (2 * l * n) := by
    rw [hsumm_a.tsum_eq_zero_add, ha0', ← tsum_mul_left]
    refine add_le_add le_rfl (hsumm_shift.tsum_le_tsum ha_shift (hsumm_b.mul_left _))
  exact ⟨hsumm_a, hsumm_b, hseries_le,
    add_le_add le_rfl (mul_le_mul_of_nonneg_left htsum_b (pow_nonneg (by norm_num) n))⟩

end Erratum2

end Papers.arxiv_2101_07867
