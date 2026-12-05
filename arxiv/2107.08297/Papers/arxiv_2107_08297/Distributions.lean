module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Vu, Sara Migliorini, Ahmed Eldawy,
   Alberto Belussi, "Spatial Data Generators", arXiv:2107.08297,
   https://arxiv.org/abs/2107.08297. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2107_08297.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive Samplers, Box–Muller Transform, Algorithm 1, and Uniform Generator (`arXiv:2107.08297`)

This module proves the exact measure-theoretic distributions of Equations (1)–(3), the structural
invariants of Algorithm 1 (`algo:basicGen`), and the properties of the Uniform point generator
(Section 2.1, Equation (4)) from Tin Vu, Sara Migliorini, Ahmed Eldawy, and Alberto Belussi,
*Spatial Data Generators* (`arXiv:2107.08297`, `main.tex`).

## Main results

* `Papers.arxiv_2107_08297.map_bernoulliSample_uniformMeasure` and
  `map_bernoulliBool_uniformMeasure`: pushing `TauCeti.Probability.uniformMeasure 0 1` forward
  through Equation (1) (`bernoulliSample p` / `bernoulliBool p`) yields
  `ProbabilityTheory.bernoulliMeasure` (`main.tex:306-313`).
* `Papers.arxiv_2107_08297.map_uniformSample_uniformMeasure`: pushing
  `TauCeti.Probability.uniformMeasure 0 1` forward through Equation (2) (`uniformSample a b`)
  yields `TauCeti.Probability.uniformMeasure a b` (`main.tex:315-317`).
* `Papers.arxiv_2107_08297.boxMullerPair_law` and `boxMullerSin_law`: full measure-theoretic
  proof of the Box–Muller transform (Equation (3), `main.tex:319-321`), establishing that
  `boxMullerSin μ σ` has exact law `ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, _⟩`.
* `Papers.arxiv_2107_08297.basicGen_length_le`, `basicGen_length_eq_of_all_mem`,
  `basicGen_center_mem_unitSquareSet`, `basicGen_dims_mem_Ico`: invariants of Algorithm 1
  (`algo:basicGen`, `main.tex:328-345`).
* `Papers.arxiv_2107_08297.genPntUniform_mem_unitSquareSet` and `genPntUniform_law`:
  properties of the Uniform point generator (`main.tex:349-355`).
-/

public section

namespace Papers.arxiv_2107_08297

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Equation (1): Bernoulli Sampler -/

/-- `bernoulliSample p` is measurable for every `p : ℝ`. -/
@[fun_prop]
theorem measurable_bernoulliSample (p : ℝ) : Measurable (bernoulliSample p) := by
  classical
  have h : bernoulliSample p = fun u : ℝ ↦ if u < p then (1 : ℕ) else 0 := by
    ext u
    by_cases hu : u < p
    · simp [bernoulliSample_of_lt hu, hu]
    · simp [bernoulliSample_of_le (le_of_not_gt hu), hu]
  rw [h]
  exact Measurable.ite (measurableSet_Iio (a := p)) measurable_const measurable_const

/-- `bernoulliBool p` is measurable for every `p : ℝ`. -/
@[fun_prop]
theorem measurable_bernoulliBool (p : ℝ) : Measurable (bernoulliBool p) := by
  classical
  have h : bernoulliBool p = fun u : ℝ ↦ if u < p then true else false := by
    ext u
    by_cases hu : u < p
    · simp [(bernoulliBool_eq_true_iff p u).mpr hu, hu]
    · simp only [hu, ↓reduceIte]
      cases hb : bernoulliBool p u
      · rfl
      · exact absurd ((bernoulliBool_eq_true_iff p u).mp hb) hu
  rw [h]
  exact Measurable.ite (measurableSet_Iio (a := p)) measurable_const measurable_const

private lemma uniformMeasure_Iio_eq_unitInterval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    uniformMeasure 0 1 (Set.Iio p) =
      (unitInterval.toNNReal ⟨p, hp0, hp1⟩ : ENNReal) := by
  rw [uniformMeasure_Iio zero_lt_one hp1]
  have h : (p - 0) / (1 - 0) = p := by ring
  rw [h, ENNReal.ofReal_eq_coe_nnreal hp0]
  rfl

private lemma uniformMeasure_Ici_eq_unitInterval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    uniformMeasure 0 1 (Set.Ici p) =
      (unitInterval.toNNReal (unitInterval.symm ⟨p, hp0, hp1⟩) : ENNReal) := by
  rw [uniformMeasure_Ici zero_lt_one hp0]
  have h : (1 - p) / (1 - 0) = 1 - p := by ring
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [h, ENNReal.ofReal_eq_coe_nnreal h1p]
  rfl

/-- Equation (1) (`main.tex:306-313`): under `u ~ Uniform(0, 1)` and `p ∈ [0, 1]`,
`bernoulliSample p u` follows `ProbabilityTheory.bernoulliMeasure 1 0 ⟨p, hp⟩`. -/
theorem map_bernoulliSample_uniformMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (uniformMeasure 0 1).map (bernoulliSample p) =
      bernoulliMeasure (1 : ℕ) 0 ⟨p, hp0, hp1⟩ := by
  ext s hs
  classical
  rw [Measure.map_apply (measurable_bernoulliSample p) hs, bernoulliMeasure_apply _ hs]
  have hpre : bernoulliSample p ⁻¹' s =
      (if (1 : ℕ) ∈ s then Set.Iio p else ∅) ∪ (if (0 : ℕ) ∈ s then Set.Ici p else ∅) := by
    ext u
    by_cases hu : u < p
    · have h1 : bernoulliSample p u = 1 := bernoulliSample_of_lt hu
      simp only [Set.mem_preimage, h1, Set.mem_union]
      by_cases h1s : (1 : ℕ) ∈ s <;> by_cases h0s : (0 : ℕ) ∈ s <;>
        simp [h1s, h0s, hu, not_le.mpr hu]
    · have hle : p ≤ u := le_of_not_gt hu
      have h0 : bernoulliSample p u = 0 := bernoulliSample_of_le hle
      simp only [Set.mem_preimage, h0, Set.mem_union]
      by_cases h1s : (1 : ℕ) ∈ s <;> by_cases h0s : (0 : ℕ) ∈ s <;>
        simp [h1s, h0s, hu, hle]
  rw [hpre]
  have hIio := uniformMeasure_Iio_eq_unitInterval hp0 hp1
  have hIci := uniformMeasure_Ici_eq_unitInterval hp0 hp1
  by_cases h1s : (1 : ℕ) ∈ s <;> by_cases h0s : (0 : ℕ) ∈ s
  · have hunion : Set.Iio p ∪ Set.Ici p = Set.univ := Set.Iio_union_Ici
    simp [h1s, h0s, hunion]
  · simp [h1s, h0s, hIio]
  · simp [h1s, h0s, hIci]
  · simp [h1s, h0s]

/-- Boolean form of Equation (1) (`main.tex:306-313`): under `u ~ Uniform(0, 1)`,
`bernoulliBool p` has law `ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩`. -/
theorem map_bernoulliBool_uniformMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (uniformMeasure 0 1).map (bernoulliBool p) =
      bernoulliMeasure true false ⟨p, hp0, hp1⟩ := by
  ext s hs
  classical
  rw [Measure.map_apply (measurable_bernoulliBool p) hs, bernoulliMeasure_apply _ hs]
  have hpre : bernoulliBool p ⁻¹' s =
      (if true ∈ s then Set.Iio p else ∅) ∪ (if false ∈ s then Set.Ici p else ∅) := by
    ext u
    by_cases hu : u < p
    · have ht : bernoulliBool p u = true := (bernoulliBool_eq_true_iff p u).mpr hu
      simp only [Set.mem_preimage, ht, Set.mem_union]
      by_cases hts : true ∈ s <;> by_cases hfs : false ∈ s <;>
        simp [hts, hfs, hu, not_le.mpr hu]
    · have hle : p ≤ u := le_of_not_gt hu
      have hf : bernoulliBool p u = false := by
        cases h : bernoulliBool p u
        · rfl
        · exact absurd ((bernoulliBool_eq_true_iff p u).mp h) hu
      simp only [Set.mem_preimage, hf, Set.mem_union]
      by_cases hts : true ∈ s <;> by_cases hfs : false ∈ s <;>
        simp [hts, hfs, hu, hle]
  rw [hpre]
  have hIio := uniformMeasure_Iio_eq_unitInterval hp0 hp1
  have hIci := uniformMeasure_Ici_eq_unitInterval hp0 hp1
  by_cases hts : true ∈ s <;> by_cases hfs : false ∈ s
  · have hunion : Set.Iio p ∪ Set.Ici p = Set.univ := Set.Iio_union_Ici
    simp [hts, hfs, hunion]
  · simp [hts, hfs, hIio]
  · simp [hts, hfs, hIci]
  · simp [hts, hfs]

/-! ### Equation (2): Uniform Sampler -/

/-- `uniformSample a b` is continuous. -/
@[fun_prop]
theorem continuous_uniformSample (a b : ℝ) : Continuous (uniformSample a b) := by
  have h : uniformSample a b = fun u : ℝ ↦ (b - a) * u + a := by
    ext u
    exact uniformSample_apply a b u
  rw [h]
  fun_prop

/-- `uniformSample a b` is measurable. -/
@[fun_prop]
theorem measurable_uniformSample (a b : ℝ) : Measurable (uniformSample a b) :=
  (continuous_uniformSample a b).measurable

/-- Equation (2) (`main.tex:315-317`): for `a < b`, pushing `Uniform(0, 1)` forward through
`U(a, b) = (b - a) * u + a` produces `TauCeti.Probability.uniformMeasure a b`. -/
theorem map_uniformSample_uniformMeasure {a b : ℝ} (hab : a < b) :
    (uniformMeasure 0 1).map (uniformSample a b) = uniformMeasure a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  ext s hs
  rw [Measure.map_apply (measurable_uniformSample a b) hs, uniformMeasure_apply,
    uniformMeasure_apply]
  have h01 : (ENNReal.ofReal (1 - 0))⁻¹ = 1 := by simp
  rw [h01, one_mul]
  let invF : ℝ → ℝ := fun y ↦ (b - a)⁻¹ * y + (-a * (b - a)⁻¹)
  have hpre : uniformSample a b ⁻¹' s ∩ Set.Ioc 0 1 = invF '' (s ∩ Set.Ioc a b) := by
    ext u
    constructor
    · rintro ⟨hu_s, hu0, hu1⟩
      refine ⟨uniformSample a b u, ⟨hu_s, ?_, ?_⟩, ?_⟩
      · rw [uniformSample_apply]; nlinarith
      · rw [uniformSample_apply]; nlinarith
      · dsimp [invF]
        rw [uniformSample_apply]
        field_simp [ne_of_gt hba]
        ring
    · rintro ⟨y, ⟨hy_s, hya, hyb⟩, rfl⟩
      have hval : uniformSample a b (invF y) = y := by
        rw [uniformSample_apply]
        dsimp [invF]
        field_simp [ne_of_gt hba]
        ring
      have hdiv : invF y = (y - a) / (b - a) := by
        dsimp [invF]
        ring
      refine ⟨?_, ?_, ?_⟩
      · change uniformSample a b (invF y) ∈ s
        rw [hval]
        exact hy_s
      · rw [hdiv]
        exact div_pos (sub_pos.mpr hya) hba
      · rw [hdiv]
        exact (div_le_one hba).mpr (sub_le_sub_right hyb a)
  rw [hpre]
  have hinv_meas : MeasurableSet (s ∩ Set.Ioc a b) := hs.inter measurableSet_Ioc
  have hinv_deriv : ∀ y ∈ s ∩ Set.Ioc a b,
      HasDerivWithinAt invF (b - a)⁻¹ (s ∩ Set.Ioc a b) y := by
    intro y _
    exact (((hasDerivAt_id y).const_mul (b - a)⁻¹).add_const
      (-a * (b - a)⁻¹)).hasDerivWithinAt.congr_deriv (by ring)
  have hinv_inj : Set.InjOn invF (s ∩ Set.Ioc a b) := by
    intro x _ y _ hxy
    have h1 : (b - a)⁻¹ * x = (b - a)⁻¹ * y := by
      dsimp [invF] at hxy
      linarith
    exact mul_left_cancel₀ (inv_ne_zero (ne_of_gt hba)) h1
  have hvol := lintegral_image_eq_lintegral_abs_deriv_mul hinv_meas hinv_deriv hinv_inj
    (fun _ ↦ (1 : ENNReal))
  simp only [mul_one, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, Set.univ_inter, one_mul] at hvol
  rw [hvol, abs_of_pos (inv_pos.mpr hba), ENNReal.ofReal_inv_of_pos hba]

/-- Mean of Equation (2) (`uniformSample a b`) under `Uniform(0, 1)`. -/
theorem integral_uniformSample {a b : ℝ} (hab : a < b) :
    ∫ u, uniformSample a b u ∂uniformMeasure 0 1 = (a + b) / 2 := by
  have hmap := map_uniformSample_uniformMeasure hab
  have h1 : ∫ y, y ∂uniformMeasure a b = (a + b) / 2 := integral_id_uniformMeasure hab
  rw [← hmap] at h1
  have h2 := integral_map (μ := uniformMeasure 0 1)
    (measurable_uniformSample a b).aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun y : ℝ ↦ y) _)
  exact h2.symm.trans h1

/-- Variance of Equation (2) (`uniformSample a b`) under `Uniform(0, 1)`. -/
theorem variance_uniformSample {a b : ℝ} (hab : a < b) :
    variance (uniformSample a b) (uniformMeasure 0 1) = (b - a) ^ 2 / 12 := by
  have hmap := map_uniformSample_uniformMeasure hab
  have h1 : variance id (uniformMeasure a b) = (b - a) ^ 2 / 12 := variance_id_uniformMeasure hab
  rw [← hmap, variance_id_map (measurable_uniformSample a b).aemeasurable] at h1
  exact h1

/-! ### Equation (3): Box–Muller Transform -/

/-- `boxMullerPair` is measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_boxMullerPair : Measurable (fun p : ℝ × ℝ ↦ boxMullerPair p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ boxMullerPair p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (Real.sqrt (-2 * Real.log p.1) * Real.cos (2 * Real.pi * p.2),
         Real.sqrt (-2 * Real.log p.1) * Real.sin (2 * Real.pi * p.2)) := by
    ext p
    · exact boxMullerPair_fst p.1 p.2
    · exact boxMullerPair_snd p.1 p.2
  rw [h]
  fun_prop

/-- `boxMullerSin μ σ` is measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_boxMullerSin (μ σ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ boxMullerSin μ σ p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ boxMullerSin μ σ p.1 p.2) =
      fun p : ℝ × ℝ ↦ μ + σ * (boxMullerPair p.1 p.2).2 := by
    ext p
    exact boxMullerSin_eq_affine_snd μ σ p.1 p.2
  rw [h]
  fun_prop

private lemma uniformMeasure_zero_one_eq_restrict :
    uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul]
  simp

private lemma gaussianPDF_prod_zero_one (x y : ℝ) :
    gaussianPDF 0 1 x * gaussianPDF 0 1 y =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
        rw [← mul_inv, Real.mul_self_sqrt hpi, ← Real.exp_add]
        congr 2
        ring

private lemma boxMuller_angle_change (g : ℝ → ENNReal)
    (hg_per : ∀ θ, g (θ - 2 * Real.pi) = g θ) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (2 * Real.pi)⁻¹ * g θ =
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, g (2 * Real.pi * u) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsplit : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume]
      Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi := by
    have hdiff : Set.Ioo (-Real.pi) Real.pi \ (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) ⊆
        {(0 : ℝ)} := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and, not_lt] at hx
      simp only [Set.mem_singleton_iff]
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · linarith [hx.2.1 hx.1.1]
      · rfl
      · linarith [hx.2.2 hgt, hx.1.2]
    have hsub : Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, lt_trans h2 hpi⟩
      · exact ⟨lt_trans (neg_lt_zero.mpr hpi) h1, h2⟩
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · exact measure_mono_null hdiff (by simp)
    · rw [Set.sdiff_eq_empty.mpr hsub]; simp
  have hdisj1 : Disjoint (Set.Ioo (-Real.pi) 0) (Set.Ioo 0 Real.pi) :=
    Set.disjoint_left.mpr fun x (h1 : x ∈ Set.Ioo (-Real.pi) 0) (h2 : x ∈ Set.Ioo 0 Real.pi) ↦
      not_lt.mpr (le_of_lt h1.2) h2.1
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj1]
  have hpos : ∫⁻ θ in Set.Ioo 0 Real.pi, ENNReal.ofReal (2 * Real.pi)⁻¹ * g θ =
      ∫⁻ u in Set.Ioo (0 : ℝ) (1 / 2), g (2 * Real.pi * u) := by
    let f₁ : ℝ → ℝ := fun u ↦ 2 * Real.pi * u
    have himg : f₁ '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo 0 Real.pi := by
      ext θ
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨mul_pos h2pi hu0, by linarith [mul_lt_mul_of_pos_left hu1 h2pi]⟩
      · rintro ⟨hθ0, hθ1⟩
        refine ⟨θ / (2 * Real.pi), ⟨div_pos hθ0 h2pi, ?_⟩, ?_⟩
        · rw [div_lt_div_iff₀ h2pi (by norm_num : (0 : ℝ) < 2)]; linarith
        · dsimp [f₁]; field_simp
    have hderiv₁ : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivWithinAt f₁ (2 * Real.pi) (Set.Ioo 0 (1 / 2)) u := by
      intro u _
      exact ((hasDerivAt_id u).const_mul (2 * Real.pi)).hasDerivWithinAt.congr_deriv (by ring)
    have hinj₁ : Set.InjOn f₁ (Set.Ioo 0 (1 / 2)) :=
      (mul_right_injective₀ (ne_of_gt h2pi)).injOn
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv₁ hinj₁]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [abs_of_pos h2pi, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt h2pi),
      mul_inv_cancel₀ (ne_of_gt h2pi), ENNReal.ofReal_one, one_mul]
  have hneg : ∫⁻ θ in Set.Ioo (-Real.pi) 0, ENNReal.ofReal (2 * Real.pi)⁻¹ * g θ =
      ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 1, g (2 * Real.pi * u) := by
    let f₂ : ℝ → ℝ := fun u ↦ 2 * Real.pi * u - 2 * Real.pi
    have himg : f₂ '' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo (-Real.pi) 0 := by
      ext θ
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨by linarith [mul_lt_mul_of_pos_left hu0 h2pi],
          by linarith [mul_lt_mul_of_pos_left hu1 h2pi]⟩
      · rintro ⟨hθ0, hθ1⟩
        refine ⟨(θ + 2 * Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
        · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2pi]; linarith
        · rw [div_lt_one h2pi]; linarith
        · dsimp [f₂]; field_simp; ring
    have hderiv₂ : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1,
        HasDerivWithinAt f₂ (2 * Real.pi) (Set.Ioo (1 / 2) 1) u := by
      intro u _
      exact (((hasDerivAt_id u).const_mul (2 * Real.pi)).sub_const
        (2 * Real.pi)).hasDerivWithinAt.congr_deriv (by ring)
    have hinj₂ : Set.InjOn f₂ (Set.Ioo (1 / 2) 1) := by
      intro x _ y _ hxy
      have : 2 * Real.pi * x = 2 * Real.pi * y := by dsimp [f₂] at hxy; linarith
      exact mul_left_cancel₀ (ne_of_gt h2pi) this
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv₂ hinj₂]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [abs_of_pos h2pi, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt h2pi),
      mul_inv_cancel₀ (ne_of_gt h2pi), ENNReal.ofReal_one, one_mul]
    exact hg_per (2 * Real.pi * u)
  have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun x (h1 : x ∈ Set.Ioo (0 : ℝ) (1 / 2))
      (h2 : x ∈ Set.Ioo (1 / 2 : ℝ) 1) ↦ not_lt.mpr (le_of_lt h1.2) h2.1
  rw [hpos, hneg, add_comm, ← lintegral_union measurableSet_Ioo hdisj2]
  have hsplitU : Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := by
    have h1 : Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro x hx
      rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, le_of_lt h1⟩
    have h2 : Set.Ioc (0 : ℝ) 1 \ (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1) ⊆
        ({1 / 2, 1} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, not_or, not_and,
        not_lt] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases lt_trichotomy x (1 / 2 : ℝ) with hlt | heq | hgt
      · exact absurd hlt (not_lt.mpr (hx.2.1 hx.1.1))
      · exact Or.inl heq
      · exact Or.inr (le_antisymm hx.1.2 (hx.2.2 hgt))
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr h1]; simp
    · exact measure_mono_null h2 ((Set.toFinite _).measure_zero volume)
  exact setLIntegral_congr hsplitU

private lemma boxMuller_radial_change (h : ℝ → ENNReal) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) * h r =
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, h (Real.sqrt (-2 * Real.log u)) := by
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / 2)
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩
      have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
      have hpos : 0 < -2 * Real.log u := by linarith
      refine ⟨Real.sqrt (-2 * Real.log u), Real.sqrt_pos.mpr hpos, ?_⟩
      dsimp [φ]
      rw [Real.sq_sqrt (le_of_lt hpos)]
      have harg : -(-2 * Real.log u) / 2 = Real.log u := by ring
      rw [harg, Real.exp_log hu0]
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : -r₁ ^ 2 / 2 = -r₂ ^ 2 / 2 := Real.exp_injective heq
    have h2 : r₁ ^ 2 = r₂ ^ 2 := by linarith [h1]
    nlinarith [h2, Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]
  have hφ_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (-r * Real.exp (-r ^ 2 / 2)) (Set.Ioi 0) r := by
    intro r _
    have hpow : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-r) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
      simpa [pow_one, neg_div] using (h1.neg.div_const (2 : ℝ)).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp _ |>.comp r hpow).hasDerivWithinAt.congr_deriv (by ring)
  have hIoo : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := Ioo_ae_eq_Ioc
  rw [← setLIntegral_congr hIoo, ← hφ_img,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hrexp : 0 ≤ r * Real.exp (-r ^ 2 / 2) := by positivity
  have habs : |-r * Real.exp (-r ^ 2 / 2)| = r * Real.exp (-r ^ 2 / 2) := by
    rw [neg_mul, abs_neg, abs_of_nonneg hrexp]
  have hsqrt : Real.sqrt (-2 * Real.log (φ r)) = r := by
    dsimp [φ]
    rw [Real.log_exp]
    have harg : -2 * (-r ^ 2 / 2) = r ^ 2 := by ring
    rw [harg, Real.sqrt_sq (le_of_lt hr0)]
  rw [habs, hsqrt]

/-- Full 2D Box–Muller theorem (`main.tex:319-321`, Box & Muller 1958): under independent
`u₁, u₂ ~ Uniform(0, 1)`, `boxMullerPair u₁ u₂` has exact standard bivariate normal law
`(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem boxMullerPair_law :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
      (fun p : ℝ × ℝ ↦ boxMullerPair p.1 p.2) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  ext s hs
  rw [Measure.map_apply measurable_boxMullerPair hs]
  have hindMeas : Measurable (s.indicator (1 : ℝ × ℝ → ENNReal)) :=
    measurable_const.indicator hs
  have hLHS : ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
      ((fun p : ℝ × ℝ ↦ boxMullerPair p.1 p.2) ⁻¹' s) =
      ∫⁻ u₁ in Set.Ioc (0 : ℝ) 1, ∫⁻ u₂ in Set.Ioc (0 : ℝ) 1,
        s.indicator (1 : ℝ × ℝ → ENNReal) (boxMullerPair u₁ u₂) := by
    have hind : (fun p : ℝ × ℝ ↦ ((fun q : ℝ × ℝ ↦ boxMullerPair q.1 q.2) ⁻¹' s).indicator
        (1 : ℝ × ℝ → ENNReal) p) =
        fun p ↦ s.indicator (1 : ℝ × ℝ → ENNReal) (boxMullerPair p.1 p.2) := by
      ext p
      by_cases hp : boxMullerPair p.1 p.2 ∈ s <;> simp [hp]
    rw [← lintegral_indicator_one (hs.preimage measurable_boxMullerPair), hind,
      uniformMeasure_zero_one_eq_restrict, Measure.prod_restrict]
    exact setLIntegral_prod (f := fun p : ℝ × ℝ ↦
        s.indicator (1 : ℝ × ℝ → ENNReal) (boxMullerPair p.1 p.2))
      (hindMeas.comp measurable_boxMullerPair).aemeasurable
  have hRHS : ((gaussianReal 0 1).prod (gaussianReal 0 1)) s =
      ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) *
          s.indicator (1 : ℝ × ℝ → ENNReal) p := by
    have hdens : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [← lintegral_indicator_one hs,
      lintegral_prod (f := fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ → ENNReal) p)
        hindMeas.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y, s.indicator (1 : ℝ × ℝ → ENNReal) (x, y) ∂gaussianReal 0 1 =
          ∫⁻ y, gaussianPDF 0 1 y * s.indicator (1 : ℝ × ℝ → ENNReal) (x, y) := by
      intro x
      rw [hdens]
      have hmy : Measurable fun y : ℝ ↦ s.indicator (1 : ℝ × ℝ → ENNReal) (x, y) :=
        hindMeas.comp (measurable_const.prodMk measurable_id)
      exact lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) hmy
    simp_rw [hinner]
    rw [hdens, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (Measurable.lintegral_prod_right
        ((measurable_gaussianPDF 0 1).comp measurable_snd |>.mul hindMeas))]
    have hpush : ∀ x : ℝ, (gaussianPDF 0 1 * fun x' ↦
        ∫⁻ y, gaussianPDF 0 1 y * s.indicator (1 : ℝ × ℝ → ENNReal) (x', y)) x =
        ∫⁻ y, ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)) *
          s.indicator (1 : ℝ × ℝ → ENNReal) (x, y) := by
      intro x
      dsimp only [Pi.mul_apply]
      have hmeas_y : Measurable fun y : ℝ ↦
          gaussianPDF 0 1 y * s.indicator (1 : ℝ × ℝ → ENNReal) (x, y) :=
        (measurable_gaussianPDF 0 1).mul (hindMeas.comp (measurable_const.prodMk measurable_id))
      rw [← lintegral_const_mul (gaussianPDF 0 1 x) hmeas_y]
      refine lintegral_congr fun y ↦ ?_
      rw [← mul_assoc, gaussianPDF_prod_zero_one]
    rw [lintegral_congr hpush, Measure.volume_eq_prod]
    exact (lintegral_prod (f := fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) *
          s.indicator (1 : ℝ × ℝ → ENNReal) p)
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul hindMeas).aemeasurable).symm
  rw [hLHS, hRHS, ← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod]
  rw [setLIntegral_prod (f := fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 •
        (ENNReal.ofReal ((2 * Real.pi)⁻¹ *
          Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2)) *
          s.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm p))) (by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 :=
      ENNReal.measurable_ofReal.comp measurable_fst
    have h2 : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((2 * Real.pi)⁻¹ *
          Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have : Continuous polarCoord.symm := continuous_polarCoord_symm
      fun_prop
    have h3 : Measurable fun p : ℝ × ℝ ↦
        s.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm p) :=
      hindMeas.comp continuous_polarCoord_symm.measurable
    exact (h1.mul (h2.mul h3)).aemeasurable)]
  have hpolar : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r •
          (ENNReal.ofReal ((2 * Real.pi)⁻¹ *
            Real.exp (-((polarCoord.symm (r, θ)).1 ^ 2 +
              (polarCoord.symm (r, θ)).2 ^ 2) / 2)) *
            s.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm (r, θ))) =
        ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) *
          ∫⁻ u₂ in Set.Ioc (0 : ℝ) 1,
            s.indicator (1 : ℝ × ℝ → ENNReal)
              (r * Real.cos (2 * Real.pi * u₂), r * Real.sin (2 * Real.pi * u₂)) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have hrew : ∀ θ : ℝ,
        ENNReal.ofReal r •
          (ENNReal.ofReal ((2 * Real.pi)⁻¹ *
            Real.exp (-((polarCoord.symm (r, θ)).1 ^ 2 +
              (polarCoord.symm (r, θ)).2 ^ 2) / 2)) *
            s.indicator (1 : ℝ × ℝ → ENNReal) (polarCoord.symm (r, θ))) =
          ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) *
            (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              s.indicator (1 : ℝ × ℝ → ENNReal) (r * Real.cos θ, r * Real.sin θ)) := by
      intro θ
      have hsymm : polarCoord.symm (r, θ) = (r * Real.cos θ, r * Real.sin θ) := rfl
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsymm, hsq, smul_eq_mul, ← mul_assoc, ← mul_assoc]
      congr 1
      have hnonneg2 : 0 ≤ r * Real.exp (-r ^ 2 / 2) := by positivity
      rw [← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul hnonneg2]
      congr 1
      ring
    simp_rw [hrew]
    have hmeas_θ : Measurable fun θ : ℝ ↦
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          s.indicator (1 : ℝ × ℝ → ENNReal) (r * Real.cos θ, r * Real.sin θ) :=
      measurable_const.mul (hindMeas.comp
        ((measurable_const.mul Real.continuous_cos.measurable).prodMk
          (measurable_const.mul Real.continuous_sin.measurable)))
    rw [lintegral_const_mul (ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2))) hmeas_θ]
    congr 1
    exact boxMuller_angle_change
      (fun θ ↦ s.indicator (1 : ℝ × ℝ → ENNReal) (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ by simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi])
  rw [setLIntegral_congr_fun measurableSet_Ioi hpolar, boxMuller_radial_change]
  refine setLIntegral_congr_fun measurableSet_Ioc fun u₁ _ ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioc fun u₂ _ ↦ ?_
  have hp : boxMullerPair u₁ u₂ =
      (Real.sqrt (-2 * Real.log u₁) * Real.cos (2 * Real.pi * u₂),
       Real.sqrt (-2 * Real.log u₁) * Real.sin (2 * Real.pi * u₂)) :=
    Prod.ext (boxMullerPair_fst u₁ u₂) (boxMullerPair_snd u₁ u₂)
  rw [hp]

/-- Equation (3) (`main.tex:319-321`): for any `μ, σ : ℝ`, the Box–Muller normal sampler
`N(μ, σ) = μ + σ √(-2 ln u₁) sin(2π u₂)` driven by independent `u₁, u₂ ~ Uniform(0, 1)` has
exact law `ProbabilityTheory.gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem boxMullerSin_law (μ σ : ℝ) :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
      (fun p : ℝ × ℝ ↦ boxMullerSin μ σ p.1 p.2) =
      gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  have hcomp : (fun p : ℝ × ℝ ↦ boxMullerSin μ σ p.1 p.2) =
      (fun z : ℝ ↦ μ + z) ∘ (fun z : ℝ ↦ σ * z) ∘ Prod.snd ∘
        (fun p : ℝ × ℝ ↦ boxMullerPair p.1 p.2) := by
    ext p
    simp [Function.comp, boxMullerSin_eq_affine_snd]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map measurable_snd measurable_boxMullerPair,
    boxMullerPair_law, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp

/-- Exact expectation of `boxMullerSin μ σ` under independent `Uniform(0, 1)` draws. -/
theorem integral_boxMullerSin (μ σ : ℝ) :
    ∫ p, boxMullerSin μ σ p.1 p.2 ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)) = μ := by
  have h := boxMullerSin_law μ σ
  have hm : ∫ x, x ∂gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) = μ :=
    integral_id_gaussianReal
  rw [← h] at hm
  have h2 := integral_map (μ := (uniformMeasure 0 1).prod (uniformMeasure 0 1))
    (measurable_boxMullerSin μ σ).aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
  exact h2.symm.trans hm

/-- Exact variance of `boxMullerSin μ σ` under independent `Uniform(0, 1)` draws. -/
theorem variance_boxMullerSin (μ σ : ℝ) :
    variance (fun p : ℝ × ℝ ↦ boxMullerSin μ σ p.1 p.2)
      ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) = σ ^ 2 := by
  have h := boxMullerSin_law μ σ
  have hv : variance id (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) = σ ^ 2 := by
    rw [variance_id_gaussianReal]
    rfl
  rw [← h, variance_id_map (measurable_boxMullerSin μ σ).aemeasurable] at hv
  exact hv

/-! ### Algorithm 1 (`algo:basicGen`) Invariants -/

private lemma basicGenAux_length_le (card : ℕ) (sp₁ sp₂ : ℝ) (genPnt : ℕ → ℕ → ℝ × ℝ)
    (uW uH : ℕ → ℝ) :
    ∀ fuel i step acc, acc.length ≤ i → i ≤ card →
      (basicGenAux card sp₁ sp₂ genPnt uW uH fuel i step acc).length ≤ card
  | 0, _, _, acc, hlen, hi => by
      simp only [basicGenAux_zero, List.length_reverse]
      exact le_trans hlen hi
  | fuel + 1, i, step, acc, hlen, hi => by
      by_cases hlt : i < card
      · by_cases hp : genPnt i step ∈ unitSquareSet
        · rw [basicGenAux_succ_accept hlt hp]
          exact basicGenAux_length_le card sp₁ sp₂ genPnt uW uH fuel (i + 1) (step + 1) _
            (by simpa using Nat.succ_le_succ hlen) (Nat.succ_le_of_lt hlt)
        · rw [basicGenAux_succ_reject hlt hp]
          exact basicGenAux_length_le card sp₁ sp₂ genPnt uW uH fuel i (step + 1) acc hlen hi
      · rw [basicGenAux_succ_done (not_lt.mp hlt)]
        simp only [List.length_reverse]
        exact le_trans hlen hi

/-- Algorithm 1 (`algo:basicGen`, `main.tex:328-345`) never outputs more than `card` boxes. -/
theorem basicGen_length_le (card fuel : ℕ) (sp₁ sp₂ : ℝ) (genPnt : ℕ → ℕ → ℝ × ℝ)
    (uW uH : ℕ → ℝ) :
    (basicGen card fuel sp₁ sp₂ genPnt uW uH).length ≤ card := by
  rw [basicGen_eq_aux]
  exact basicGenAux_length_le card sp₁ sp₂ genPnt uW uH fuel 0 0 [] (le_refl 0) (Nat.zero_le card)

private lemma basicGenAux_length_eq_of_all_mem (card : ℕ) (sp₁ sp₂ : ℝ)
    (genPnt : ℕ → ℕ → ℝ × ℝ) (uW uH : ℕ → ℝ)
    (hmem : ∀ i step, genPnt i step ∈ unitSquareSet) :
    ∀ fuel i step acc, acc.length = i → i ≤ card → card - i ≤ fuel →
      (basicGenAux card sp₁ sp₂ genPnt uW uH fuel i step acc).length = card
  | 0, i, _, acc, hlen, hi, hfuel => by
      have heq : i = card := by omega
      simp [basicGenAux_zero, hlen, heq]
  | fuel + 1, i, step, acc, hlen, hi, hfuel => by
      by_cases hlt : i < card
      · rw [basicGenAux_succ_accept hlt (hmem i step)]
        exact basicGenAux_length_eq_of_all_mem card sp₁ sp₂ genPnt uW uH hmem fuel (i + 1)
          (step + 1) _ (by simp [hlen]) (Nat.succ_le_of_lt hlt) (by omega)
      · rw [basicGenAux_succ_done (not_lt.mp hlt)]
        have heq : i = card := by omega
        simp [hlen, heq]

/-- When every generated point lies in `[0, 1]^2` (as in Uniform, Sierpinski, and Bit),
Algorithm 1 (`algo:basicGen`, `main.tex:328-345`) outputs exactly `card` boxes in `card` draws. -/
theorem basicGen_length_eq_of_all_mem (card fuel : ℕ) (sp₁ sp₂ : ℝ)
    (genPnt : ℕ → ℕ → ℝ × ℝ) (uW uH : ℕ → ℝ)
    (hmem : ∀ i step, genPnt i step ∈ unitSquareSet) (hfuel : card ≤ fuel) :
    (basicGen card fuel sp₁ sp₂ genPnt uW uH).length = card := by
  rw [basicGen_eq_aux]
  exact basicGenAux_length_eq_of_all_mem card sp₁ sp₂ genPnt uW uH hmem fuel 0 0 [] rfl
    (Nat.zero_le card) (by simpa using hfuel)

private lemma basicGenAux_mem_spec (card : ℕ) (sp₁ sp₂ : ℝ) (genPnt : ℕ → ℕ → ℝ × ℝ)
    (uW uH : ℕ → ℝ) (P : Box2D → Prop)
    (hstep : ∀ i step, genPnt i step ∈ unitSquareSet →
      P (Box2D.ofCenter (genPnt i step).1 (genPnt i step).2
        (uniformSample 0 sp₁ (uW step)) (uniformSample 0 sp₂ (uH step)))) :
    ∀ fuel i step acc, (∀ b ∈ acc, P b) →
      ∀ b ∈ basicGenAux card sp₁ sp₂ genPnt uW uH fuel i step acc, P b
  | 0, _, _, acc, hacc, b, hb => by
      simp only [basicGenAux_zero, List.mem_reverse] at hb
      exact hacc b hb
  | fuel + 1, i, step, acc, hacc, b, hb => by
      by_cases hlt : i < card
      · by_cases hp : genPnt i step ∈ unitSquareSet
        · rw [basicGenAux_succ_accept hlt hp] at hb
          refine basicGenAux_mem_spec card sp₁ sp₂ genPnt uW uH P hstep fuel (i + 1) (step + 1) _
            (fun b' hb' ↦ ?_) b hb
          rcases List.mem_cons.mp hb' with rfl | hb''
          · exact hstep i step hp
          · exact hacc b' hb''
        · rw [basicGenAux_succ_reject hlt hp] at hb
          exact basicGenAux_mem_spec card sp₁ sp₂ genPnt uW uH P hstep fuel i (step + 1) acc
            hacc b hb
      · rw [basicGenAux_succ_done (not_lt.mp hlt)] at hb
        simp only [List.mem_reverse] at hb
        exact hacc b hb

/-- Every box emitted by Algorithm 1 (`algo:basicGen`, `main.tex:336-339`) has its center inside
the reference space `unitSquareSet`. -/
theorem basicGen_center_mem_unitSquareSet (card fuel : ℕ) (sp₁ sp₂ : ℝ)
    (genPnt : ℕ → ℕ → ℝ × ℝ) (uW uH : ℕ → ℝ) {b : Box2D}
    (hb : b ∈ basicGen card fuel sp₁ sp₂ genPnt uW uH) :
    b.center ∈ unitSquareSet := by
  rw [basicGen_eq_aux] at hb
  exact basicGenAux_mem_spec card sp₁ sp₂ genPnt uW uH (fun box ↦ box.center ∈ unitSquareSet)
    (fun i step hp ↦ by simpa [Box2D.center_ofCenter] using hp)
    fuel 0 0 [] (fun _ h ↦ absurd h (List.not_mem_nil)) b hb

/-- When `0 < sp₁`, `0 < sp₂`, and dimension draws lie in `[0, 1)`, every box emitted by
Algorithm 1 (`algo:basicGen`, `main.tex:337-339`) has width in `[0, sp₁)` and height in
`[0, sp₂)`. -/
theorem basicGen_dims_mem_Ico (card fuel : ℕ) {sp₁ sp₂ : ℝ} (hsp₁ : 0 < sp₁) (hsp₂ : 0 < sp₂)
    (genPnt : ℕ → ℕ → ℝ × ℝ) (uW uH : ℕ → ℝ)
    (huW : ∀ t, uW t ∈ Set.Ico (0 : ℝ) 1) (huH : ∀ t, uH t ∈ Set.Ico (0 : ℝ) 1)
    {b : Box2D} (hb : b ∈ basicGen card fuel sp₁ sp₂ genPnt uW uH) :
    b.w ∈ Set.Ico 0 sp₁ ∧ b.h ∈ Set.Ico 0 sp₂ := by
  rw [basicGen_eq_aux] at hb
  exact basicGenAux_mem_spec card sp₁ sp₂ genPnt uW uH
    (fun box ↦ box.w ∈ Set.Ico 0 sp₁ ∧ box.h ∈ Set.Ico 0 sp₂)
    (fun _ step _ ↦ by
      simp only [Box2D.ofCenter_w, Box2D.ofCenter_h]
      exact ⟨uniformSample_mem_Ico hsp₁ (huW step).1 (huW step).2,
        uniformSample_mem_Ico hsp₂ (huH step).1 (huH step).2⟩)
    fuel 0 0 [] (fun _ h ↦ absurd h (List.not_mem_nil)) b hb

/-! ### Section 2.1: Uniform Point Generator (`GenPNT_uni`) -/

/-- The Uniform point generator `GenPNT_uni() = (U(0, 1), U(0, 1))` (Section 2.1, Equation (4),
`main.tex:349-355`). -/
def genPntUniform (u₁ u₂ : ℝ) : ℝ × ℝ :=
  (uniformSample 0 1 u₁, uniformSample 0 1 u₂)

/-- Every point generated by `genPntUniform` from draws in `[0, 1]` lies inside `[0, 1]^2`. -/
theorem genPntUniform_mem_unitSquareSet {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    genPntUniform u₁ u₂ ∈ unitSquareSet := by
  rw [mem_unitSquareSet_iff]
  simpa [genPntUniform] using ⟨hu₁.1, hu₁.2, hu₂.1, hu₂.2⟩

/-- Pushing `(Uniform(0, 1)) × (Uniform(0, 1))` forward through `genPntUniform` yields the
uniform product measure on `[0, 1]^2` (`main.tex:350-355`). -/
theorem genPntUniform_law :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
      (fun p : ℝ × ℝ ↦ genPntUniform p.1 p.2) =
      (uniformMeasure 0 1).prod (uniformMeasure 0 1) := by
  have hid : (fun p : ℝ × ℝ ↦ genPntUniform p.1 p.2) = id := by
    ext p <;> simp [genPntUniform]
  rw [hid, Measure.map_id]

/-- Algorithm 1 driven by `genPntUniform` accepts 100% of draws and emits exactly `card` boxes
in `card` steps (`main.tex:349-355`). -/
theorem basicGen_uniform_length (card : ℕ) (sp₁ sp₂ : ℝ) (u₁ u₂ uW uH : ℕ → ℝ)
    (hu₁ : ∀ t, u₁ t ∈ Set.Icc (0 : ℝ) 1) (hu₂ : ∀ t, u₂ t ∈ Set.Icc (0 : ℝ) 1) :
    (basicGen card card sp₁ sp₂ (fun _ t ↦ genPntUniform (u₁ t) (u₂ t)) uW uH).length = card :=
  basicGen_length_eq_of_all_mem card card sp₁ sp₂ _ uW uH
    (fun _ t ↦ genPntUniform_mem_unitSquareSet (hu₁ t) (hu₂ t)) (le_refl card)

end Papers.arxiv_2107_08297
