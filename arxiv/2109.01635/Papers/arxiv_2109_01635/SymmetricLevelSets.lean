module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.Defs
public import Papers.arxiv_2109_01635.SphereConcentration

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Symmetric Norm Level Sets, Concentration, and Reconstruction

This module establishes the geometric and combinatorial core of Section 4 and Appendix B of
Braverman–Wei–Zhou (`arXiv:2109.01635`):
- Spherical max-coordinate concentration on `S^{k-1}` (`sphere_max_coord_prob_gt_half`);
- Key symmetric norm scaling bound in terms of `mmc(ℓ)` (`norm_prefixOnesVec_ratio_le`);
- Level-set and level-vector algebra (`levelVectorOfCounts_eq_sum_buckets`,
  `norm_levelBucketOfCounts`, `norm_levelVectorOfCounts_mono`, `norm_levelVector_sandwich`);
- Unlabelled contributing-level removal lemma (`main.tex:954-957`,
  `norm_levelVector_contributing_sandwich`);
- Lemma `lem:contribute:num` (`main.tex:968-973`, `contributing_level_count_ge`);
- Lemma `lem:contribute:weight` (`main.tex:975-980`, `contributing_level_weight_ge`);
- Lemma `lem:reconstruction` (`main.tex:959-966`, `levelVector_reconstruction`).
-/

public section

namespace Papers.arxiv_2109_01635

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

/-! ### Spherical max-coordinate concentration and key `mmc` scaling lemma -/

theorem two_lt_log_nine_mul {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) < Real.log (9 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < 9 * (k : ℝ) := by positivity
  rw [Real.lt_log_iff_exp_lt hk_pos]
  have he1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [Real.exp_pos 1]

private theorem exp_one_eighth_div_sqrt_two_le :
    Real.exp (1 / 8 : ℝ) / Real.sqrt 2 ≤ (9 / 10 : ℝ) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ hs2]
  have he1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow_l : (Real.exp (1 / 8 : ℝ)) ^ 8 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow_r : ((9 / 10 : ℝ) * Real.sqrt 2) ^ 8 = (81 / 50 : ℝ) ^ 4 := by
    have hsq : ((9 / 10 : ℝ) * Real.sqrt 2) ^ 2 = 81 / 50 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc
      ((9 / 10 : ℝ) * Real.sqrt 2) ^ 8 = (((9 / 10 : ℝ) * Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = (81 / 50 : ℝ) ^ 4 := by rw [hsq]
  have h8 : (Real.exp (1 / 8 : ℝ)) ^ 8 ≤ ((9 / 10 : ℝ) * Real.sqrt 2) ^ 8 := by
    rw [hpow_l, hpow_r]
    linarith [show (2.72 : ℝ) ≤ (81 / 50 : ℝ) ^ 4 by norm_num]
  exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by positivity) (by norm_num : 8 ≠ 0)).mp h8

private theorem integral_exp_neg_half_sq_gaussianReal :
    ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) ∂(gaussianReal 0 1) = (Real.sqrt 2)⁻¹ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hpdf_meas : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have hpdf_lt : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt]
  have hfun : (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal • Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 * x ^ 2) := by
    ext x
    simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian (1 : ℝ)]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [div_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
  field_simp [(Real.sqrt_pos.mpr hpi).ne']

private theorem gaussianReal_abs_tail_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} ≤ 2 * Real.exp (-(t ^ 2) / 2) := by
  have hsub : {x : ℝ | t ≤ |x|} ⊆ {x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x} := by
    intro x hx
    rcases le_or_gt 0 x with h0 | h0
    · left; simpa [abs_of_nonneg h0] using hx
    · right; simpa [abs_of_neg h0] using hx
  have hpos_tail : (gaussianReal 0 1).real {x : ℝ | t ≤ x} ≤ Real.exp (-(t ^ 2) / 2) := by
    have h1 := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) t ht
      (integrable_exp_mul_gaussianReal t)
    rw [mgf_id_gaussianReal] at h1
    simp only [id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h1
    have hsimp : Real.exp (-t * t) * Real.exp (t ^ 2 / 2) = Real.exp (-(t ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hneg_tail : (gaussianReal 0 1).real {x : ℝ | t ≤ -x} ≤ Real.exp (-(t ^ 2) / 2) := by
    have hint : Integrable (fun x : ℝ ↦ Real.exp (t * (-x))) (gaussianReal 0 1) := by
      have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-t)
      convert h using 1
      ext x; ring_nf
    have h1 := measure_ge_le_exp_mul_mgf (X := fun x : ℝ ↦ -x) (μ := gaussianReal 0 1) t ht hint
    have hmgf : mgf (fun x : ℝ ↦ -x) (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := by
      have heq : mgf (fun x : ℝ ↦ -x) (gaussianReal 0 1) t =
          mgf id (gaussianReal 0 1) (-t) := by
        simp only [mgf, id_eq]
        congr 1; ext x; ring_nf
      rw [heq, mgf_id_gaussianReal]
      simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, neg_sq]
    rw [hmgf] at h1
    have hsimp : Real.exp (-t * t) * Real.exp (t ^ 2 / 2) = Real.exp (-(t ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  calc
    (gaussianReal 0 1).real {x : ℝ | t ≤ |x|}
        ≤ (gaussianReal 0 1).real ({x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x}) :=
          measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {x : ℝ | t ≤ x} + (gaussianReal 0 1).real {x : ℝ | t ≤ -x} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2) / 2) + Real.exp (-(t ^ 2) / 2) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(t ^ 2) / 2) := by ring

/-- **Spherical max-coordinate concentration**: on the Euclidean unit sphere `S^{k-1}` (`k ≥ 1`),
with probability strictly exceeding `1 / 2`, every coordinate satisfies
`|u_j| ≤ 6 * √(log(9 k) / k)`. -/
theorem sphere_max_coord_prob_gt_half {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) <
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
          ∀ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ≤
            6 * Real.sqrt (Real.log (9 * (k : ℝ)) / (k : ℝ))} := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := inferInstance
  set B : ℝ := 6 * Real.sqrt (Real.log (9 * (k : ℝ)) / (k : ℝ))
  by_cases hsmall : k ≤ 36
  · have hlog : (2 : ℝ) < Real.log (9 * (k : ℝ)) := two_lt_log_nine_mul hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_le : (k : ℝ) ≤ 36 := by exact_mod_cast hsmall
    have hdiv : (1 / 18 : ℝ) ≤ Real.log (9 * (k : ℝ)) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hB_ge1 : (1 : ℝ) ≤ B := by
      have hsq : (1 : ℝ) ≤ (6 * Real.sqrt (Real.log (9 * (k : ℝ)) / (k : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      nlinarith [show 0 ≤ B by positivity]
    have huniv : {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
        ∀ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ≤ B} = Set.univ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j
      have hnorm : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hcoord : |(u : EuclideanSpace ℝ (Fin k)) j| ≤ ‖(u : EuclideanSpace ℝ (Fin k))‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin k)) j
      linarith
    rw [huniv, uniformSphereMeasure_real_univ hk]
    norm_num
  · push Not at hsmall
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
      ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp⟩
    let P : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
    have : IsProbabilityMeasure P := inferInstance
    let φ : (Fin k → ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
      fun g ↦ TauCeti.sphereDirection e (WithLp.toLp 2 g)
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable
    have hφ_meas : Measurable φ :=
      (TauCeti.measurable_sphereDirection e).comp htoLp_meas
    have hmap : P.map φ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)) := by
      have hcomp : P.map φ =
          (P.map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))).map
            (TauCeti.sphereDirection e) := by
        rw [Measure.map_map (TauCeti.measurable_sphereDirection e) htoLp_meas]
        rfl
      rw [hcomp, ProbabilityTheory.map_pi_eq_stdGaussian,
        TauCeti.Probability.stdGaussian_map_sphereDirection e]
    let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
      {u | ∀ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ≤ B}
    have hS_meas : MeasurableSet S := by
      have hEq : S = ⋂ j : Fin k,
          {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
            |(u : EuclideanSpace ℝ (Fin k)) j| ≤ B} := by
        ext u; simp [S]
      rw [hEq]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hcont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          |(u : EuclideanSpace ℝ (Fin k)) j|) :=
        continuous_abs.comp ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
      exact (isClosed_le hcont continuous_const).measurableSet
    rw [← hmap, map_measureReal_apply hφ_meas hS_meas]
    set t : ℝ := 3 * Real.sqrt (Real.log (9 * (k : ℝ)))
    have hlog_gt2 : (2 : ℝ) < Real.log (9 * (k : ℝ)) := two_lt_log_nine_mul hk
    have ht_pos : 0 < t := by positivity
    let G : Set (Fin k → ℝ) :=
      {g | (∀ j : Fin k, |g j| ≤ t) ∧ (k : ℝ) / 4 ≤ ∑ j : Fin k, (g j) ^ 2}
    have hG_sub : G ⊆ φ ⁻¹' S := by
      intro g ⟨hmax, hsq⟩
      change ∀ j : Fin k, |(TauCeti.sphereDirection e (WithLp.toLp 2 g) :
        EuclideanSpace ℝ (Fin k)) j| ≤ B
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hnorm_sq : ‖WithLp.toLp 2 g‖ ^ 2 = ∑ j : Fin k, (g j) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
      have hnorm_ge : Real.sqrt (k : ℝ) / 2 ≤ ‖WithLp.toLp 2 g‖ := by
        have h1 : (Real.sqrt (k : ℝ) / 2) ^ 2 ≤ ‖WithLp.toLp 2 g‖ ^ 2 := by
          rw [div_pow, Real.sq_sqrt hk_pos.le, hnorm_sq]; norm_num; linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 g), Real.sqrt_nonneg (k : ℝ)]
      have hnorm_pos : 0 < ‖WithLp.toLp 2 g‖ :=
        lt_of_lt_of_le (by positivity) hnorm_ge
      have hdir := TauCeti.norm_smul_sphereDirection (e := e) (WithLp.toLp 2 g)
      intro j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ |v j|) hdir
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hnorm_pos] at hj
      have hle_j : ‖WithLp.toLp 2 g‖ *
          |(TauCeti.sphereDirection e (WithLp.toLp 2 g) : EuclideanSpace ℝ (Fin k)) j| ≤ t := by
        rw [hj]; exact hmax j
      have hB_eq : B = t / (Real.sqrt (k : ℝ) / 2) := by
        dsimp only [B, t]
        rw [Real.sqrt_div (by linarith)]
        field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
        ring
      rw [hB_eq, le_div_iff₀ (by positivity)]
      have hmul : (Real.sqrt (k : ℝ) / 2) *
          |(TauCeti.sphereDirection e (WithLp.toLp 2 g) : EuclideanSpace ℝ (Fin k)) j| ≤
          ‖WithLp.toLp 2 g‖ *
          |(TauCeti.sphereDirection e (WithLp.toLp 2 g) : EuclideanSpace ℝ (Fin k)) j| :=
        mul_le_mul_of_nonneg_right hnorm_ge (abs_nonneg _)
      linarith
    have hG_meas : MeasurableSet G := by
      have h1 : MeasurableSet {g : Fin k → ℝ | ∀ j : Fin k, |g j| ≤ t} := by
        have hEq : {g : Fin k → ℝ | ∀ j : Fin k, |g j| ≤ t} =
            ⋂ j : Fin k, {g : Fin k → ℝ | |g j| ≤ t} := by ext g; simp
        rw [hEq]
        exact MeasurableSet.iInter fun j ↦
          (isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const).measurableSet
      have h2 : MeasurableSet {g : Fin k → ℝ | (k : ℝ) / 4 ≤ ∑ j : Fin k, (g j) ^ 2} :=
        (isClosed_le continuous_const (by fun_prop)).measurableSet
      exact h1.inter h2
    have hbad1 : P.real (⋃ j : Fin k, {g : Fin k → ℝ | t ≤ |g j|}) ≤ (1 / 10 : ℝ) := by
      have hunion : P.real (⋃ j : Fin k, {g : Fin k → ℝ | t ≤ |g j|}) ≤
          ∑ j : Fin k, P.real {g : Fin k → ℝ | t ≤ |g j|} := by
        simpa [Finset.mem_univ] using
          measureReal_biUnion_finset_le (μ := P) Finset.univ (fun j ↦ {g : Fin k → ℝ | t ≤ |g j|})
      have heach : ∀ j : Fin k, P.real {g : Fin k → ℝ | t ≤ |g j|} ≤ 2 / (81 * (k : ℝ) ^ 2) := by
        intro j
        have hmp := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j
        have hset : {g : Fin k → ℝ | t ≤ |g j|} = (Function.eval j) ⁻¹' {x : ℝ | t ≤ |x|} := rfl
        rw [hset, hmp.measureReal_preimage
          (isClosed_le continuous_const continuous_abs).measurableSet.nullMeasurableSet]
        have htail := gaussianReal_abs_tail_le ht_pos.le
        have htsq : t ^ 2 / 2 = (9 / 2 : ℝ) * Real.log (9 * (k : ℝ)) := by
          dsimp only [t]
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          ring
        have hexp_le : Real.exp (-(t ^ 2) / 2) ≤ (9 * (k : ℝ))⁻¹ ^ 2 := by
          rw [neg_div, htsq]
          have hle_exp : -((9 / 2 : ℝ) * Real.log (9 * (k : ℝ))) ≤
              -2 * Real.log (9 * (k : ℝ)) := by linarith
          calc
            Real.exp (-((9 / 2 : ℝ) * Real.log (9 * (k : ℝ))))
                ≤ Real.exp (-2 * Real.log (9 * (k : ℝ))) := Real.exp_le_exp.mpr hle_exp
            _ = (Real.exp (Real.log (9 * (k : ℝ))))⁻¹ ^ 2 := by
                  rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
            _ = (9 * (k : ℝ))⁻¹ ^ 2 := by rw [Real.exp_log (by positivity)]
        calc
          (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} ≤ 2 * Real.exp (-(t ^ 2) / 2) := htail
          _ ≤ 2 * ((9 * (k : ℝ))⁻¹ ^ 2) := by linarith
          _ = 2 / (81 * (k : ℝ) ^ 2) := by ring
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc
        P.real (⋃ j : Fin k, {g : Fin k → ℝ | t ≤ |g j|})
            ≤ ∑ _j : Fin k, (2 / (81 * (k : ℝ) ^ 2)) :=
              hunion.trans (Finset.sum_le_sum fun j _ ↦ heach j)
        _ = (k : ℝ) * (2 / (81 * (k : ℝ) ^ 2)) := by simp [Finset.sum_const]
        _ = 2 / (81 * (k : ℝ)) := by field_simp [hk_pos.ne']
        _ ≤ 1 / 10 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hbad2 : P.real {g : Fin k → ℝ | ∑ j : Fin k, (g j) ^ 2 < (k : ℝ) / 4} ≤ (1 / 10 : ℝ) := by
      let F : (Fin k → ℝ) → ℝ := fun g ↦ ∏ j : Fin k, Real.exp (-((g j) ^ 2) / 2)
      have hF_eq : ∀ g, F g = Real.exp (-(∑ j : Fin k, (g j) ^ 2) / 2) := by
        intro g
        simp only [F, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
      have hF_nn : ∀ g, 0 ≤ F g := fun g ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
      have hF_le1 : ∀ g, F g ≤ 1 := fun g ↦ by
        rw [hF_eq g]
        exact Real.exp_le_one_iff.mpr (by
          have hnn : 0 ≤ ∑ j : Fin k, (g j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith)
      have hF_cont : Continuous F := by fun_prop
      have hF_int : Integrable F P :=
        Integrable.of_bound hF_cont.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun g ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn g)]; exact hF_le1 g)
      have hsub_F : {g : Fin k → ℝ | ∑ j : Fin k, (g j) ^ 2 < (k : ℝ) / 4} ⊆
          {g : Fin k → ℝ | Real.exp (-(k : ℝ) / 8) ≤ F g} := by
        intro g hg
        simp only [Set.mem_ofPred_eq] at hg ⊢
        rw [hF_eq g]
        exact Real.exp_le_exp.mpr (by linarith)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF_nn)
        hF_int (Real.exp (-(k : ℝ) / 8))
      have hint_val : ∫ g, F g ∂P = ((Real.sqrt 2)⁻¹) ^ k := by
        dsimp only [F, P]
        rw [MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun (_ : Fin k) (x : ℝ) ↦ Real.exp (-(x ^ 2) / 2))]
        simp [integral_exp_neg_half_sq_gaussianReal, Finset.prod_const]
      rw [hint_val] at hmarkov
      have hle_exp : P.real {g : Fin k → ℝ | Real.exp (-(k : ℝ) / 8) ≤ F g} ≤
          (Real.exp (1 / 8 : ℝ) / Real.sqrt 2) ^ k := by
        have hpos_e : 0 < Real.exp (-(k : ℝ) / 8) := Real.exp_pos _
        have h1 : P.real {g : Fin k → ℝ | Real.exp (-(k : ℝ) / 8) ≤ F g} ≤
            ((Real.sqrt 2)⁻¹) ^ k / Real.exp (-(k : ℝ) / 8) :=
          (le_div_iff₀' hpos_e).mpr hmarkov
        have h2 : ((Real.sqrt 2)⁻¹) ^ k / Real.exp (-(k : ℝ) / 8) =
            (Real.exp (1 / 8 : ℝ) / Real.sqrt 2) ^ k := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg,
            show (k : ℝ) / 8 = (k : ℝ) * (1 / 8 : ℝ) by ring, Real.exp_nat_mul,
            ← mul_pow, mul_comm, ← div_eq_mul_inv]
        linarith
      have hpow_le : (Real.exp (1 / 8 : ℝ) / Real.sqrt 2) ^ k ≤ (9 / 10 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) exp_one_eighth_div_sqrt_two_le k
      have h37 : (9 / 10 : ℝ) ^ k ≤ (9 / 10 : ℝ) ^ 37 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hnum : (9 / 10 : ℝ) ^ 37 ≤ 1 / 10 := by norm_num
      exact ((measureReal_mono hsub_F).trans hle_exp).trans ((hpow_le.trans h37).trans hnum)
    have hGc_sub : Gᶜ ⊆ (⋃ j : Fin k, {g : Fin k → ℝ | t ≤ |g j|}) ∪
        {g : Fin k → ℝ | ∑ j : Fin k, (g j) ^ 2 < (k : ℝ) / 4} := by
      intro g hg
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hg
      rcases hg with ⟨j, hj⟩ | hlt
      · left; exact Set.mem_iUnion.mpr ⟨j, hj.le⟩
      · right; exact hlt
    have hGc_le : P.real Gᶜ ≤ (1 / 5 : ℝ) := by
      calc
        P.real Gᶜ ≤ P.real ((⋃ j : Fin k, {g : Fin k → ℝ | t ≤ |g j|}) ∪
            {g : Fin k → ℝ | ∑ j : Fin k, (g j) ^ 2 < (k : ℝ) / 4}) := measureReal_mono hGc_sub
        _ ≤ P.real (⋃ j : Fin k, {g : Fin k → ℝ | t ≤ |g j|}) +
            P.real {g : Fin k → ℝ | ∑ j : Fin k, (g j) ^ 2 < (k : ℝ) / 4} :=
              measureReal_union_le _ _
        _ ≤ 1 / 10 + 1 / 10 := add_le_add hbad1 hbad2
        _ = 1 / 5 := by norm_num
    have hG_gt : (1 / 2 : ℝ) < P.real G := by
      have hcompl : P.real Gᶜ = 1 - P.real G := by
        simp only [Measure.real, prob_compl_eq_one_sub hG_meas,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith
    exact hG_gt.trans_le (measureReal_mono hG_sub)

/-- **Key Symmetric Norm Scaling Lemma**: for `1 ≤ k₁ ≤ k₂ ≤ n` and any symmetric norm `ℓ`,
`ℓ(1_{k₁}) * √k₂ ≤ 6 * √(log(9 n)) * mmc(ℓ) * √k₁ * ℓ(1_{k₂})`. -/
theorem norm_prefixOnesVec_ratio_le {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n)
    (ℓ : SymmetricNorm n) :
    ℓ (prefixOnesVec n k₁) * Real.sqrt k₂ ≤
      6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ * Real.sqrt k₁ * ℓ (prefixOnesVec n k₂) := by
  have hk₂_pos : 1 ≤ k₂ := hk₁.trans hk₁₂
  have hk₁_r : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
  have hk₂_r : (0 : ℝ) < k₂ := Nat.cast_pos.mpr hk₂_pos
  have hn_pos : 1 ≤ n := hk₂_pos.trans hk₂
  let ℓk := ℓ.restrict hk₂
  -- Step 1: `ℓ(1_{k₁}) / √k₁ ≤ sphereMax (ℓ.restrict hk₂)`
  let v : EuclideanSpace ℝ (Fin k₂) := (Real.sqrt k₁)⁻¹ • prefixOnesVec k₂ k₁
  have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k₂)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_prefixOnesVec hk₁₂,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hk₁_r).ne']
  have h1 : ℓ (prefixOnesVec n k₁) / Real.sqrt k₁ ≤ sphereMax ℓk := by
    have hle := apply_le_sphereMax ℓk ⟨v, hv_mem⟩
    have hv_embed : embedPrefix hk₂ (prefixOnesVec k₂ k₁) = prefixOnesVec n k₁ := by
      ext i
      by_cases hi : i.val < k₂
      · simp [embedPrefix_apply_lt hk₂ _ i hi, prefixOnesVec_apply]
      · have hnot : ¬i.val < k₁ := by omega
        simp [embedPrefix_apply_ge hk₂ _ i (Nat.not_lt.mp hi), prefixOnesVec_apply, hnot]
    have hval : ℓk v = ℓ (prefixOnesVec n k₁) / Real.sqrt k₁ := by
      rw [SymmetricNorm.restrict_apply, map_smul, hv_embed, ℓ.map_smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
    linarith
  -- Step 2: `sphereMedian (ℓ.restrict hk₂) ≤ 6 * √(log(9 n) / k₂) * ℓ(1_{k₂})`
  have h2 : sphereMedian ℓk ≤
      6 * Real.sqrt (Real.log (9 * (n : ℝ)) / (k₂ : ℝ)) * ℓ (prefixOnesVec n k₂) := by
    refine sphereMedian_le_of_measureReal_le_gt_half hk₂_pos ℓk ?_
    have hconc := sphere_max_coord_prob_gt_half hk₂_pos
    refine hconc.trans_le (measureReal_mono fun u hu ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hlog_le : Real.log (9 * (k₂ : ℝ)) ≤ Real.log (9 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hcoef_le : 6 * Real.sqrt (Real.log (9 * (k₂ : ℝ)) / (k₂ : ℝ)) ≤
        6 * Real.sqrt (Real.log (9 * (n : ℝ)) / (k₂ : ℝ)) := by gcongr
    have hcoef_nn : 0 ≤ 6 * Real.sqrt (Real.log (9 * (n : ℝ)) / (k₂ : ℝ)) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hdom : ∀ j : Fin k₂, |(u : EuclideanSpace ℝ (Fin k₂)) j| ≤
        |((6 * Real.sqrt (Real.log (9 * (n : ℝ)) / (k₂ : ℝ))) • prefixOnesVec k₂ k₂) j| := by
      intro j
      simp only [PiLp.smul_apply, smul_eq_mul, prefixOnesVec_apply, j.isLt, ↓reduceIte, mul_one]
      rw [abs_of_nonneg hcoef_nn]
      exact (hu j).trans hcoef_le
    have hle := ℓk.le_of_abs_le hdom
    have hemb : embedPrefix hk₂ (prefixOnesVec k₂ k₂) = prefixOnesVec n k₂ := by
      ext i
      by_cases hi : i.val < k₂
      · simp [embedPrefix_apply_lt hk₂ _ i hi, prefixOnesVec_apply, hi]
      · simp [embedPrefix_apply_ge hk₂ _ i (Nat.not_lt.mp hi), prefixOnesVec_apply, hi]
    rw [ℓk.map_smul_eq_mul, abs_of_nonneg hcoef_nn] at hle
    have hones_eq : ℓk (prefixOnesVec k₂ k₂) = ℓ (prefixOnesVec n k₂) := by
      rw [SymmetricNorm.restrict_apply, hemb]
    rwa [hones_eq] at hle
  -- Step 3: combine via `sphereMax ℓk = mc ℓk * sphereMedian ℓk ≤ mmc ℓ * sphereMedian ℓk`
  have hmc_le : mc ℓk ≤ mmc ℓ := mc_restrict_le_mmc hk₂_pos hk₂ ℓ
  have hmed_pos : 0 < sphereMedian ℓk := sphereMedian_pos hk₂_pos ℓk
  have hmax_eq : sphereMax ℓk = mc ℓk * sphereMedian ℓk := by
    rw [mc_eq, div_mul_cancel₀ _ hmed_pos.ne']
  have hmax_le : sphereMax ℓk ≤
      mmc ℓ * (6 * Real.sqrt (Real.log (9 * (n : ℝ)) / (k₂ : ℝ)) * ℓ (prefixOnesVec n k₂)) := by
    calc
      sphereMax ℓk = mc ℓk * sphereMedian ℓk := hmax_eq
      _ ≤ mmc ℓ * sphereMedian ℓk := mul_le_mul_of_nonneg_right hmc_le hmed_pos.le
      _ ≤ mmc ℓ * (6 * Real.sqrt (Real.log (9 * (n : ℝ)) / (k₂ : ℝ)) * ℓ (prefixOnesVec n k₂)) :=
            mul_le_mul_of_nonneg_left h2 (zero_le_one.trans (one_le_mmc ℓ))
  have hcomb := h1.trans hmax_le
  have hlog_nn : 0 ≤ Real.log (9 * (n : ℝ)) :=
    (show (0 : ℝ) ≤ 2 by norm_num).trans (two_lt_log_nine_mul hn_pos).le
  rw [Real.sqrt_div hlog_nn] at hcomb
  have hs1 : 0 < Real.sqrt k₁ := Real.sqrt_pos.mpr hk₁_r
  have hs2 : 0 < Real.sqrt k₂ := Real.sqrt_pos.mpr hk₂_r
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb hs1.le) hs2.le
  have hlhs : ℓ (prefixOnesVec n k₁) / Real.sqrt k₁ * Real.sqrt k₁ * Real.sqrt k₂ =
      ℓ (prefixOnesVec n k₁) * Real.sqrt k₂ := by field_simp [hs1.ne']
  have hrhs : mmc ℓ * (6 * (Real.sqrt (Real.log (9 * (n : ℝ))) / Real.sqrt k₂) *
      ℓ (prefixOnesVec n k₂)) * Real.sqrt k₁ * Real.sqrt k₂ =
      6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ * Real.sqrt k₁ *
        ℓ (prefixOnesVec n k₂) := by field_simp [hs2.ne']
  linarith

/-! ### Level-set and level-vector algebra -/

theorem levelSet_disjoint {n : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} {i j : ℕ}
    (hα : 1 < α) (hij : i ≠ j) :
    Disjoint (levelSet α x i) (levelSet α x j) := by
  refine Finset.disjoint_left.mpr fun idx hi hj ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0; simp at hi
  by_cases hj0 : j = 0
  · subst hj0; simp at hj
  obtain ⟨hi1, hi2⟩ := (mem_levelSet_iff hi0).mp hi
  obtain ⟨hj1, hj2⟩ := (mem_levelSet_iff hj0).mp hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i ≤ j - 1 := by omega
    have hpow : α ^ i ≤ α ^ (j - 1) := pow_le_pow_right₀ hα.le hle
    linarith
  · have hle : j ≤ i - 1 := by omega
    have hpow : α ^ j ≤ α ^ (i - 1) := pow_le_pow_right₀ hα.le hle
    linarith

theorem sum_levelCount_le {n : ℕ} {α : ℝ} (hα : 1 < α) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ Finset.Icc 1 K, levelCount α x i ≤ n := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) (levelSet α x) :=
    fun _ _ _ _ hne ↦ levelSet_disjoint hα hne
  calc
    ∑ i ∈ Finset.Icc 1 K, levelCount α x i
        = ((Finset.Icc 1 K).biUnion (levelSet α x)).card := by
          simp_rw [levelCount_eq]
          exact (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := Finset.card_fin n

theorem levelVectorOfCounts_eq_sum_buckets (n : ℕ) (α : ℝ) (K : ℕ) (b : ℕ → ℕ) :
    levelVectorOfCounts n α K b = ∑ i ∈ Finset.Icc 1 K, levelBucketOfCounts n α b i := by
  ext idx
  have hsum_idx : (∑ i ∈ Finset.Icc 1 K, levelBucketOfCounts n α b i) idx =
      ∑ i ∈ Finset.Icc 1 K, levelBucketOfCounts n α b i idx := by
    have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
      (fun i ↦ levelBucketOfCounts n α b i) (Finset.Icc 1 K)
    exact (congrFun h1 idx).trans (Finset.sum_apply idx (Finset.Icc 1 K) _)
  rw [hsum_idx, levelVectorOfCounts_apply]
  set s := (Finset.Icc 1 K).filter (fun i ↦
    (∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧ idx.val < ∑ j ∈ Finset.Icc 1 i, b j)
  have huniq : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ = i₂ := by
    intro i₁ h1 i₂ h2
    simp only [s, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Finset.Icc 1 i₁ ⊆ Finset.Ico 1 i₂ := by
        intro j hj; simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have hle := Finset.sum_le_sum_of_subset hsub (f := b)
      omega
    · have hsub : Finset.Icc 1 i₂ ⊆ Finset.Ico 1 i₁ := by
        intro j hj; simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have hle := Finset.sum_le_sum_of_subset hsub (f := b)
      omega
  by_cases hne : s.Nonempty
  · simp only [hne, ↓reduceDIte]
    set i₀ := s.min' hne
    have hi0_mem : i₀ ∈ s := Finset.min'_mem s hne
    have hs_eq : s = {i₀} := by
      ext i
      simp only [Finset.mem_singleton]
      exact ⟨fun hi ↦ huniq i hi i₀ hi0_mem, fun h ↦ h ▸ hi0_mem⟩
    have hi0_icc : i₀ ∈ Finset.Icc 1 K := (Finset.mem_filter.mp hi0_mem).1
    have hi0_rng := (Finset.mem_filter.mp hi0_mem).2
    rw [Finset.sum_eq_single i₀]
    · simp [levelBucketOfCounts_apply, hi0_rng]
    · intro i hi hne_i
      have hnot : ¬((∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧
          idx.val < ∑ j ∈ Finset.Icc 1 i, b j) := by
        intro hcond
        have himem : i ∈ s := Finset.mem_filter.mpr ⟨hi, hcond⟩
        rw [hs_eq, Finset.mem_singleton] at himem
        exact hne_i himem
      simp [levelBucketOfCounts_apply, hnot]
    · intro hnot; exact absurd hi0_icc hnot
  · simp only [hne, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : ¬((∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧
        idx.val < ∑ j ∈ Finset.Icc 1 i, b j) := by
      intro hcond
      exact hne ⟨i, Finset.mem_filter.mpr ⟨hi, hcond⟩⟩
    simp [levelBucketOfCounts_apply, hnot]

/-- Norm of the `i`-th bucket `V_i` equals `|α ^ i| * ℓ(prefixOnesVec n (b i))` whenever the
prefix sum up to `i` fits in `n`. -/
theorem norm_levelBucketOfCounts {n : ℕ} (ℓ : SymmetricNorm n) {α : ℝ} {b : ℕ → ℕ} {i : ℕ}
    (hi : 1 ≤ i) (hfit : ∑ j ∈ Finset.Icc 1 i, b j ≤ n) :
    ℓ (levelBucketOfCounts n α b i) = |α ^ i| * ℓ (prefixOnesVec n (b i)) := by
  have hsplit : ∑ j ∈ Finset.Icc 1 i, b j = (∑ j ∈ Finset.Ico 1 i, b j) + b i := by
    have hinsert : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← hinsert, Finset.sum_insert (by simp), add_comm]
  by_cases hn : n = 0
  · subst hn
    have hb0 : b i = 0 := by omega
    have hzero : levelBucketOfCounts 0 α b i = 0 := Subsingleton.elim _ _
    have hzero2 : prefixOnesVec 0 (b i) = 0 := Subsingleton.elim _ _
    simp [hzero, hzero2]
  · have : NeZero n := ⟨hn⟩
    set off : ℕ := ∑ j ∈ Finset.Ico 1 i, b j
    have hoff_lt : off + b i ≤ n := by omega
    let σ : Equiv.Perm (Fin n) :=
      Equiv.addRight (⟨off % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin n)
    have hperm : permVec σ (levelBucketOfCounts n α b i) = α ^ i • prefixOnesVec n (b i) := by
      ext idx
      simp only [permVec_apply, levelBucketOfCounts_apply, PiLp.smul_apply, smul_eq_mul,
        prefixOnesVec_apply, σ, Equiv.coe_addRight, Fin.val_add]
      have hcond : (off ≤ (idx.val + off) % n ∧ (idx.val + off) % n < off + b i) ↔
          idx.val < b i := by
        by_cases hoff_eq : off = n
        · have hb0 : b i = 0 := by omega
          simp [hb0, hoff_eq]
        · have hoff_lt_n : off < n := by omega
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hsum : idx.val + off < n
            · rw [Nat.mod_eq_of_lt hsum] at h2; omega
            · have hmod : (idx.val + off) % n = idx.val + off - n := by
                have hlt2 : idx.val + off < 2 * n := by omega
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at h1
              omega
          · intro hlt
            have hsum : idx.val + off < n := by omega
            rw [Nat.mod_eq_of_lt hsum]
            omega
      simp only [hsplit, show ∑ j ∈ Finset.Ico 1 i, b j = off from rfl, Nat.add_mod_mod]
      by_cases hlt : idx.val < b i
      · simp [hlt, hcond.mpr hlt]
      · simp [hlt, mt hcond.mp hlt]
    rw [← ℓ.map_perm' σ, hperm, ℓ.map_smul_eq_mul]

/-- Extend any injective map `f : S ↪ Fin n` on a subset `S : Finset (Fin n)` to a permutation
of `Fin n`. -/
theorem exists_perm_extending {n : ℕ} {S : Finset (Fin n)} (f : S ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a : S, σ a.val = f a := by
  classical
  let T : Finset (Fin n) := S.attach.image f
  have hcard : S.card = T.card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_attach]
  have hcompl : Sᶜ.card = Tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let eST : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T} :=
    { toFun := fun x ↦ ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.property)
      left_inv := fun x ↦ by
        have hspec := Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩ :
            f x ∈ T))
        exact f.injective hspec.2
      right_inv := fun y ↦ by
        have hspec := Classical.choose_spec (Finset.mem_image.mp y.property)
        exact Subtype.ext hspec.2 }
  have eCompl : {x : Fin n // x ∉ S} ≃ {y : Fin n // y ∉ T} := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hcard]
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eST eCompl).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, fun a ↦ ?_⟩
  simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos a.property,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, Subtype.eta]
  rfl

/-- **Count monotonicity** of level vectors: if `bHat i ≤ b i` for all `i ∈ [1, K]` and
`∑ i ∈ Icc 1 K, b i ≤ n`, then `ℓ(levelVectorOfCounts bHat) ≤ ℓ(levelVectorOfCounts b)`. -/
theorem norm_levelVectorOfCounts_mono {n : ℕ} (ℓ : SymmetricNorm n) {α : ℝ} {K : ℕ}
    {bHat b : ℕ → ℕ} (hfit : ∑ i ∈ Finset.Icc 1 K, b i ≤ n)
    (hle : ∀ i ∈ Finset.Icc 1 K, bHat i ≤ b i) :
    ℓ (levelVectorOfCounts n α K bHat) ≤ ℓ (levelVectorOfCounts n α K b) := by
  classical
  -- Active indices for `bHat`: those falling in some bucket `i ∈ Icc 1 K`.
  let active : Finset (Fin n) := Finset.univ.filter fun idx ↦
    ((Finset.Icc 1 K).filter fun i ↦
      (∑ j ∈ Finset.Ico 1 i, bHat j) ≤ idx.val ∧ idx.val < ∑ j ∈ Finset.Icc 1 i, bHat j).Nonempty
  have hbucket : ∀ idx : active,
      ∃! i : ℕ, i ∈ Finset.Icc 1 K ∧
        (∑ j ∈ Finset.Ico 1 i, bHat j) ≤ idx.val.val ∧
        idx.val.val < ∑ j ∈ Finset.Icc 1 i, bHat j := by
    intro idx
    have hne := (Finset.mem_filter.mp idx.property).2
    obtain ⟨i, hi⟩ := hne
    obtain ⟨hi_icc, hi_lo, hi_hi⟩ := Finset.mem_filter.mp hi
    refine ⟨i, ⟨hi_icc, hi_lo, hi_hi⟩, fun i' ⟨_, h1, h2⟩ ↦ ?_⟩
    by_contra hne_i
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · have hsub : Finset.Icc 1 i' ⊆ Finset.Ico 1 i := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have := Finset.sum_le_sum_of_subset hsub (f := bHat); omega
    · have hsub : Finset.Icc 1 i ⊆ Finset.Ico 1 i' := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have := Finset.sum_le_sum_of_subset hsub (f := bHat); omega
  let bucketOf : active → ℕ := fun idx ↦ (hbucket idx).choose
  have hbucket_spec : ∀ idx : active,
      bucketOf idx ∈ Finset.Icc 1 K ∧
        (∑ j ∈ Finset.Ico 1 (bucketOf idx), bHat j) ≤ idx.val.val ∧
        idx.val.val < ∑ j ∈ Finset.Icc 1 (bucketOf idx), bHat j :=
    fun idx ↦ (hbucket idx).choose_spec.1
  have hsum_split : ∀ (f : ℕ → ℕ) (i : ℕ), 1 ≤ i →
      ∑ j ∈ Finset.Icc 1 i, f j = (∑ j ∈ Finset.Ico 1 i, f j) + f i := by
    intro f i hi
    have hins : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← hins, Finset.sum_insert (by simp), add_comm]
  let fFun : active → Fin n := fun idx ↦
    ⟨(∑ j ∈ Finset.Ico 1 (bucketOf idx), b j) +
        (idx.val.val - ∑ j ∈ Finset.Ico 1 (bucketOf idx), bHat j), by
      obtain ⟨hi_icc, hlo, hhi⟩ := hbucket_spec idx
      have hi1 : 1 ≤ bucketOf idx := (Finset.mem_Icc.mp hi_icc).1
      have hbi : idx.val.val - ∑ j ∈ Finset.Ico 1 (bucketOf idx), bHat j < bHat (bucketOf idx) := by
        rw [hsum_split bHat (bucketOf idx) hi1] at hhi; omega
      have hbi_le : bHat (bucketOf idx) ≤ b (bucketOf idx) := hle (bucketOf idx) hi_icc
      have hsub : Finset.Icc 1 (bucketOf idx) ⊆ Finset.Icc 1 K :=
        Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2
      have hle_n : ∑ j ∈ Finset.Icc 1 (bucketOf idx), b j ≤ n :=
        (Finset.sum_le_sum_of_subset hsub).trans hfit
      rw [hsum_split b (bucketOf idx) hi1] at hle_n
      omega⟩
  have hf_inj : Function.Injective fFun := by
    intro a₁ a₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [fFun] at hval
    obtain ⟨h1_icc, h1_lo, h1_hi⟩ := hbucket_spec a₁
    obtain ⟨h2_icc, h2_lo, h2_hi⟩ := hbucket_spec a₂
    have h1_1 : 1 ≤ bucketOf a₁ := (Finset.mem_Icc.mp h1_icc).1
    have h2_1 : 1 ≤ bucketOf a₂ := (Finset.mem_Icc.mp h2_icc).1
    have hr1 : a₁.val.val - ∑ j ∈ Finset.Ico 1 (bucketOf a₁), bHat j < b (bucketOf a₁) := by
      rw [hsum_split bHat (bucketOf a₁) h1_1] at h1_hi; have := hle (bucketOf a₁) h1_icc; omega
    have hr2 : a₂.val.val - ∑ j ∈ Finset.Ico 1 (bucketOf a₂), bHat j < b (bucketOf a₂) := by
      rw [hsum_split bHat (bucketOf a₂) h2_1] at h2_hi; have := hle (bucketOf a₂) h2_icc; omega
    have hi_eq : bucketOf a₁ = bucketOf a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Finset.Icc 1 (bucketOf a₁) ⊆ Finset.Ico 1 (bucketOf a₂) := fun j hj ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
        have hs := Finset.sum_le_sum_of_subset hsub (f := b)
        rw [hsum_split b (bucketOf a₁) h1_1] at hs; omega
      · have hsub : Finset.Icc 1 (bucketOf a₂) ⊆ Finset.Ico 1 (bucketOf a₁) := fun j hj ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
        have hs := Finset.sum_le_sum_of_subset hsub (f := b)
        rw [hsum_split b (bucketOf a₂) h2_1] at hs; omega
    have hv_eq : a₁.val.val = a₂.val.val := by rw [hi_eq] at hval h1_lo; omega
    exact Subtype.ext (Fin.ext hv_eq)
  obtain ⟨σ, hσ⟩ := exists_perm_extending ⟨fFun, hf_inj⟩
  rw [← ℓ.map_perm' σ (levelVectorOfCounts n α K b)]
  refine ℓ.le_of_abs_le fun idx ↦ ?_
  by_cases hact : idx ∈ active
  · let a : active := ⟨idx, hact⟩
    obtain ⟨hi_icc, hlo, hhi⟩ := hbucket_spec a
    have hi1 : 1 ≤ bucketOf a := (Finset.mem_Icc.mp hi_icc).1
    have hlhs : levelVectorOfCounts n α K bHat idx = α ^ (bucketOf a) := by
      rw [levelVectorOfCounts_apply]
      dsimp only
      have hne := (Finset.mem_filter.mp hact).2
      simp only [hne, ↓reduceDIte]
      congr 1
      have hmin_mem := Finset.min'_mem _ hne
      obtain ⟨hm_icc, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmin_mem
      exact (hbucket a).choose_spec.2 _ ⟨hm_icc, hm_lo, hm_hi⟩
    have hrhs : permVec σ (levelVectorOfCounts n α K b) idx = α ^ (bucketOf a) := by
      rw [permVec_apply, hσ a, Function.Embedding.coeFn_mk, levelVectorOfCounts_apply]
      dsimp only
      have hbi : a.val.val - ∑ j ∈ Finset.Ico 1 (bucketOf a), bHat j < b (bucketOf a) := by
        rw [hsum_split bHat (bucketOf a) hi1] at hhi
        have := hle (bucketOf a) hi_icc
        omega
      have hmem_b : bucketOf a ∈ (Finset.Icc 1 K).filter (fun i' ↦
          (∑ j ∈ Finset.Ico 1 i', b j) ≤ (fFun a).val ∧
          (fFun a).val < ∑ j ∈ Finset.Icc 1 i', b j) := by
        refine Finset.mem_filter.mpr ⟨hi_icc, ?_, ?_⟩
        · dsimp only [fFun]; omega
        · dsimp only [fFun]; rw [hsum_split b (bucketOf a) hi1]; omega
      have hne_b : ((Finset.Icc 1 K).filter (fun i' ↦
          (∑ j ∈ Finset.Ico 1 i', b j) ≤ (fFun a).val ∧
          (fFun a).val < ∑ j ∈ Finset.Icc 1 i', b j)).Nonempty := ⟨bucketOf a, hmem_b⟩
      simp only [hne_b, ↓reduceDIte]
      congr 1
      set m := ((Finset.Icc 1 K).filter (fun i' ↦
          (∑ j ∈ Finset.Ico 1 i', b j) ≤ (fFun a).val ∧
          (fFun a).val < ∑ j ∈ Finset.Icc 1 i', b j)).min' hne_b
      have hmin_mem : m ∈ (Finset.Icc 1 K).filter (fun i' ↦
          (∑ j ∈ Finset.Ico 1 i', b j) ≤ (fFun a).val ∧
          (fFun a).val < ∑ j ∈ Finset.Icc 1 i', b j) := Finset.min'_mem _ hne_b
      obtain ⟨_, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmin_mem
      obtain ⟨_, hi_lo, hi_hi⟩ := Finset.mem_filter.mp hmem_b
      by_contra hne_i
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · have hsub : Finset.Icc 1 m ⊆ Finset.Ico 1 (bucketOf a) := fun j hj ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
        have := Finset.sum_le_sum_of_subset hsub (f := b); omega
      · have hsub : Finset.Icc 1 (bucketOf a) ⊆ Finset.Ico 1 m := fun j hj ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
        have := Finset.sum_le_sum_of_subset hsub (f := b); omega
    rw [hlhs, hrhs]
  · have hzero : levelVectorOfCounts n α K bHat idx = 0 := by
      rw [levelVectorOfCounts_apply]
      dsimp only
      have hnot : ¬((Finset.Icc 1 K).filter fun i ↦
          (∑ j ∈ Finset.Ico 1 i, bHat j) ≤ idx.val ∧
          idx.val < ∑ j ∈ Finset.Icc 1 i, bHat j).Nonempty := by
        simpa [active] using hact
      simp only [hnot, ↓reduceDIte]
    rw [hzero, abs_zero]
    exact abs_nonneg _

/-- **Level-vector sandwich**: if `1 < α` and every nonzero coordinate of `x` satisfies
`1 ≤ |x j| < α ^ K`, then `ℓ(x) ≤ ℓ(V(x)) ≤ α * ℓ(x)`. -/
theorem norm_levelVector_sandwich {n : ℕ} (ℓ : SymmetricNorm n) {α : ℝ} (hα : 1 < α) {K : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ j : Fin n, x j ≠ 0 → 1 ≤ |x j| ∧ |x j| < α ^ K) :
    ℓ x ≤ ℓ (levelVector α K x) ∧ ℓ (levelVector α K x) ≤ α * ℓ x := by
  classical
  -- Map each nonzero coordinate `j` to its exact slot in `levelVector α K x`.
  let supp : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hmem_level : ∀ j ∈ supp, ∃ i ∈ Finset.Icc 1 K, j ∈ levelSet α x i := by
    intro j hj
    have hne : x j ≠ 0 := (Finset.mem_filter.mp hj).2
    obtain ⟨hge1, hltK⟩ := hx j hne
    have hK1 : 1 ≤ K := by
      by_contra hK0
      have hK : K = 0 := by omega
      rw [hK, pow_zero] at hltK
      linarith
    have hex : ∃ i : ℕ, 1 ≤ i ∧ |x j| < α ^ i := ⟨K, hK1, hltK⟩
    set i₀ := Nat.find hex
    obtain ⟨hi0_1, hi0_lt⟩ := Nat.find_spec hex
    have hi0_leK : i₀ ≤ K := Nat.find_min' hex ⟨hK1, hltK⟩
    have hi0_ge : α ^ (i₀ - 1) ≤ |x j| := by
      by_cases hi1 : i₀ = 1
      · simp [hi1, hge1]
      · have hprev := Nat.find_min hex (show i₀ - 1 < i₀ by omega)
        push Not at hprev
        exact hprev (by omega)
    exact ⟨i₀, Finset.mem_Icc.mpr ⟨hi0_1, hi0_leK⟩,
      (mem_levelSet_iff (by omega)).mpr ⟨hi0_ge, hi0_lt⟩⟩
  have hpart : supp = (Finset.Icc 1 K).biUnion (levelSet α x) := by
    ext j
    simp only [Finset.mem_biUnion]
    constructor
    · exact hmem_level j
    · rintro ⟨i, hi, hj⟩
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      obtain ⟨hge, _⟩ := (mem_levelSet_iff hi0).mp hj
      have hpos : 0 < |x j| := lt_of_lt_of_le (pow_pos (by linarith) _) hge
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_pos.mp hpos⟩
  -- For each level `i`, construct a bijection from `levelSet α x i` to `Fin (levelCount α x i)`.
  let eqv (i : ℕ) : {j : Fin n // j ∈ levelSet α x i} ≃ Fin (levelCount α x i) :=
    Fintype.equivFinOfCardEq (by simp [levelCount_eq])
  let levelOf : supp → ℕ := fun j ↦ (hmem_level j.val j.property).choose
  have hlevelOf_spec : ∀ j : supp,
      levelOf j ∈ Finset.Icc 1 K ∧ j.val ∈ levelSet α x (levelOf j) :=
    fun j ↦ (hmem_level j.val j.property).choose_spec
  have hsum_split : ∀ (f : ℕ → ℕ) (i : ℕ), 1 ≤ i →
      ∑ k ∈ Finset.Icc 1 i, f k = (∑ k ∈ Finset.Ico 1 i, f k) + f i := by
    intro f i hi
    have hins : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← hins, Finset.sum_insert (by simp), add_comm]
  have hfit_all := sum_levelCount_le hα K x
  let fFun : supp → Fin n := fun j ↦
    let i := levelOf j
    let r := (eqv i ⟨j.val, (hlevelOf_spec j).2⟩).val
    ⟨(∑ k ∈ Finset.Ico 1 i, levelCount α x k) + r, by
      have hi_icc := (hlevelOf_spec j).1
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
      have hr : r < levelCount α x i := (eqv i ⟨j.val, (hlevelOf_spec j).2⟩).isLt
      have hle_n : ∑ k ∈ Finset.Icc 1 i, levelCount α x k ≤ n :=
        (Finset.sum_le_sum_of_subset
          (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2)).trans hfit_all
      rw [hsum_split (levelCount α x) i hi1] at hle_n
      omega⟩
  have hf_inj : Function.Injective fFun := by
    intro a₁ a₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [fFun] at hval
    have h1_icc := (hlevelOf_spec a₁).1
    have h2_icc := (hlevelOf_spec a₂).1
    have h1_1 : 1 ≤ levelOf a₁ := (Finset.mem_Icc.mp h1_icc).1
    have h2_1 : 1 ≤ levelOf a₂ := (Finset.mem_Icc.mp h2_icc).1
    have hr1 := (eqv (levelOf a₁) ⟨a₁.val, (hlevelOf_spec a₁).2⟩).isLt
    have hr2 := (eqv (levelOf a₂) ⟨a₂.val, (hlevelOf_spec a₂).2⟩).isLt
    have hi_eq : levelOf a₁ = levelOf a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Finset.Icc 1 (levelOf a₁) ⊆ Finset.Ico 1 (levelOf a₂) := fun k hk ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
        have hs := Finset.sum_le_sum_of_subset hsub (f := levelCount α x)
        rw [hsum_split (levelCount α x) (levelOf a₁) h1_1] at hs; omega
      · have hsub : Finset.Icc 1 (levelOf a₂) ⊆ Finset.Ico 1 (levelOf a₁) := fun k hk ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
        have hs := Finset.sum_le_sum_of_subset hsub (f := levelCount α x)
        rw [hsum_split (levelCount α x) (levelOf a₂) h2_1] at hs; omega
    have hval_r : (eqv (levelOf a₁) ⟨a₁.val, (hlevelOf_spec a₁).2⟩).val =
        (eqv (levelOf a₁) ⟨a₂.val, hi_eq ▸ (hlevelOf_spec a₂).2⟩).val := by
      have hsum_eq : ∑ k ∈ Finset.Ico 1 (levelOf a₁), levelCount α x k =
          ∑ k ∈ Finset.Ico 1 (levelOf a₂), levelCount α x k := by rw [hi_eq]
      have hcast_gen : ∀ (i₁ i₂ : ℕ) (h : i₁ = i₂) (y : Fin n) (hy : y ∈ levelSet α x i₂),
          (eqv i₂ ⟨y, hy⟩).val = (eqv i₁ ⟨y, h ▸ hy⟩).val := by
        rintro i₁ _ rfl _ _; rfl
      have hcast := hcast_gen (levelOf a₁) (levelOf a₂) hi_eq a₂.val (hlevelOf_spec a₂).2
      omega
    have hsub_eq := (eqv (levelOf a₁)).injective (Fin.ext hval_r)
    exact Subtype.ext (congrArg
      (Subtype.val : {j : Fin n // j ∈ levelSet α x (levelOf a₁)} → Fin n) hsub_eq)
  obtain ⟨σ, hσ⟩ := exists_perm_extending ⟨fFun, hf_inj⟩
  have himg_eq : (supp.attach.image fFun) = Finset.univ.filter fun idx : Fin n ↦
      idx.val < ∑ k ∈ Finset.Icc 1 K, levelCount α x k := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [fFun]
      have hi_icc := (hlevelOf_spec a).1
      have hi1 : 1 ≤ levelOf a := (Finset.mem_Icc.mp hi_icc).1
      have hr := (eqv (levelOf a) ⟨a.val, (hlevelOf_spec a).2⟩).isLt
      have hle := Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc_right (a := 1) (Finset.mem_Icc.mp hi_icc).2) (f := levelCount α x)
      rw [hsum_split (levelCount α x) (levelOf a) hi1] at hle
      omega
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
      have hsupp_card : supp.card = ∑ k ∈ Finset.Icc 1 K, levelCount α x k := by
        rw [hpart, Finset.card_biUnion (fun _ _ _ _ hne ↦ levelSet_disjoint hα hne)]
        simp_rw [levelCount_eq]
      have hfilt_card : (Finset.univ.filter fun idx : Fin n ↦
          idx.val < ∑ k ∈ Finset.Icc 1 K, levelCount α x k).card =
          ∑ k ∈ Finset.Icc 1 K, levelCount α x k := by
        set M := ∑ k ∈ Finset.Icc 1 K, levelCount α x k
        calc
          (Finset.univ.filter fun idx : Fin n ↦ idx.val < M).card
              = (Finset.univ : Finset (Fin M)).card :=
                Finset.card_bij (fun idx h ↦ ⟨idx.val, (Finset.mem_filter.mp h).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
                  (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hfit_all⟩, by simp [j.isLt], rfl⟩)
          _ = M := Finset.card_fin M
      rw [hsupp_card, hfilt_card]
  have hval_perm : ∀ j : Fin n,
      |x j| ≤ |permVec σ (levelVector α K x) j| ∧
        |permVec σ (levelVector α K x) j| ≤ α * |x j| := by
    intro j
    by_cases hj : j ∈ supp
    · let a : supp := ⟨j, hj⟩
      have hi_icc := (hlevelOf_spec a).1
      have hi1 : 1 ≤ levelOf a := (Finset.mem_Icc.mp hi_icc).1
      have hmem_s := (mem_levelSet_iff (by omega)).mp (hlevelOf_spec a).2
      have hv_eq : permVec σ (levelVector α K x) j = α ^ (levelOf a) := by
        rw [permVec_apply, hσ a, Function.Embedding.coeFn_mk, levelVector_eq,
          levelVectorOfCounts_apply]
        dsimp only
        have hr := (eqv (levelOf a) ⟨j, (hlevelOf_spec a).2⟩).isLt
        have hmem_i : levelOf a ∈ (Finset.Icc 1 K).filter (fun i' ↦
            (∑ k ∈ Finset.Ico 1 i', levelCount α x k) ≤ (fFun a).val ∧
            (fFun a).val < ∑ k ∈ Finset.Icc 1 i', levelCount α x k) := by
          refine Finset.mem_filter.mpr ⟨hi_icc, ?_, ?_⟩
          · dsimp only [fFun]; omega
          · dsimp only [fFun]; rw [hsum_split (levelCount α x) (levelOf a) hi1]; omega
        have hne_i : ((Finset.Icc 1 K).filter (fun i' ↦
            (∑ k ∈ Finset.Ico 1 i', levelCount α x k) ≤ (fFun a).val ∧
            (fFun a).val < ∑ k ∈ Finset.Icc 1 i', levelCount α x k)).Nonempty :=
          ⟨levelOf a, hmem_i⟩
        simp only [hne_i, ↓reduceDIte]
        congr 1
        set m := ((Finset.Icc 1 K).filter (fun i' ↦
            (∑ k ∈ Finset.Ico 1 i', levelCount α x k) ≤ (fFun a).val ∧
            (fFun a).val < ∑ k ∈ Finset.Icc 1 i', levelCount α x k)).min' hne_i
        have hmin_mem : m ∈ (Finset.Icc 1 K).filter (fun i' ↦
            (∑ k ∈ Finset.Ico 1 i', levelCount α x k) ≤ (fFun a).val ∧
            (fFun a).val < ∑ k ∈ Finset.Icc 1 i', levelCount α x k) := Finset.min'_mem _ hne_i
        obtain ⟨_, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmin_mem
        obtain ⟨_, hi_lo, hi_hi⟩ := Finset.mem_filter.mp hmem_i
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : Finset.Icc 1 m ⊆ Finset.Ico 1 (levelOf a) := fun k hk ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
          have := Finset.sum_le_sum_of_subset hsub (f := levelCount α x); omega
        · have hsub : Finset.Icc 1 (levelOf a) ⊆ Finset.Ico 1 m := fun k hk ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
          have := Finset.sum_le_sum_of_subset hsub (f := levelCount α x); omega
      rw [hv_eq, abs_of_pos (pow_pos (show 0 < α by linarith) (levelOf a))]
      have hpow_step : α ^ (levelOf a) = α * α ^ (levelOf a - 1) := by
        conv_lhs => rw [show levelOf a = (levelOf a - 1) + 1 by omega, pow_succ, mul_comm]
      have hmem_s' : α ^ (levelOf a - 1) ≤ |x j| ∧ |x j| < α ^ (levelOf a) := hmem_s
      exact ⟨hmem_s'.2.le, by
        rw [hpow_step]; exact mul_le_mul_of_nonneg_left hmem_s'.1 (by linarith)⟩
    · have hxj : x j = 0 := by simpa [supp] using hj
      have hnot_lt : ¬(σ j).val < ∑ k ∈ Finset.Icc 1 K, levelCount α x k := by
        intro hlt
        have hmem : σ j ∈ supp.attach.image fFun := by
          rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
        have : σ a.val = σ j := (hσ a).trans ha
        have : a.val = j := σ.injective this
        exact hj (this ▸ a.property)
      have hv0 : permVec σ (levelVector α K x) j = 0 := by
        rw [permVec_apply, levelVector_eq, levelVectorOfCounts_apply]
        dsimp only
        have hnot : ¬((Finset.Icc 1 K).filter (fun i ↦
            (∑ k ∈ Finset.Ico 1 i, levelCount α x k) ≤ (σ j).val ∧
            (σ j).val < ∑ k ∈ Finset.Icc 1 i, levelCount α x k)).Nonempty := by
          rintro ⟨i, hi⟩
          obtain ⟨hi_icc, _, hi_hi⟩ := Finset.mem_filter.mp hi
          have hle := Finset.sum_le_sum_of_subset
            (Finset.Icc_subset_Icc_right (a := 1) (Finset.mem_Icc.mp hi_icc).2)
            (f := levelCount α x)
          omega
        simp only [hnot, ↓reduceDIte]
      simp [hxj, hv0]
  constructor
  · rw [← ℓ.map_perm' σ (levelVector α K x)]
    exact ℓ.le_of_abs_le fun j ↦ (hval_perm j).1
  · rw [← ℓ.map_perm' σ (levelVector α K x), ← abs_of_pos (by linarith : 0 < α),
      ← ℓ.map_smul_eq_mul]
    refine ℓ.le_of_abs_le fun j ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < α)]
    exact (hval_perm j).2

/-! ### Unlabelled Lemma (`main.tex:954-957`), `lem:contribute:num`, `lem:contribute:weight` -/

/-- **Unlabelled Lemma (`main.tex:954-957`)**: removing all non-`β`-contributing buckets from
`V(x)` (`β ≥ 0`) yields a vector `V'` satisfying `(1 - K * β) * ℓ(V(x)) ≤ ℓ(V') ≤ ℓ(V(x))`. -/
theorem norm_levelVector_contributing_sandwich {n : ℕ} (ℓ : SymmetricNorm n) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 ≤ β) (K : ℕ) (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred (IsContributingLevel ℓ α β K x)] :
    let V' := ∑ i ∈ (Finset.Icc 1 K).filter (IsContributingLevel ℓ α β K x),
      levelBucket α x i
    (1 - (K : ℝ) * β) * ℓ (levelVector α K x) ≤ ℓ V' ∧ ℓ V' ≤ ℓ (levelVector α K x) := by
  set C := (Finset.Icc 1 K).filter (IsContributingLevel ℓ α β K x)
  set NC := (Finset.Icc 1 K).filter (fun i ↦ ¬IsContributingLevel ℓ α β K x i)
  have hV_sum : levelVector α K x = ∑ i ∈ Finset.Icc 1 K, levelBucket α x i := by
    rw [levelVector_eq]
    simp_rw [levelBucket_eq]
    exact levelVectorOfCounts_eq_sum_buckets n α K (levelCount α x)
  have hsplit : levelVector α K x =
      (∑ i ∈ C, levelBucket α x i) + ∑ i ∈ NC, levelBucket α x i := by
    rw [hV_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K)
      (IsContributingLevel ℓ α β K x)]
  constructor
  · have htri : ℓ (levelVector α K x) ≤
        ℓ (∑ i ∈ C, levelBucket α x i) + ∑ i ∈ NC, ℓ (levelBucket α x i) := by
      rw [hsplit]
      exact (ℓ.map_add_le _ _).trans (add_le_add_right (ℓ.map_sum_le NC _) _)
    have hnc_sum : ∑ i ∈ NC, ℓ (levelBucket α x i) ≤
        (K : ℝ) * β * ℓ (levelVector α K x) := by
      have heach : ∀ i ∈ NC, ℓ (levelBucket α x i) ≤ β * ℓ (levelVector α K x) := by
        intro i hi
        have hnot := (Finset.mem_filter.mp hi).2
        rw [isContributingLevel_iff] at hnot
        linarith
      have hcard : (NC.card : ℝ) ≤ (K : ℝ) := by
        have h1 : NC.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
        simp only [Nat.card_Icc] at h1
        exact_mod_cast (by omega : NC.card ≤ K)
      calc
        ∑ i ∈ NC, ℓ (levelBucket α x i)
            ≤ ∑ _i ∈ NC, (β * ℓ (levelVector α K x)) := Finset.sum_le_sum heach
        _ = (NC.card : ℝ) * (β * ℓ (levelVector α K x)) := by simp [Finset.sum_const]
        _ ≤ (K : ℝ) * (β * ℓ (levelVector α K x)) :=
              mul_le_mul_of_nonneg_right hcard (mul_nonneg hβ (ℓ.apply_nonneg _))
        _ = (K : ℝ) * β * ℓ (levelVector α K x) := by ring
    linarith
  · refine ℓ.le_of_abs_le fun idx ↦ ?_
    have hcoord : ∀ (S : Finset ℕ), (∑ i ∈ S, levelBucket α x i) idx =
        ∑ i ∈ S, levelBucket α x i idx := by
      intro S
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (fun i ↦ levelBucket α x i) S
      exact (congrFun h1 idx).trans (Finset.sum_apply idx S _)
    rw [hV_sum, hcoord C, hcoord (Finset.Icc 1 K)]
    have hnn : ∀ i, 0 ≤ levelBucket α x i idx := fun i ↦ by
      rw [levelBucket_eq, levelBucketOfCounts_apply]
      split_ifs
      · exact pow_nonneg (by linarith) i
      · exact le_rfl
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i),
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ hnn i)

end Papers.arxiv_2109_01635
