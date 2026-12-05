module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Mathlib.Probability.Independence.Basic

import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Spherical Band Concentration via Gaussian Orthogonal Decomposition

Formalization of the spherical band bound `sphere_abs_inner_lt_prob_le` and repaired
`claim::concen-3` from Appendix I (`text.tex:2198-2203, 2335-2374`) of `arXiv:2104.11895v1`.

## Source erratum and repair
`claim::concen-3` fails when `x_1 = 0` (`|⟪ω, 0⟫| = 0 < r` with probability `1`), and its proof
treats `|⟪ω_N, x_i⟫|` and `‖ω_N‖` as independent. We prove the sharp bound assuming `∀ i, ‖x_i‖ = 1`
via exact Gaussian orthogonal decomposition `g = z_0 x + g_⊥`.

## Main declarations
- `Papers.arxiv_2104_11895.sphere_abs_inner_lt_prob_le`: `P(|⟪ω, x⟫| < r) ≤ r * d` for
  `‖x‖ = 1` and `d ≥ 1`.
- `Papers.arxiv_2104_11895.claim_concen_3_repaired`: uniform `β ∈ [0, 1]^n` band bound.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators NNReal
open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2104_11895

private lemma orthoBasisWithUnit_spec {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ = 1) : Orthonormal ℝ (({0} : Set (Fin d)).domRestrict
      (fun i ↦ if i = 0 then x else 0)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Set.mem_singleton_iff] at hi hj
  subst hi; subst hj
  simp [hx]

private def orthoBasisWithUnit {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ = 1) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  Classical.choose <| Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin d) (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
    (by simp) (orthoBasisWithUnit_spec x hx)

private lemma orthoBasisWithUnit_zero {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ = 1) : orthoBasisWithUnit x hx 0 = x := by
  have h := Classical.choose_spec <| Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin d) (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
    (by simp) (orthoBasisWithUnit_spec x hx)
  simpa [orthoBasisWithUnit] using h 0 (Set.mem_singleton 0)

/-- Exact spherical-band inequality (`claim::concen-3` core, L2353–2367) for unit vector `‖x‖ = 1`
in `d ≥ 1` dimensions: `P_{ω ~ Unif(S^{d-1})}(|⟪ω, x⟫| < r) ≤ r * d` (via exact Gaussian
orthogonal decomposition `g = z₀ x + g_⊥` where `z₀ ~ N(0, 1)` is independent of `g_⊥`). -/
lemma sphere_abs_inner_lt_prob_le {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      {u | |⟪(u : EuclideanSpace ℝ (Fin d)), x⟫_ℝ| < r} ≤ r * (d : ℝ) := by
  rcases le_total 1 r with hr1 | hr1
  · have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    calc (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real _
        ≤ 1 := measureReal_le_one
      _ ≤ r := hr1
      _ = r * 1 := (mul_one r).symm
      _ ≤ r * (d : ℝ) := mul_le_mul_of_nonneg_left hd hr
  by_cases hd1 : d = 1
  · subst hd1
    have h_empty : {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
        |⟪(u : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ| < r} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hu := mem_sphere_zero_iff_norm.mp u.2
      have hcoord : |(u : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
        have hsq := EuclideanSpace.real_norm_sq_eq (u : EuclideanSpace ℝ (Fin 1))
        rw [hu, one_pow, Fin.sum_univ_one] at hsq
        rw [← sq_abs] at hsq
        exact (sq_eq_one_iff.mp hsq.symm).elim id fun h ↦ by
          linarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 1)) 0)]
      have hxcoord : |x 0| = 1 := by
        have hsq := EuclideanSpace.real_norm_sq_eq x
        rw [hx, one_pow, Fin.sum_univ_one] at hsq
        rw [← sq_abs] at hsq
        exact (sq_eq_one_iff.mp hsq.symm).elim id fun h ↦ by linarith [abs_nonneg (x 0)]
      have h_in : |⟪(u : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ| = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp [RCLike.inner_apply, conj_trivial, abs_mul, hcoord, hxcoord]
      rw [h_in]; exact hr1
    rw [h_empty, measureReal_empty]
    positivity
  rcases le_total (1 / 2 : ℝ) r with hr_half | hr_half
  · have hd2 : (2 : ℝ) ≤ d := by
      have : 2 ≤ d := by have := NeZero.pos d; omega
      exact_mod_cast this
    calc (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real _ ≤ 1 := measureReal_le_one
      _ = (1 / 2 : ℝ) * 2 := by norm_num
      _ ≤ r * (d : ℝ) := mul_le_mul hr_half hd2 (by norm_num) hr
  -- Now `2 ≤ d` and `0 ≤ r < 1/2`. Pass from `stdGaussian E` to i.i.d. `N(0, 1)` coordinates.
  let E := EuclideanSpace ℝ (Fin d)
  let b := orthoBasisWithUnit x hx
  have hb0 : b 0 = x := orthoBasisWithUnit_zero x hx
  let xhat : sphere (0 : E) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have hS : (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | |⟪(u : E), x⟫_ℝ| < r} =
      (stdGaussian E).real {v : E | |⟪(sphereDirection xhat v : E), x⟫_ℝ| < r} := by
    rw [← stdGaussian_map_sphereDirection xhat, measureReal_def,
      Measure.map_apply (measurable_sphereDirection xhat)]
    · rfl
    · exact (isOpen_lt (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
        continuous_const).measurableSet
  let μpi : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  let synth : (Fin d → ℝ) → E := fun z ↦ ∑ i : Fin d, z i • b i
  have hsynth_meas : Measurable synth :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
  have hgauss_eq : stdGaussian E = μpi.map synth := stdGaussian_eq_map_pi_orthonormalBasis b
  have hS_pi : (stdGaussian E).real {v : E | |⟪(sphereDirection xhat v : E), x⟫_ℝ| < r} =
      μpi.real {z : Fin d → ℝ | |⟪(sphereDirection xhat (synth z) : E), x⟫_ℝ| < r} := by
    have hmeas_v : MeasurableSet {v : E | |⟪(sphereDirection xhat v : E), x⟫_ℝ| < r} := by
      have hopen : MeasurableSet {u : sphere (0 : E) 1 | |⟪(u : E), x⟫_ℝ| < r} :=
        (isOpen_lt (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
          continuous_const).measurableSet
      exact hopen.preimage (measurable_sphereDirection xhat)
    rw [hgauss_eq, map_measureReal_apply hsynth_meas hmeas_v]
    rfl
  -- If `|⟪sphereDirection xhat (synth z), x⟫| < r`, then `|z 0| ≤ (2r / √3) * √(∑ (z j')^2)`.
  let zTailNorm : (Fin d → ℝ) → ℝ := fun z ↦
    Real.sqrt (∑ j : Fin (d - 1), (z ⟨j.1 + 1, by have := NeZero.pos d; omega⟩) ^ 2)
  have h_sub_pi : {z : Fin d → ℝ | |⟪(sphereDirection xhat (synth z) : E), x⟫_ℝ| < r} ⊆
      {z : Fin d → ℝ | |z 0| ≤ (2 * r / Real.sqrt 3) * zTailNorm z} := by
    intro z hz
    dsimp only [Set.mem_ofPred_eq] at hz ⊢
    by_cases hz0 : synth z = 0
    · simp only [hz0, sphereDirection_zero, xhat, real_inner_self_eq_norm_sq, hx, one_pow,
        abs_one] at hz
      linarith
    have hdir : (sphereDirection xhat (synth z) : E) = ‖synth z‖⁻¹ • synth z := by
      rw [coe_sphereDirection_of_ne_zero (e := xhat) hz0, NormedSpace.normalize]
    rw [hdir, real_inner_smul_left, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)] at hz
    have hnorm_pos : 0 < ‖synth z‖ := norm_pos_iff.mpr hz0
    have hinner_0 : ⟪synth z, x⟫_ℝ = z 0 := by
      rw [← hb0, sum_inner]
      simp [real_inner_smul_left, b.inner_eq_ite]
    have hnorm_sq : ‖synth z‖ ^ 2 = z 0 ^ 2 +
        ∑ j : Fin (d - 1), (z ⟨j.1 + 1, by have := NeZero.pos d; omega⟩) ^ 2 := by
      have hrepr : synth z = b.repr.symm (WithLp.toLp 2 z) := by
        simpa [synth] using b.sum_repr_symm (WithLp.toLp 2 z)
      rw [hrepr, b.repr.symm.norm_map, EuclideanSpace.real_norm_sq_eq]
      have h_eq : d = (d - 1) + 1 := by have := NeZero.pos d; omega
      let e : Fin ((d - 1) + 1) ≃ Fin d := (Fin.castOrderIso h_eq).symm.toEquiv
      rw [← Fintype.sum_equiv e (fun k ↦ z (e k) ^ 2) (fun i ↦ z i ^ 2) (fun _ ↦ rfl)]
      rw [Fin.sum_univ_succ]
      congr 1
    rw [hinner_0, inv_mul_lt_iff₀ hnorm_pos, mul_comm ‖synth z‖ r] at hz
    have hsq_lt : z 0 ^ 2 < r ^ 2 * ‖synth z‖ ^ 2 := by
      have hlt' : |z 0| < r * ‖synth z‖ := hz
      have := sq_lt_sq' (by linarith [abs_nonneg (z 0)]) hlt'
      simpa [mul_pow, sq_abs] using this
    rw [hnorm_sq] at hsq_lt
    have hSperp : (3 / 4 : ℝ) * z 0 ^ 2 ≤ r ^ 2 *
        ∑ j : Fin (d - 1), (z ⟨j.1 + 1, by have := NeZero.pos d; omega⟩) ^ 2 := by
      have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have h_sqrt := Real.sqrt_le_sqrt hSperp
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, Real.sqrt_div (by positivity),
      show Real.sqrt 4 = 2 by norm_num] at h_sqrt
    have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc |z 0| * Real.sqrt 3 = Real.sqrt 3 * |z 0| := mul_comm _ _
      _ ≤ 2 * (r * zTailNorm z) := by linarith
      _ = 2 * r * zTailNorm z := by ring
  -- Decompose `μpi` via `measurePreserving_piFinSuccAbove _ 0` on `Fin ((d - 1) + 1)`.
  have h_succ : d = (d - 1) + 1 := by have := NeZero.pos d; omega
  let e_cast : Fin d ≃ Fin ((d - 1) + 1) := (Fin.castOrderIso h_succ).toEquiv
  let e_pi : (Fin d → ℝ) ≃ᵐ (Fin ((d - 1) + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_cast
  let μpi' : Measure (Fin ((d - 1) + 1) → ℝ) :=
    Measure.pi (fun _ : Fin ((d - 1) + 1) ↦ gaussianReal 0 1)
  have he_pi_mp : MeasurePreserving e_pi μpi μpi' :=
    measurePreserving_piCongrLeft (fun _ : Fin ((d - 1) + 1) ↦ gaussianReal 0 1) e_cast
  let πtail : (Fin (d - 1) → ℝ) → ℝ := fun w ↦
    Real.sqrt (∑ j : Fin (d - 1), (w j) ^ 2)
  let μtail : Measure (Fin (d - 1) → ℝ) :=
    Measure.pi (fun _ : Fin (d - 1) ↦ gaussianReal 0 1)
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((d - 1) + 1) ↦ ℝ) 0
  have he0_mp : MeasurePreserving (e_pi.trans e0) μpi ((gaussianReal 0 1).prod μtail) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin ((d - 1) + 1) ↦ gaussianReal 0 1) 0).comp
      he_pi_mp
  have hS_prod : μpi.real {z : Fin d → ℝ | |z 0| ≤ (2 * r / Real.sqrt 3) * zTailNorm z} =
      ((gaussianReal 0 1).prod μtail).real
        {p : ℝ × (Fin (d - 1) → ℝ) | |p.1| ≤ (2 * r / Real.sqrt 3) * πtail p.2} := by
    rw [← he0_mp.map_eq, map_measureReal_apply (e_pi.trans e0).measurable]
    · congr 1
    · refine measurableSet_le (continuous_abs.comp continuous_fst).measurable ?_
      exact measurable_const.mul ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).pow_const 2).comp measurable_snd).sqrt
  let E_prod : Set (ℝ × (Fin (d - 1) → ℝ)) :=
    {p | |p.1| ≤ (2 * r / Real.sqrt 3) * πtail p.2}
  have hE_meas : MeasurableSet E_prod :=
    measurableSet_le (continuous_abs.comp continuous_fst).measurable
      (measurable_const.mul ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).pow_const 2).comp measurable_snd).sqrt)
  have hgauss_band : ∀ t : ℝ, 0 ≤ t →
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ t} ≤ 2 * t / Real.sqrt (2 * Real.pi) := by
    intro t ht
    have hset_eq : {z : ℝ | |z| ≤ t} = Set.Icc (-t) t := by ext z; simp [abs_le]
    rw [hset_eq, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
    have h_int_nn : 0 ≤ ∫ z in Set.Icc (-t) t, gaussianPDFReal 0 1 z :=
      setIntegral_nonneg measurableSet_Icc fun z _ ↦ gaussianPDFReal_nonneg 0 1 z
    rw [ENNReal.toReal_ofReal h_int_nn]
    have hpdf_le : ∀ z, gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun z ↦ by
      rw [gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
    have hint_le : ∫ z in Set.Icc (-t) t, gaussianPDFReal 0 1 z ≤
        ∫ _ in Set.Icc (-t) t, (Real.sqrt (2 * Real.pi))⁻¹ := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun z _ ↦ hpdf_le z
      · exact (integrable_gaussianPDFReal 0 1).integrableOn
      · exact integrableOn_const (by simp)
    refine hint_le.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_neg_eq_add, ← two_mul,
      max_eq_left (by linarith)]
    ring
  have hπ_norm : ∀ w : Fin (d - 1) → ℝ,
      πtail w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (d - 1)))‖ := fun w ↦ by
    dsimp [πtail]
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have h_chi_law : HasLaw (fun w : Fin (d - 1) → ℝ ↦ πtail w)
      (chiMeasure ((d - 1 : ℕ) : ℝ) 1) μtail := by
    have h := (iIndepFun_pi (μ := fun _ : Fin (d - 1) ↦ gaussianReal 0 1)
      (fun _ ↦ aemeasurable_id)).hasLaw_norm_gaussianReal (v := 1) one_ne_zero
      (fun j ↦ (measurePreserving_eval (fun _ : Fin (d - 1) ↦ gaussianReal 0 1) j).hasLaw)
    simp only [NNReal.coe_one, Real.sqrt_one, Fintype.card_fin] at h
    have heq_fn : (fun w : Fin (d - 1) → ℝ ↦ πtail w) =
        (fun w : Fin (d - 1) → ℝ ↦ ‖(WithLp.toLp 2 fun j ↦ id (w j) :
          EuclideanSpace ℝ (Fin (d - 1)))‖) := by
      funext w; exact hπ_norm w
    rw [heq_fn]
    exact h
  have h_chi_int : Integrable πtail μtail := by
    have hpow := integrable_pow_chiMeasure ((d - 1 : ℕ) : ℝ) 1 1
    simp only [pow_one] at hpow
    have hid_int : Integrable id (chiMeasure ((d - 1 : ℕ) : ℝ) 1) := hpow
    exact h_chi_law.integrable hid_int
  have hE_prod_enn : ((gaussianReal 0 1).prod μtail) E_prod =
      ∫⁻ w, (gaussianReal 0 1) {z : ℝ | |z| ≤ (2 * r / Real.sqrt 3) * πtail w} ∂μtail := by
    rw [Measure.prod_apply_symm hE_meas]
    refine lintegral_congr fun w ↦ ?_
    rfl
  have hE_prod_real : ((gaussianReal 0 1).prod μtail).real E_prod ≤
      (4 / Real.sqrt (6 * Real.pi)) * r * Real.sqrt ((d - 1 : ℕ) : ℝ) := by
    have hslice_le : ∀ w,
        ENNReal.ofReal
          ((gaussianReal 0 1).real {z : ℝ | |z| ≤ (2 * r / Real.sqrt 3) * πtail w}) ≤
          ENNReal.ofReal
            (2 * ((2 * r / Real.sqrt 3) * πtail w) / Real.sqrt (2 * Real.pi)) :=
      fun w ↦ ENNReal.ofReal_le_ofReal (hgauss_band _ (mul_nonneg (by positivity)
        (Real.sqrt_nonneg _)))
    have h_const_int : Integrable (fun w ↦
        2 * ((2 * r / Real.sqrt 3) * πtail w) / Real.sqrt (2 * Real.pi)) μtail := by
      have heq : (fun w ↦ 2 * ((2 * r / Real.sqrt 3) * πtail w) / Real.sqrt (2 * Real.pi)) =
          fun w ↦ (2 * (2 * r / Real.sqrt 3) / Real.sqrt (2 * Real.pi)) * πtail w := by
        ext w; ring
      rw [heq]; exact h_chi_int.const_mul _
    have h_chi_mean : ∫ w, πtail w ∂μtail ≤ Real.sqrt ((d - 1 : ℕ) : ℝ) := by
      have hid := h_chi_law.integral_comp (f := id) aestronglyMeasurable_id
      change ∫ w, πtail w ∂μtail = ∫ x, x ∂chiMeasure ((d - 1 : ℕ) : ℝ) 1 at hid
      rw [hid]
      simpa using integral_id_chiMeasure_le (k := ((d - 1 : ℕ) : ℝ)) zero_le_one
    have h_enn : ((gaussianReal 0 1).prod μtail) E_prod ≤
        ENNReal.ofReal (∫ w, 2 * ((2 * r / Real.sqrt 3) * πtail w) / Real.sqrt (2 * Real.pi)
          ∂μtail) := by
      rw [hE_prod_enn, ofReal_integral_eq_lintegral_ofReal h_const_int
        (Filter.Eventually.of_forall fun w ↦ by positivity)]
      refine lintegral_mono fun w ↦ ?_
      have h1 := hslice_le w
      rwa [ofReal_measureReal] at h1
    have h_toReal : ((gaussianReal 0 1).prod μtail).real E_prod ≤
        ∫ w, 2 * ((2 * r / Real.sqrt 3) * πtail w) / Real.sqrt (2 * Real.pi) ∂μtail := by
      rw [measureReal_def]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h_enn
        |>.trans_eq (ENNReal.toReal_ofReal (integral_nonneg fun w ↦ by positivity))
    refine h_toReal.trans ?_
    have heq_int :
        (fun w ↦ 2 * ((2 * r / Real.sqrt 3) * πtail w) / Real.sqrt (2 * Real.pi)) =
        fun w ↦ (4 / Real.sqrt (6 * Real.pi)) * r * πtail w := by
      ext w
      have hsqrt6 : Real.sqrt 3 * Real.sqrt (2 * Real.pi) = Real.sqrt (6 * Real.pi) := by
        rw [← Real.sqrt_mul (by norm_num)]; ring_nf
      rw [← hsqrt6]
      field_simp; ring
    rw [heq_int, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h_chi_mean (by positivity)
  have h_const_lt : 4 / Real.sqrt (6 * Real.pi) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    calc (4 : ℝ) = Real.sqrt 16 := by norm_num
      _ ≤ Real.sqrt (6 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h_dim_le : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
    have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    calc Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hd1_le
      _ ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (d : ℝ) := Real.sqrt_sq (by linarith)
  calc (uniformSphereMeasure E).real {u | |⟪(u : E), x⟫_ℝ| < r}
      = μpi.real {z : Fin d → ℝ | |⟪(sphereDirection xhat (synth z) : E), x⟫_ℝ| < r} :=
        hS.trans hS_pi
    _ ≤ μpi.real {z : Fin d → ℝ | |z 0| ≤ (2 * r / Real.sqrt 3) * zTailNorm z} :=
        measureReal_mono h_sub_pi
    _ = ((gaussianReal 0 1).prod μtail).real E_prod := hS_prod
    _ ≤ (4 / Real.sqrt (6 * Real.pi)) * r * Real.sqrt ((d - 1 : ℕ) : ℝ) := hE_prod_real
    _ ≤ 1 * r * (d : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h_const_lt hr) h_dim_le
          (Real.sqrt_nonneg _) (by positivity)
    _ = r * (d : ℝ) := by rw [one_mul]

/-- **Repaired `claim::concen-3` (L2198–2203)**: assuming `‖x_i‖ = 1` for all `i : Fin n`
(note that `claim::concen-3` fails for `x_i = 0`, where `|⟪ω, 0⟫| = 0 < r` holds with
probability `1`), with probability `≥ 1 - 2n exp(-4 M t²)`,
`∀ β ∈ [0, 1]^n`, `∑_i β_i (2r/M) #{j : |⟪ω_j, x_i⟫| < r} ≤ 4r (rd + t) ∑_i β_i`. -/
lemma claim_concen_3_repaired {d n M : ℕ} [NeZero d] (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ω : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hindep : iIndepFun ω P)
    (hlaw : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ = 1)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) ≤
      P.real {ξ | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
        ∑ i : Fin n, β i * ((2 * r / (M : ℝ)) *
          ((Finset.univ.filter fun j : Fin (2 * M) ↦
            |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) ≤
          4 * r * (r * (d : ℝ) + t) * ∑ i : Fin n, β i} := by
  let pBad : Fin n → ℝ := fun i ↦
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        |⟪(u : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r}
  have hp_le : ∀ i, pBad i ≤ r * (d : ℝ) := fun i ↦ sphere_abs_inner_lt_prob_le (x i) (hx i) hr
  let indBand : Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun i u ↦
    if |⟪(u : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 1 else 0
  have hind_meas : ∀ i, Measurable (indBand i) := fun i ↦ by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (isOpen_lt (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
      continuous_const).measurableSet
  have hsingle : ∀ i : Fin n,
      P.real {ξ | pBad i + t ≤ (1 / (2 * (M : ℝ))) *
          ((Finset.univ.filter fun j : Fin (2 * M) ↦
            |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)} ≤
        2 * Real.exp (-4 * (M : ℝ) * t ^ 2) := fun i ↦ by
    let Y : Fin (2 * M) → Ω → ℝ := fun j ξ ↦ indBand i (ω j ξ) - pBad i
    have hindY : iIndepFun Y P := hindep.comp₀ (fun _ u ↦ indBand i u - pBad i)
      (fun j ↦ (hlaw j).aemeasurable) fun j ↦ by
        rw [(hlaw j).map_eq]
        exact ((hind_meas i).sub_const _).aemeasurable
    have haeY : ∀ j, AEMeasurable (Y j) P := fun j ↦
      ((hind_meas i).aemeasurable.comp_aemeasurable (hlaw j).aemeasurable).sub_const _
    have hbddY : ∀ j, ∀ᵐ ξ ∂P, Y j ξ ∈ Set.Icc (-pBad i) (1 - pBad i) := fun j ↦
      Filter.Eventually.of_forall fun ξ ↦ by
        dsimp [Y, indBand]; split_ifs <;> constructor <;> linarith
    have hmeanY : ∀ j, P[Y j] = 0 := fun j ↦ by
      have hintj : Integrable (fun ξ ↦ indBand i (ω j ξ)) P := by
        refine Integrable.of_bound
          ((hind_meas i).aemeasurable.comp_aemeasurable
            (hlaw j).aemeasurable).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp [indBand]; split_ifs <;> norm_num
      have hlawj := (hlaw j).integral_comp (hind_meas i).aestronglyMeasurable
      have hint_sph :
          ∫ u, indBand i u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = pBad i := by
        have h1 : indBand i = Set.indicator
            {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
              |⟪(u : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r} 1 := by
          ext u; dsimp [indBand, Set.indicator]
        rw [h1]
        have hms : MeasurableSet {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            |⟪(u : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r} :=
          (isOpen_lt (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
            continuous_const).measurableSet
        rw [integral_indicator_one hms]
      dsimp [Y]
      rw [integral_sub hintj (integrable_const _), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
      change ∫ (a : Ω), (indBand i ∘ ω j) a ∂P - pBad i = 0
      rw [hlawj, hint_sph, sub_self]
    let cY : ℝ≥0 := (‖(1 - pBad i) - (-pBad i)‖₊ / 2) ^ 2
    have hcY_val : (cY : ℝ) = 1 / 4 := by
      have hr1 : (1 - pBad i) - (-pBad i) = (1 : ℝ) := by ring
      dsimp [cY]; rw [hr1]; norm_num
    have hsubG : ∀ j ∈ (Finset.univ : Finset (Fin (2 * M))), HasSubgaussianMGF (Y j) cY P :=
      fun j _ ↦ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (haeY j) (hbddY j) (hmeanY j)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindY hsubG
    have hMpos : (0 : ℝ) < 2 * M := by positivity
    have htail := hsum.measure_ge_le (mul_nonneg hMpos.le ht)
    have hsum_c : (∑ _ : Fin (2 * M), (cY : ℝ)) = (M : ℝ) / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcY_val]
      push_cast; ring
    have hexp : -(((2 * (M : ℝ)) * t) ^ 2) / (2 * ∑ _ : Fin (2 * M), (cY : ℝ)) =
        -4 * (M : ℝ) * t ^ 2 := by
      rw [hsum_c]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      field_simp; ring
    have hcard_eq : ∀ ξ, (1 / (2 * (M : ℝ))) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ) - pBad i =
        (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), Y j ξ := fun ξ ↦ by
      have hsum_ind : ∑ j : Fin (2 * M), indBand i (ω j ξ) =
          ((Finset.univ.filter fun j : Fin (2 * M) ↦
            |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ) := by
        simp [indBand, Finset.sum_boole]
      dsimp [Y]
      rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hM0 : (2 * (M : ℝ)) ≠ 0 := by positivity
      push_cast; field_simp
    have hset : {ξ | pBad i + t ≤ (1 / (2 * (M : ℝ))) *
          ((Finset.univ.filter fun j : Fin (2 * M) ↦
            |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)} ⊆
        {ξ | (2 * (M : ℝ)) * t ≤ ∑ j : Fin (2 * M), Y j ξ} := by
      intro ξ hξ
      simp only [Set.mem_ofPred_eq] at hξ ⊢
      have h1 : t ≤ (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), Y j ξ := by
        linarith [hcard_eq ξ]
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hMpos, mul_comm _ (2 * (M : ℝ))] at h1
      exact h1
    have h1 := (measureReal_mono hset).trans htail
    rw [NNReal.coe_sum, hexp] at h1
    linarith [Real.exp_pos (-4 * (M : ℝ) * t ^ 2)]
  -- Union bound over `i : Fin n` with measurable representatives `ω'`.
  let ω' : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun j ↦ (hlaw j).aemeasurable.mk (ω j)
  let bad' : Fin n → Set Ω := fun i ↦
    {ξ | pBad i + t < (1 / (2 * (M : ℝ))) *
      ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω' j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)}
  let goodMk : Set Ω := ⋂ i : Fin n, (bad' i)ᶜ
  have hae_ω : ∀ᵐ ξ ∂P, ∀ j, ω' j ξ = ω j ξ :=
    ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk.symm
  have hbad'_meas : ∀ i, MeasurableSet (bad' i) := fun i ↦ by
    have hind_mk : ∀ j, Measurable (fun ξ ↦ indBand i (ω' j ξ)) := fun j ↦
      (hind_meas i).comp (hlaw j).aemeasurable.measurable_mk
    have hcard_mk : Measurable (fun ξ ↦ ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω' j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) := by
      have heq : (fun ξ ↦ ((Finset.univ.filter fun j : Fin (2 * M) ↦
            |⟪(ω' j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) =
          fun ξ ↦ ∑ j : Fin (2 * M), indBand i (ω' j ξ) := by
        ext ξ; simp [indBand, Finset.sum_boole]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ hind_mk j
    exact measurableSet_lt measurable_const (measurable_const.mul hcard_mk)
  have hgoodMk_meas : MeasurableSet goodMk :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.compl (hbad'_meas i)
  have hbad_le : ∀ i : Fin n, P.real (bad' i) ≤ 2 * Real.exp (-4 * (M : ℝ) * t ^ 2) := fun i ↦ by
    have hsub_ae : bad' i ≤ᵐ[P] {ξ | pBad i + t ≤ (1 / (2 * (M : ℝ))) *
        ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)} := by
      filter_upwards [hae_ω] with ξ hξ hmem
      dsimp [bad'] at hmem
      simp_rw [hξ] at hmem
      exact le_of_lt hmem
    have hle_enn : P (bad' i) ≤ P {ξ | pBad i + t ≤ (1 / (2 * (M : ℝ))) *
        ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)} :=
      measure_mono_ae hsub_ae
    have hle_real : P.real (bad' i) ≤ P.real {ξ | pBad i + t ≤ (1 / (2 * (M : ℝ))) *
        ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)} :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    exact hle_real.trans (hsingle i)
  have hunion : P.real goodMkᶜ ≤ 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) := by
    rw [show goodMkᶜ = ⋃ i : Fin n, bad' i by simp [goodMk, Set.compl_iInter]]
    calc P.real (⋃ i : Fin n, bad' i)
        ≤ ∑ i : Fin n, P.real (bad' i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin n, 2 * Real.exp (-4 * (M : ℝ) * t ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hbad_le i
      _ = 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hgoodMk_ge : 1 - 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) ≤ P.real goodMk := by
    have hc := measureReal_compl (μ := P) hgoodMk_meas
    rw [probReal_univ] at hc; linarith
  have hae_target : goodMk ≤ᵐ[P] {ξ | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
      ∑ i : Fin n, β i * ((2 * r / (M : ℝ)) *
        ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) ≤
        4 * r * (r * (d : ℝ) + t) * ∑ i : Fin n, β i} := by
    filter_upwards [hae_ω] with ξ hξ hmem β hβ
    refine Finset.sum_le_sum (fun i _ ↦ ?_) |>.trans_eq (Finset.mul_sum _ _ _).symm
    have hi := Set.mem_iInter.mp hmem i
    have hi_not : ¬(pBad i + t < (1 / (2 * (M : ℝ))) *
        ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω' j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) := hi
    have hi' : (1 / (2 * (M : ℝ))) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ) ≤ pBad i + t := by
      have := le_of_not_gt hi_not
      simpa [hξ] using this
    have hterm_le : (2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ) ≤
        4 * r * (r * (d : ℝ) + t) := by
      calc (2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
            |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)
          = (4 * r) * ((1 / (2 * (M : ℝ))) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
              |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) := by ring
        _ ≤ (4 * r) * (pBad i + t) := mul_le_mul_of_nonneg_left hi' (by positivity)
        _ ≤ (4 * r) * (r * (d : ℝ) + t) :=
            mul_le_mul_of_nonneg_left (by linarith [hp_le i]) (by positivity)
    rw [mul_comm (4 * r * (r * (d : ℝ) + t)) (β i)]
    exact mul_le_mul_of_nonneg_left hterm_le (hβ i).1
  exact hgoodMk_ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_target))

end Papers.arxiv_2104_11895
