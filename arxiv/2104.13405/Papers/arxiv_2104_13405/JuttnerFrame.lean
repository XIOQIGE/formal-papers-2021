module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun,
   "Relativistic BGK model for massless particles in the FLRW spacetime", arXiv:2104.13405,
   https://arxiv.org/abs/2104.13405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13405.JuttnerDistribution

/-!
# Landau–Lifshitz Frame Uniqueness for Relativistic Jüttner Distributions

This module removes any a priori rest-frame assumption (`U_E = U`) from the determination of the
relativistic Maxwell–Boltzmann and Bose–Einstein Jüttner equilibrium distributions in the flat
FLRW spacetime (`arXiv:2104.13405`, Section 2). Starting from an arbitrary future-directed unit
timelike four-velocity `U_E` satisfying `flrwMetric (fun _ ↦ R) 0 U_E U_E = -1` and `0 < U_E 0`,
we prove that the Jüttner distribution and its first moments are integrable on momentum space,
exhibit an explicit non-comoving future-directed unit timelike witness
(`U_E ≠ landauLifshitzVelocity`), verify sharp domain obstructions showing why `0 < T_E` and
`μ_E < 0` cannot be relaxed, and prove that the covariant cancellation conditions against any
isotropic distribution `F` uniquely force `U_E = landauLifshitzVelocity` (`(1, 0, 0, 0)`).

## Main declarations

* **Timelike four-velocity decay, integrability, and non-comoving witness**:
  `Papers.arxiv_2104_13405.continuous_maxwellJuttner`,
  `Papers.arxiv_2104_13405.integrable_maxwellJuttner`,
  `Papers.arxiv_2104_13405.integrable_norm_mul_maxwellJuttner`,
  `Papers.arxiv_2104_13405.integrable_coord_mul_maxwellJuttner`,
  `Papers.arxiv_2104_13405.boseJuttner_pos`,
  `Papers.arxiv_2104_13405.continuous_boseJuttner`,
  `Papers.arxiv_2104_13405.integrable_boseJuttner`,
  `Papers.arxiv_2104_13405.integrable_norm_mul_boseJuttner`,
  `Papers.arxiv_2104_13405.integrable_coord_mul_boseJuttner`,
  `Papers.arxiv_2104_13405.exists_noncomoving_timelike_integrable_witness`.
* **Sharp domain obstructions for `T_E ≤ 0` and `μ_E ≥ 0`**:
  `Papers.arxiv_2104_13405.not_integrable_maxwellJuttner_of_temp_nonpos`,
  `Papers.arxiv_2104_13405.boseJuttner_temp_zero`,
  `Papers.arxiv_2104_13405.exists_boseJuttner_neg_of_temp_neg`,
  `Papers.arxiv_2104_13405.not_integrable_boseJuttner_of_temp_neg`,
  `Papers.arxiv_2104_13405.boseJuttner_zero_neg_of_chemPot_pos`,
  `Papers.arxiv_2104_13405.not_continuousAt_boseJuttner_zero_of_chemPot_zero`.
* **Comoving frame alignment from covariant cancellation**:
  `Papers.arxiv_2104_13405.integral_coord_eq_zero_of_cancellation`,
  `Papers.arxiv_2104_13405.maxwellJuttner_velocity_eq_landauLifshitz`,
  `Papers.arxiv_2104_13405.boseJuttner_velocity_eq_landauLifshitz`.
* **Unspecialized Jüttner determination (Lemmas 2.1 and 2.2)**:
  `Papers.arxiv_2104_13405.maxwellJuttner_eq_mbEquilibrium_of_frame_cancellation`,
  `Papers.arxiv_2104_13405.existsUnique_maxwellJuttner_frame_of_cancellation`,
  `Papers.arxiv_2104_13405.boseJuttner_eq_boseEquilibrium_of_frame_cancellation`,
  `Papers.arxiv_2104_13405.existsUnique_boseJuttner_frame_of_cancellation`.

## Source correspondence

From Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun, *Relativistic BGK model for massless particles
in the FLRW spacetime* (`arXiv:2104.13405`, Section 2):

* Arbitrary future-directed unit timelike four-velocity `U_E` (`lines 70, 153–160`):
  `exists_noncomoving_timelike_integrable_witness`, `integrable_maxwellJuttner`,
  `integrable_boseJuttner`.
* Implicit parameter restrictions `0 < T_E` and `μ_E < 0` (`c = -μ_E / T_E > 0`, lines 70,
  153–160, 269, 282): `not_integrable_maxwellJuttner_of_temp_nonpos`, `boseJuttner_temp_zero`,
  `exists_boseJuttner_neg_of_temp_neg`, `not_integrable_boseJuttner_of_temp_neg`,
  `boseJuttner_zero_neg_of_chemPot_pos`, `not_continuousAt_boseJuttner_zero_of_chemPot_zero`.
* `` and `` (lines 204–207, 228–232):
  `integral_coord_eq_zero_of_cancellation`, `maxwellJuttner_velocity_eq_landauLifshitz`,
  `boseJuttner_velocity_eq_landauLifshitz`.
* `` (lines 210–242):
  `maxwellJuttner_eq_mbEquilibrium_of_frame_cancellation`,
  `existsUnique_maxwellJuttner_frame_of_cancellation`.
* `` (lines 244–334):
  `boseJuttner_eq_boseEquilibrium_of_frame_cancellation`,
  `existsUnique_boseJuttner_frame_of_cancellation`.

## Formalization Notes

None. The source paper implicitly requires `0 < T_E` (for both statistics) and `μ_E < 0`
(matching `0 < c = -μ_E / T_E` in Lemma 2.2 for Bose–Einstein statistics); the obstruction
theorems in this module prove that the totalized Lean formulas fail integrability, positivity, or
continuity at `v = 0` whenever `T_E ≤ 0` or `μ_E ≥ 0`.
-/

public section

namespace Papers.arxiv_2104_13405

open MeasureTheory

private def spatialVelocity (U_E : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ U_E i.succ)

@[simp]
private lemma spatialVelocity_apply (U_E : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    spatialVelocity U_E i = U_E i.succ := rfl

private lemma spatialVelocity_norm_sq (U_E : EuclideanSpace ℝ (Fin 4)) :
    ‖spatialVelocity U_E‖ ^ 2 = ∑ i : Fin 3, U_E i.succ * U_E i.succ := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [spatialVelocity_apply, sq]

private lemma spatialNorm_lt_div_of_timelike {R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R) (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    ‖spatialVelocity U_E‖ < U_E 0 / R := by
  rw [flrwMetric_apply, ← spatialVelocity_norm_sq] at hU
  have hsq : (R * ‖spatialVelocity U_E‖) ^ 2 < (U_E 0) ^ 2 := by nlinarith
  have hlt : R * ‖spatialVelocity U_E‖ < U_E 0 := by nlinarith [norm_nonneg (spatialVelocity U_E)]
  exact (lt_div_iff₀ hR).mpr (by linarith)

private lemma neg_fourMomentum_dot_eq {R : ℝ} (hR : 0 < R) (U_E : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) =
      (U_E 0 / R) * ‖v‖ - inner ℝ (spatialVelocity U_E) v := by
  rw [Fin.sum_univ_succ, covariantFourMomentum_zero, PiLp.inner_apply]
  have hsp : (∑ i : Fin 3, U_E i.succ * covariantFourMomentum R v i.succ) =
      ∑ i : Fin 3, v i * spatialVelocity U_E i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariantFourMomentum_succ, spatialVelocity_apply, mul_comm]
  rw [hsp]
  simp only [RCLike.inner_apply, conj_trivial]
  field_simp [hR.ne']
  ring

private lemma neg_fourMomentum_dot_lower_bound {R : ℝ} (hR : 0 < R)
    (U_E : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    (U_E 0 / R - ‖spatialVelocity U_E‖) * ‖v‖ ≤
      -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) := by
  rw [neg_fourMomentum_dot_eq hR U_E v]
  have hcs : inner ℝ (spatialVelocity U_E) v ≤ ‖spatialVelocity U_E‖ * ‖v‖ :=
    real_inner_le_norm (spatialVelocity U_E) v
  nlinarith

private lemma neg_fourMomentum_dot_upper_bound {R : ℝ} (hR : 0 < R)
    (U_E : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) ≤
      (U_E 0 / R + ‖spatialVelocity U_E‖) * ‖v‖ := by
  rw [neg_fourMomentum_dot_eq hR U_E v]
  have hcs : -(inner ℝ (spatialVelocity U_E) v) ≤ ‖spatialVelocity U_E‖ * ‖v‖ := by
    simpa [inner_neg_right, norm_neg] using real_inner_le_norm (spatialVelocity U_E) (-v)
  nlinarith

private lemma fourMomentum_dot_zero (R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4)) :
    (∑ α : Fin 4, U_E α * covariantFourMomentum R 0 α) = 0 := by
  rw [Fin.sum_univ_succ]
  simp [covariantFourMomentum_zero, covariantFourMomentum_succ]

private lemma continuous_fourMomentum_dot (R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4)) :
    Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
      ∑ α : Fin 4, U_E α * covariantFourMomentum R v α := by
  simp_rw [Fin.sum_univ_succ, covariantFourMomentum_zero, covariantFourMomentum_succ]
  fun_prop

private lemma volume_compl_closedBall_not_lt_top (R₀ : ℝ) :
    ¬ (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.closedBall 0 R₀)ᶜ < ⊤ := by
  intro hcompl
  have hcb : (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.closedBall 0 R₀) < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀).measure_lt_top
  have huniv_lt : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ < ⊤ := by
    have hunion : (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        Metric.closedBall 0 R₀ ∪ (Metric.closedBall 0 R₀)ᶜ := by
      intro v _; exact em _
    exact lt_of_le_of_lt (measure_mono hunion)
      (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hcb, hcompl⟩))
  have hv1_pos :
      0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hv1_lt :
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.ball 0 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).measure_lt_top
  let v1 : ℝ :=
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.ball 0 1)).toReal
  have hv1_real_pos : 0 < v1 := ENNReal.toReal_pos hv1_pos.ne' hv1_lt.ne
  let r : ℝ := max 1 (((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal / v1 + 1)
  have hr_ge_one : 1 ≤ r := le_max_left _ _
  have hr_nonneg : 0 ≤ r := zero_le_one.trans hr_ge_one
  have hball_le :
      ENNReal.ofReal (r ^ 3) * (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.ball 0 1) ≤
        (volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ := by
    have hball := MeasureTheory.Measure.addHaar_ball
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (0 : EuclideanSpace ℝ (Fin 3)) hr_nonneg
    rw [finrank_euclideanSpace_fin] at hball
    rw [← hball]
    exact measure_mono (Set.subset_univ _)
  have hreal_le :
      r ^ 3 * v1 ≤ ((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal := by
    have htoReal := ENNReal.toReal_mono huniv_lt.ne hball_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_nonneg 3)] at htoReal
    exact htoReal
  have hr_pow : r ≤ r ^ 3 := le_self_pow₀ hr_ge_one (by norm_num)
  have hr_gt : ((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal / v1 < r := by
    have h1 : ((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal / v1 <
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal / v1 + 1 := by linarith
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  have hgt : ((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal < r ^ 3 * v1 := by
    calc ((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal
        = (((volume : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ).toReal / v1) * v1 := by
          field_simp [hv1_real_pos.ne']
      _ < r * v1 := mul_lt_mul_of_pos_right hr_gt hv1_real_pos
      _ ≤ r ^ 3 * v1 := mul_le_mul_of_nonneg_right hr_pow hv1_real_pos.le
  linarith

private lemma not_integrableOn_compl_closedBall_const {c : ℝ} (hc : c ≠ 0) (R₀ : ℝ) :
    ¬ IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) (Metric.closedBall 0 R₀)ᶜ := by
  intro hint
  have hconst := (MeasureTheory.integrableOn_const_iff (C := c)).mp hint
  rcases hconst with hc0 | hfin
  · exact hc (by simpa [eNorm_eq_zero] using hc0)
  · exact volume_compl_closedBall_not_lt_top R₀ hfin

private lemma integrable_coord_mul_of_norm_mul {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable (fun v ↦ ‖v‖ * f v)) (i : Fin 3) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * f v) := by
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
  · have hproj : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    have hinv : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖⁻¹) volume :=
      continuous_norm.measurable.inv.aestronglyMeasurable
    have hfv : AEStronglyMeasurable f volume := by
      have hdiv : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖⁻¹ * (‖v‖ * f v)) =ᵐ[volume] f := by
        filter_upwards [ae_ne_zero_three] with v hv
        field_simp [norm_ne_zero_iff.mpr hv]
      exact (hinv.mul hf.aestronglyMeasurable).congr hdiv
    exact hproj.mul hfv
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
      (abs_nonneg (f v))

/-! ### Timelike Four-Velocity Decay and Integrability -/

/-- Continuity of `maxwellJuttner μ_E T_E R U_E` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_maxwellJuttner (μ_E T_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4)) :
    Continuous (maxwellJuttner μ_E T_E R U_E) := by
  have hfun : maxwellJuttner μ_E T_E R U_E = fun v : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (μ_E / T_E + (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) := by
    ext v; exact maxwellJuttner_apply μ_E T_E R U_E v
  rw [hfun]
  exact Real.continuous_exp.comp
    (continuous_const.add ((continuous_fourMomentum_dot R U_E).div_const T_E))

private lemma fourMomentum_dot_div_le {T_E R : ℝ} (hR : 0 < R) (hTE : 0 < T_E)
    (U_E : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E ≤
      -(((U_E 0 / R - ‖spatialVelocity U_E‖) / T_E) * ‖v‖) := by
  have hlb := neg_fourMomentum_dot_lower_bound hR U_E v
  rw [div_le_iff₀ hTE]
  calc
    ∑ β : Fin 4, U_E β * covariantFourMomentum R v β
        ≤ -((U_E 0 / R - ‖spatialVelocity U_E‖) * ‖v‖) := by linarith
    _ = -(((U_E 0 / R - ‖spatialVelocity U_E‖) / T_E) * ‖v‖) * T_E := by
        field_simp [hTE.ne']

/-- Integrability of `maxwellJuttner μ_E T_E R U_E` for a future-directed unit timelike
four-velocity `U_E` (`0 < R`, `0 < T_E`). -/
theorem integrable_maxwellJuttner {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R) (hTE : 0 < T_E)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    Integrable (maxwellJuttner μ_E T_E R U_E) := by
  let α : ℝ := (U_E 0 / R - ‖spatialVelocity U_E‖) / T_E
  have hα : 0 < α := div_pos (sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)) hTE
  have hdom := (integrable_exp_neg_norm_div (inv_pos.mpr hα)).const_mul (Real.exp (μ_E / T_E))
  refine hdom.mono' (continuous_maxwellJuttner μ_E T_E R U_E).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [maxwellJuttner_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdiv := fourMomentum_dot_div_le hR hTE U_E v
  have hinv : -‖v‖ / α⁻¹ = -(α * ‖v‖) := by
    rw [div_inv_eq_mul, neg_mul, mul_comm]
  linarith

/-- Integrability of `v ↦ ‖v‖ * maxwellJuttner μ_E T_E R U_E v` for a future-directed unit
timelike four-velocity `U_E` (`0 < R`, `0 < T_E`). -/
theorem integrable_norm_mul_maxwellJuttner {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R) (hTE : 0 < T_E)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * maxwellJuttner μ_E T_E R U_E v) := by
  let α : ℝ := (U_E 0 / R - ‖spatialVelocity U_E‖) / T_E
  have hα : 0 < α := div_pos (sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)) hTE
  have hdom :=
    (integrable_norm_mul_exp_neg_norm_div (inv_pos.mpr hα)).const_mul (Real.exp (μ_E / T_E))
  refine hdom.mono'
    (continuous_norm.mul (continuous_maxwellJuttner μ_E T_E R U_E)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [maxwellJuttner_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (Real.exp_pos _).le)]
  have hdiv := fourMomentum_dot_div_le hR hTE U_E v
  have hexp : Real.exp (μ_E / T_E + (∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E) ≤
      Real.exp (μ_E / T_E) * Real.exp (-‖v‖ / α⁻¹) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hinv : -‖v‖ / α⁻¹ = -(α * ‖v‖) := by rw [div_inv_eq_mul, neg_mul, mul_comm]
    linarith
  calc ‖v‖ * Real.exp (μ_E / T_E + (∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E)
      ≤ ‖v‖ * (Real.exp (μ_E / T_E) * Real.exp (-‖v‖ / α⁻¹)) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg v)
    _ = Real.exp (μ_E / T_E) * (‖v‖ * Real.exp (-‖v‖ / α⁻¹)) := by ring

/-- Integrability of spatial momentum moments `v ↦ v i * maxwellJuttner μ_E T_E R U_E v` for a
future-directed unit timelike four-velocity `U_E` (`0 < R`, `0 < T_E`). -/
theorem integrable_coord_mul_maxwellJuttner {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R) (hTE : 0 < T_E)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) (i : Fin 3) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * maxwellJuttner μ_E T_E R U_E v) :=
  integrable_coord_mul_of_norm_mul (integrable_norm_mul_maxwellJuttner hR hTE hU hU0) i

private lemma boseJuttner_exponent_lower_bound {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 < -μ_E / T_E + ((U_E 0 / R - ‖spatialVelocity U_E‖) / T_E) * ‖v‖ ∧
      -μ_E / T_E + ((U_E 0 / R - ‖spatialVelocity U_E‖) / T_E) * ‖v‖ ≤
        -μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E := by
  have hc : 0 < -μ_E / T_E := div_pos (neg_pos.mpr hμ) hTE
  have hα : 0 < (U_E 0 / R - ‖spatialVelocity U_E‖) / T_E :=
    div_pos (sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)) hTE
  refine ⟨add_pos_of_pos_of_nonneg hc (mul_nonneg hα.le (norm_nonneg v)), ?_⟩
  have hlb := neg_fourMomentum_dot_lower_bound hR U_E v
  have hdiv : ((U_E 0 / R - ‖spatialVelocity U_E‖) / T_E) * ‖v‖ ≤
      -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlb hTE.le
  linarith [show -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E =
      -((∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) by ring]

/-- Strict positivity of `boseJuttner μ_E T_E R U_E v` for `μ_E < 0`, `0 < T_E`, `0 < R`, and
a future-directed unit timelike four-velocity `U_E`. -/
theorem boseJuttner_pos {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 < boseJuttner μ_E T_E R U_E v := by
  obtain ⟨hpos, hle⟩ := boseJuttner_exponent_lower_bound hμ hTE hR hU hU0 v
  rw [boseJuttner_apply]
  have hexp : 1 < Real.exp
      (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) :=
    Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hpos hle)
  exact div_pos zero_lt_one (sub_pos.mpr hexp)

/-- Continuity of `boseJuttner μ_E T_E R U_E` for `μ_E < 0`, `0 < T_E`, `0 < R`, and a
future-directed unit timelike four-velocity `U_E`. -/
theorem continuous_boseJuttner {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    Continuous (boseJuttner μ_E T_E R U_E) := by
  have hfun : boseJuttner μ_E T_E R U_E = fun v : EuclideanSpace ℝ (Fin 3) ↦
      1 / (Real.exp
        (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) - 1) := by
    ext v; exact boseJuttner_apply μ_E T_E R U_E v
  rw [hfun]
  refine Continuous.div continuous_const ?_ fun v ↦ ?_
  · exact (Real.continuous_exp.comp
      (continuous_const.sub
        ((continuous_fourMomentum_dot R U_E).div_const T_E))).sub continuous_const
  · obtain ⟨hpos, hle⟩ := boseJuttner_exponent_lower_bound hμ hTE hR hU hU0 v
    exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hpos hle)).ne'

/-- Integrability of `boseJuttner μ_E T_E R U_E` for `μ_E < 0`, `0 < T_E`, `0 < R`, and a
future-directed unit timelike four-velocity `U_E`. -/
theorem integrable_boseJuttner {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    Integrable (boseJuttner μ_E T_E R U_E) := by
  let c0 : ℝ := -μ_E / T_E
  let γ0 : ℝ := (U_E 0 / R - ‖spatialVelocity U_E‖) / T_E
  have hc0 : 0 < c0 := div_pos (neg_pos.mpr hμ) hTE
  have hγ0 : 0 < γ0 := div_pos (sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)) hTE
  refine (integrable_boseProfile hc0 hγ0).mono'
    (continuous_boseJuttner hμ hTE hR hU hU0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  obtain ⟨hpos, hle⟩ := boseJuttner_exponent_lower_bound hμ hTE hR hU hU0 v
  rw [Real.norm_of_nonneg (boseJuttner_pos hμ hTE hR hU hU0 v).le,
    boseJuttner_apply, boseProfile_apply]
  have hden : 0 < Real.exp (c0 + γ0 * ‖v‖) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  exact one_div_le_one_div_of_le hden (sub_le_sub_right (Real.exp_le_exp.mpr hle) 1)

/-- Integrability of `v ↦ ‖v‖ * boseJuttner μ_E T_E R U_E v` for `μ_E < 0`, `0 < T_E`, `0 < R`,
and a future-directed unit timelike four-velocity `U_E`. -/
theorem integrable_norm_mul_boseJuttner {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseJuttner μ_E T_E R U_E v) := by
  let c0 : ℝ := -μ_E / T_E
  let γ0 : ℝ := (U_E 0 / R - ‖spatialVelocity U_E‖) / T_E
  have hc0 : 0 < c0 := div_pos (neg_pos.mpr hμ) hTE
  have hγ0 : 0 < γ0 := div_pos (sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)) hTE
  refine (integrable_norm_mul_boseProfile hc0 hγ0).mono'
    (continuous_norm.mul (continuous_boseJuttner hμ hTE hR hU hU0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  obtain ⟨hpos, hle⟩ := boseJuttner_exponent_lower_bound hμ hTE hR hU hU0 v
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (boseJuttner_pos hμ hTE hR hU hU0 v).le),
    boseJuttner_apply, boseProfile_apply]
  have hden : 0 < Real.exp (c0 + γ0 * ‖v‖) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hden (sub_le_sub_right (Real.exp_le_exp.mpr hle) 1)) (norm_nonneg v)

/-- Integrability of spatial momentum moments `v ↦ v i * boseJuttner μ_E T_E R U_E v` for
`μ_E < 0`, `0 < T_E`, `0 < R`, and a future-directed unit timelike four-velocity `U_E`. -/
theorem integrable_coord_mul_boseJuttner {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) (i : Fin 3) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * boseJuttner μ_E T_E R U_E v) :=
  integrable_coord_mul_of_norm_mul (integrable_norm_mul_boseJuttner hμ hTE hR hU hU0) i

/-! ### Comoving Frame Alignment from Covariant Cancellation -/

/-- Under the spatial covariant cancellation conditions (`β = i.succ`) against an isotropic
distribution `F` with integrable first radial moment, every spatial first moment `∫ v, v i * J v`
vanishes (`0 < R`). -/
theorem integral_coord_eq_zero_of_cancellation {R : ℝ} {J F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hF_iso : IsIsotropicDist F) (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hJv_int : Integrable (fun v ↦ ‖v‖ * J v))
    (hcancel : SatisfiesCovariantCancellation R J F) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * J v = 0 := by
  have hspatial := ((satisfiesCovariantCancellation_det_iff hR.le J F).mp hcancel).2 i.succ
  rw [Fin.sum_univ_succ] at hspatial
  simp only [landauLifshitzVelocity_zero, one_mul, landauLifshitzVelocity_succ, zero_mul,
    Finset.sum_const_zero, add_zero] at hspatial
  have hμi : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∑ μ : Fin 4, flrwInvMetricMatrix R μ i.succ * covariantFourMomentum R v μ) =
        (R ^ 2)⁻¹ * v i := by
    intro v
    rw [Fin.sum_univ_succ]
    simp only [flrwInvMetricMatrix_apply_ne _ (Fin.succ_ne_zero i).symm, zero_mul, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [flrwInvMetricMatrix_apply_ne _ (fun e ↦ hj (Fin.succ_inj.mp e)), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      covariantFourMomentum R v 0 *
        (∑ μ : Fin 4, flrwInvMetricMatrix R μ i.succ * covariantFourMomentum R v μ) *
        (J v - F v) / (R ^ 3 * covariantFourMomentum R v 0)) =
      fun v ↦ (R ^ 5)⁻¹ * (v i * J v - v i * F v) := by
    ext v
    rw [hμi v]
    by_cases hv : v = 0
    · simp [hv]
    · have hv0 : covariantFourMomentum R v 0 ≠ 0 := by
        rw [covariantFourMomentum_zero]
        exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hR.ne')) (norm_ne_zero_iff.mpr hv)
      field_simp [hR.ne', hv0]
  have hJi : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * J v) :=
    integrable_coord_mul_of_norm_mul hJv_int i
  have hFi : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * F v) :=
    integrable_coord_mul_of_norm_mul hFv_int i
  rw [hpt, integral_const_mul, integral_sub hJi hFi,
    integral_spatial_isotropic_eq_zero hF_iso i, sub_zero] at hspatial
  exact mul_eq_zero.mp hspatial |>.resolve_left (inv_ne_zero (pow_ne_zero 5 hR.ne'))

private lemma velocity_eq_landauLifshitz_of_odd_antitone {R : ℝ}
    {J : EuclideanSpace ℝ (Fin 3) → ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0)
    (hJ_cont : Continuous J) (hJv_int : Integrable (fun v ↦ ‖v‖ * J v))
    (hJ_coord : ∀ i : Fin 3, ∫ v : EuclideanSpace ℝ (Fin 3), v i * J v = 0)
    (hmono : ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ inner ℝ (spatialVelocity U_E) v → J (-v) ≤ J v)
    (hstrict : spatialVelocity U_E ≠ 0 →
      J (-(spatialVelocity U_E)) < J (spatialVelocity U_E)) :
    U_E = landauLifshitzVelocity := by
  let u := spatialVelocity U_E
  have hint_term : ∀ i : Fin 3,
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ u i * (v i * J v)) :=
    fun i ↦ (integrable_coord_mul_of_norm_mul hJv_int i).const_mul (u i)
  have hsum_eq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u v * J v) =
      fun v ↦ ∑ i : Fin 3, u i * (v i * J v) := by
    ext v
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h1 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u v * J v) := by
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hint_term i
  have hint_pos : ∫ v : EuclideanSpace ℝ (Fin 3), inner ℝ u v * J v = 0 := by
    rw [hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hJ_coord i, mul_zero]
  let negEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.neg ℝ
  have hodd : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ u (negEquiv v) * J (negEquiv v)) =
      fun v ↦ -(inner ℝ u v * J (-v)) := by
    ext v
    change inner ℝ u (-v) * J (-v) = -(inner ℝ u v * J (-v))
    rw [inner_neg_right, neg_mul]
  have hint_neg : ∫ v : EuclideanSpace ℝ (Fin 3), inner ℝ u v * J (-v) = 0 := by
    have heq := negEquiv.measurePreserving.integral_comp'
      (f := negEquiv.toMeasurableEquiv) (fun v ↦ inner ℝ u v * J v)
    change (∫ v : EuclideanSpace ℝ (Fin 3), inner ℝ u (negEquiv v) * J (negEquiv v)) =
      ∫ v : EuclideanSpace ℝ (Fin 3), inner ℝ u v * J v at heq
    rw [hodd, integral_neg, hint_pos] at heq
    linarith
  have h2 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u v * J (-v)) := by
    have hcomp := (negEquiv.measurePreserving.integrable_comp_emb
      negEquiv.toMeasurableEquiv.measurableEmbedding).mpr h1
    change Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ u (negEquiv v) * J (negEquiv v)) volume at hcomp
    rw [hodd] at hcomp
    simpa using hcomp.neg
  have hsub : (fun v : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u v * (J v - J (-v))) =
      fun v ↦ inner ℝ u v * J v - inner ℝ u v * J (-v) := by
    ext v; ring
  have hint_diff : ∫ v : EuclideanSpace ℝ (Fin 3), inner ℝ u v * (J v - J (-v)) = 0 := by
    rw [hsub, integral_sub h1 h2, hint_pos, hint_neg, sub_zero]
  have hint_g : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u v * (J v - J (-v))) := by
    rw [hsub]
    exact h1.sub h2
  have hnn : ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ inner ℝ u v * (J v - J (-v)) := by
    intro v
    rcases le_total 0 (inner ℝ u v) with hv | hv
    · exact mul_nonneg hv (sub_nonneg.mpr (hmono v hv))
    · have hv' : 0 ≤ inner ℝ u (-v) := by rw [inner_neg_right]; linarith
      have hle := hmono (-v) hv'
      rw [neg_neg] at hle
      exact mul_nonneg_of_nonpos_of_nonpos hv (sub_nonpos.mpr hle)
  have hae_zero := (integral_eq_zero_iff_of_nonneg hnn hint_g).mp hint_diff
  have hcont_g : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u v * (J v - J (-v))) :=
    (continuous_const.inner continuous_id).mul (hJ_cont.sub (hJ_cont.comp continuous_neg))
  have hzero_all : ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ u v * (J v - J (-v)) = 0 :=
    fun v ↦ congrFun (hcont_g.ae_eq_iff_eq volume continuous_zero |>.mp hae_zero) v
  have hu_zero : u = 0 := by
    by_contra hu_ne
    have hgu := hzero_all u
    have hpos_ip : 0 < inner ℝ u u := real_inner_self_pos.mpr hu_ne
    have hpos_diff : 0 < J u - J (-u) := sub_pos.mpr (hstrict hu_ne)
    exact (mul_pos hpos_ip hpos_diff).ne' hgu
  have hU_succ : ∀ i : Fin 3, U_E i.succ = 0 := fun i ↦ by
    have hcoord := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp) hu_zero) i
    simpa [u] using hcoord
  rw [flrwMetric_apply] at hU
  simp_rw [hU_succ] at hU
  simp only [mul_zero, Finset.sum_const_zero, add_zero, neg_inj] at hU
  have hU0_sq : U_E 0 ^ 2 = 1 := by linarith [sq (U_E 0)]
  have hU0_eq : U_E 0 = 1 := by nlinarith
  ext α
  refine Fin.cases ?_ (fun i ↦ ?_) α
  · rw [hU0_eq, landauLifshitzVelocity_zero]
  · rw [hU_succ i, landauLifshitzVelocity_succ]

/-- For `0 < R`, `0 < T_E`, a future-directed unit timelike four-velocity `U_E`, and an
isotropic distribution `F` with integrable first radial moment, covariant cancellation for
`maxwellJuttner μ_E T_E R U_E` against `F` forces `U_E = landauLifshitzVelocity`. -/
theorem maxwellJuttner_velocity_eq_landauLifshitz {μ_E T_E R : ℝ}
    {U_E : EuclideanSpace ℝ (Fin 4)} {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hTE : 0 < T_E)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0)
    (hF_iso : IsIsotropicDist F) (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hcancel : SatisfiesCovariantCancellation R (maxwellJuttner μ_E T_E R U_E) F) :
    U_E = landauLifshitzVelocity := by
  refine velocity_eq_landauLifshitz_of_odd_antitone hU hU0
    (continuous_maxwellJuttner μ_E T_E R U_E)
    (integrable_norm_mul_maxwellJuttner hR hTE hU hU0)
    (integral_coord_eq_zero_of_cancellation hR hF_iso hFv_int
      (integrable_norm_mul_maxwellJuttner hR hTE hU hU0) hcancel) ?_ ?_
  · intro v hv
    rw [maxwellJuttner_apply, maxwellJuttner_apply, Real.exp_le_exp]
    have hneg : -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-v) α) =
        (U_E 0 / R) * ‖v‖ + inner ℝ (spatialVelocity U_E) v := by
      rw [neg_fourMomentum_dot_eq hR U_E (-v), norm_neg, inner_neg_right, sub_neg_eq_add]
    have hpos : -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) =
        (U_E 0 / R) * ‖v‖ - inner ℝ (spatialVelocity U_E) v :=
      neg_fourMomentum_dot_eq hR U_E v
    have hdot : (∑ α : Fin 4, U_E α * covariantFourMomentum R (-v) α) ≤
        ∑ α : Fin 4, U_E α * covariantFourMomentum R v α := by linarith
    have hdiv := div_le_div_of_nonneg_right hdot hTE.le
    linarith
  · intro hu_ne
    rw [maxwellJuttner_apply, maxwellJuttner_apply, Real.exp_lt_exp]
    let u := spatialVelocity U_E
    have hneg : -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-u) α) =
        (U_E 0 / R) * ‖u‖ + inner ℝ u u := by
      rw [neg_fourMomentum_dot_eq hR U_E (-u), norm_neg, inner_neg_right, sub_neg_eq_add]
    have hpos : -(∑ α : Fin 4, U_E α * covariantFourMomentum R u α) =
        (U_E 0 / R) * ‖u‖ - inner ℝ u u :=
      neg_fourMomentum_dot_eq hR U_E u
    have hip : 0 < inner ℝ u u := real_inner_self_pos.mpr hu_ne
    have hdot : (∑ α : Fin 4, U_E α * covariantFourMomentum R (-u) α) <
        ∑ α : Fin 4, U_E α * covariantFourMomentum R u α := by linarith
    have hdiv := div_lt_div_of_pos_right hdot hTE
    linarith

/-- For `μ_E < 0`, `0 < T_E`, `0 < R`, a future-directed unit timelike four-velocity `U_E`, and
an isotropic distribution `F` with integrable first radial moment, covariant cancellation for
`boseJuttner μ_E T_E R U_E` against `F` forces `U_E = landauLifshitzVelocity`. -/
theorem boseJuttner_velocity_eq_landauLifshitz {μ_E T_E R : ℝ}
    {U_E : EuclideanSpace ℝ (Fin 4)} {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0)
    (hF_iso : IsIsotropicDist F) (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hcancel : SatisfiesCovariantCancellation R (boseJuttner μ_E T_E R U_E) F) :
    U_E = landauLifshitzVelocity := by
  refine velocity_eq_landauLifshitz_of_odd_antitone hU hU0
    (continuous_boseJuttner hμ hTE hR hU hU0)
    (integrable_norm_mul_boseJuttner hμ hTE hR hU hU0)
    (integral_coord_eq_zero_of_cancellation hR hF_iso hFv_int
      (integrable_norm_mul_boseJuttner hμ hTE hR hU hU0) hcancel) ?_ ?_
  · intro v hv
    rw [boseJuttner_apply, boseJuttner_apply]
    obtain ⟨hpos, hle⟩ := boseJuttner_exponent_lower_bound hμ hTE hR hU hU0 v
    have hden_pos : 0 < Real.exp
        (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hpos hle))
    have hneg : -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-v) α) =
        (U_E 0 / R) * ‖v‖ + inner ℝ (spatialVelocity U_E) v := by
      rw [neg_fourMomentum_dot_eq hR U_E (-v), norm_neg, inner_neg_right, sub_neg_eq_add]
    have hpos_v : -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) =
        (U_E 0 / R) * ‖v‖ - inner ℝ (spatialVelocity U_E) v :=
      neg_fourMomentum_dot_eq hR U_E v
    have hexp_le : -μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E ≤
        -μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R (-v) α) / T_E := by
      have hdot : -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) ≤
          -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-v) α) := by linarith
      have hdiv := div_le_div_of_nonneg_right hdot hTE.le
      linarith [show -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E =
          -((∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) by ring,
        show -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-v) α) / T_E =
          -((∑ α : Fin 4, U_E α * covariantFourMomentum R (-v) α) / T_E) by ring]
    exact one_div_le_one_div_of_le hden_pos (sub_le_sub_right (Real.exp_le_exp.mpr hexp_le) 1)
  · intro hu_ne
    rw [boseJuttner_apply, boseJuttner_apply]
    let u := spatialVelocity U_E
    obtain ⟨hpos, hle⟩ := boseJuttner_exponent_lower_bound hμ hTE hR hU hU0 u
    have hden_pos : 0 < Real.exp
        (-μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R u α) / T_E) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hpos hle))
    have hneg : -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-u) α) =
        (U_E 0 / R) * ‖u‖ + inner ℝ u u := by
      rw [neg_fourMomentum_dot_eq hR U_E (-u), norm_neg, inner_neg_right, sub_neg_eq_add]
    have hpos_u : -(∑ α : Fin 4, U_E α * covariantFourMomentum R u α) =
        (U_E 0 / R) * ‖u‖ - inner ℝ u u :=
      neg_fourMomentum_dot_eq hR U_E u
    have hip : 0 < inner ℝ u u := real_inner_self_pos.mpr hu_ne
    have hdot : -(∑ α : Fin 4, U_E α * covariantFourMomentum R u α) <
        -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-u) α) := by linarith
    have hexp_lt : -μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R u α) / T_E <
        -μ_E / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R (-u) α) / T_E := by
      have hdiv := div_lt_div_of_pos_right hdot hTE
      linarith [show -(∑ α : Fin 4, U_E α * covariantFourMomentum R u α) / T_E =
          -((∑ α : Fin 4, U_E α * covariantFourMomentum R u α) / T_E) by ring,
        show -(∑ α : Fin 4, U_E α * covariantFourMomentum R (-u) α) / T_E =
          -((∑ α : Fin 4, U_E α * covariantFourMomentum R (-u) α) / T_E) by ring]
    exact one_div_lt_one_div_of_lt hden_pos (sub_lt_sub_right (Real.exp_lt_exp.mpr hexp_lt) 1)

/-! ### Unspecialized Jüttner Equilibrium Determination -/

/-- Any Maxwell–Boltzmann Jüttner distribution with future-directed unit timelike velocity `U_E`
and `0 < T_E` satisfying covariant cancellation against an isotropic distribution `F` equals
`mbEquilibrium (distDensity F) (distTemp F)`. -/
theorem maxwellJuttner_eq_mbEquilibrium_of_frame_cancellation {μ_E T_E R : ℝ}
    {U_E : EuclideanSpace ℝ (Fin 4)} {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hTE : 0 < T_E)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (hcancel : SatisfiesCovariantCancellation R (maxwellJuttner μ_E T_E R U_E) F) :
    maxwellJuttner μ_E T_E R U_E = mbEquilibrium (distDensity F) (distTemp F) := by
  have hU_eq : U_E = landauLifshitzVelocity :=
    maxwellJuttner_velocity_eq_landauLifshitz hR hTE hU hU0 hF_iso hFv_int hcancel
  subst hU_eq
  exact maxwellJuttner_eq_mbEquilibrium_of_cancellation hR hTE hF_iso hF_int hFv_int hρ hT hcancel

/-- Existence and uniqueness of the full equilibrium triple `(U_E, μ_E, T_E)` (future-directed
unit timelike `U_E` and `0 < T_E`) such that `maxwellJuttner μ_E T_E R U_E` satisfies covariant
cancellation against an isotropic distribution `F`. -/
theorem existsUnique_maxwellJuttner_frame_of_cancellation {R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F) :
    ∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
      flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ 0 < q.2.2 ∧
        SatisfiesCovariantCancellation R (maxwellJuttner q.2.1 q.2.2 R q.1) F := by
  obtain ⟨p, ⟨hp2, hcanc⟩, hp_uniq⟩ :=
    existsUnique_maxwellJuttner_of_cancellation hR hF_iso hF_int hFv_int hρ hT
  refine ⟨(landauLifshitzVelocity, p),
    ⟨flrwMetric_landauLifshitzVelocity (fun _ ↦ R) 0,
      by simp [landauLifshitzVelocity_zero], hp2, hcanc⟩, ?_⟩
  rintro ⟨U', μ', T'⟩ ⟨hU', hU'0, hT', hcanc'⟩
  have hU_eq : U' = landauLifshitzVelocity :=
    maxwellJuttner_velocity_eq_landauLifshitz hR hT' hU' hU'0 hF_iso hFv_int hcanc'
  subst hU_eq
  have hp_eq := hp_uniq (μ', T') ⟨hT', hcanc'⟩
  exact Prod.ext rfl hp_eq

/-- Any Bose–Einstein Jüttner distribution with future-directed unit timelike velocity `U_E`,
`μ_E < 0`, and `0 < T_E` satisfying covariant cancellation against an isotropic distribution `F`
equals `boseEquilibrium (distDensity F) (distTemp F)`. -/
theorem boseJuttner_eq_boseEquilibrium_of_frame_cancellation {μ_E T_E R : ℝ}
    {U_E : EuclideanSpace ℝ (Fin 4)} {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ : μ_E < 0) (hTE : 0 < T_E) (hR : 0 < R)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (hcancel : SatisfiesCovariantCancellation R (boseJuttner μ_E T_E R U_E) F) :
    boseJuttner μ_E T_E R U_E = boseEquilibrium (distDensity F) (distTemp F) := by
  have hU_eq : U_E = landauLifshitzVelocity :=
    boseJuttner_velocity_eq_landauLifshitz hμ hTE hR hU hU0 hF_iso hFv_int hcancel
  subst hU_eq
  exact boseJuttner_eq_boseEquilibrium_of_cancellation hμ hTE hR hF_iso hF_int hFv_int hρ hT
    hcancel

/-- Existence and uniqueness of the full equilibrium triple `(U_E, μ_E, T_E)` (future-directed
unit timelike `U_E`, `μ_E < 0`, `0 < T_E`) such that `boseJuttner μ_E T_E R U_E` satisfies
covariant cancellation against an isotropic distribution `F`, under
`distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound`. -/
theorem existsUnique_boseJuttner_frame_of_cancellation {R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (h_hi : distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound) :
    ∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
      flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ q.2.1 < 0 ∧ 0 < q.2.2 ∧
        SatisfiesCovariantCancellation R (boseJuttner q.2.1 q.2.2 R q.1) F := by
  obtain ⟨p, ⟨hp1, hp2, hcanc⟩, hp_uniq⟩ :=
    existsUnique_boseJuttner_of_cancellation hR hF_iso hF_int hFv_int hρ hT h_hi
  refine ⟨(landauLifshitzVelocity, p),
    ⟨flrwMetric_landauLifshitzVelocity (fun _ ↦ R) 0,
      by simp [landauLifshitzVelocity_zero], hp1, hp2, hcanc⟩, ?_⟩
  rintro ⟨U', μ', T'⟩ ⟨hU', hU'0, hμ', hT', hcanc'⟩
  have hU_eq : U' = landauLifshitzVelocity :=
    boseJuttner_velocity_eq_landauLifshitz hμ' hT' hR hU' hU'0 hF_iso hFv_int hcanc'
  subst hU_eq
  have hp_eq := hp_uniq (μ', T') ⟨hμ', hT', hcanc'⟩
  exact Prod.ext rfl hp_eq

/-! ### Sharp Domain Obstructions for `T_E ≤ 0` and `μ_E ≥ 0` -/

/-- Non-integrability of `maxwellJuttner μ_E T_E R U_E` when `T_E ≤ 0` (`0 < R`, future-directed
unit timelike `U_E`), justifying the strict positivity requirement `0 < T_E`. -/
theorem not_integrable_maxwellJuttner_of_temp_nonpos {μ_E T_E R : ℝ}
    {U_E : EuclideanSpace ℝ (Fin 4)} (hR : 0 < R) (hTE : T_E ≤ 0)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    ¬ Integrable (maxwellJuttner μ_E T_E R U_E) := by
  intro hf
  have hα : 0 < U_E 0 / R - ‖spatialVelocity U_E‖ :=
    sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)
  let c : ℝ := Real.exp (μ_E / T_E)
  have hc_pos : 0 < c := Real.exp_pos _
  have hbound : ∀ v : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ ‖maxwellJuttner μ_E T_E R U_E v‖ := by
    intro v
    have hdot_nonpos : (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) ≤ 0 := by
      have hlb := neg_fourMomentum_dot_lower_bound hR U_E v
      have hnn : 0 ≤ (U_E 0 / R - ‖spatialVelocity U_E‖) * ‖v‖ :=
        mul_nonneg hα.le (norm_nonneg v)
      linarith
    have hdiv_nonneg : 0 ≤ (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E :=
      div_nonneg_of_nonpos hdot_nonpos hTE
    have hle : c ≤ maxwellJuttner μ_E T_E R U_E v := by
      rw [maxwellJuttner_apply]
      exact Real.exp_le_exp.mpr (le_add_of_nonneg_right hdiv_nonneg)
    rw [Real.norm_of_nonneg hc_pos.le, Real.norm_of_nonneg (hc_pos.le.trans hle)]
    exact hle
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 0)ᶜ :=
    hf.norm.integrableOn.mono' continuous_const.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  exact not_integrableOn_compl_closedBall_const hc_pos.ne' 0 hint_const

/-- At zero temperature `T_E = 0`, Lean's totalized division collapses `boseJuttner μ_E 0 R U_E`
identically to `0` (violating positivity). -/
theorem boseJuttner_temp_zero (μ_E R : ℝ) (U_E : EuclideanSpace ℝ (Fin 4)) :
    boseJuttner μ_E 0 R U_E = 0 := by
  ext v
  simp [boseJuttner_apply]

private lemma boseJuttner_lt_neg_one_of_temp_neg {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R) (hTE : T_E < 0)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), R₀ ≤ ‖v‖ → boseJuttner μ_E T_E R U_E v < -1 := by
  let α : ℝ := U_E 0 / R - ‖spatialVelocity U_E‖
  have hα : 0 < α := sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)
  let γ : ℝ := α / (-T_E)
  have hγ : 0 < γ := div_pos hα (neg_pos.mpr hTE)
  let R₀ : ℝ := max 0 (-μ_E / T_E) / γ + 1
  have hR₀ : 0 < R₀ := add_pos_of_nonneg_of_pos (div_nonneg (le_max_left _ _) hγ.le) zero_lt_one
  refine ⟨R₀, hR₀, fun v hv ↦ ?_⟩
  have hlb : α * ‖v‖ ≤ -(∑ β : Fin 4, U_E β * covariantFourMomentum R v β) :=
    neg_fourMomentum_dot_lower_bound hR U_E v
  have hdiv : -(∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E ≤ -γ * ‖v‖ := by
    have hle : (-(∑ β : Fin 4, U_E β * covariantFourMomentum R v β)) * T_E⁻¹ ≤
        (α * ‖v‖) * T_E⁻¹ :=
      mul_le_mul_of_nonpos_right hlb (inv_nonpos.mpr hTE.le)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hle
    have heq : (α * ‖v‖) / T_E = -γ * ‖v‖ := by
      dsimp only [γ]
      field_simp [hTE.ne']
    rwa [heq] at hle
  have hexp_arg : -μ_E / T_E - (∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E < 0 := by
    rw [neg_div] at hdiv
    have hmul : γ * R₀ ≤ γ * ‖v‖ := mul_le_mul_of_nonneg_left hv hγ.le
    have hR₀_eq : γ * R₀ = max 0 (-μ_E / T_E) + γ := by
      dsimp only [R₀]
      field_simp [hγ.ne']
    have hmax : -μ_E / T_E ≤ max 0 (-μ_E / T_E) := le_max_right _ _
    linarith
  have hexp_lt : Real.exp
      (-μ_E / T_E - (∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E) < 1 :=
    Real.exp_lt_one_iff.mpr hexp_arg
  have hexp_pos : 0 < Real.exp
      (-μ_E / T_E - (∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E) :=
    Real.exp_pos _
  rw [boseJuttner_apply]
  have hden_neg : Real.exp
      (-μ_E / T_E - (∑ β : Fin 4, U_E β * covariantFourMomentum R v β) / T_E) - 1 < 0 := by
    linarith
  rw [div_lt_iff_of_neg hden_neg]
  linarith

/-- For `T_E < 0` (`0 < R`, future-directed unit timelike `U_E`), `boseJuttner μ_E T_E R U_E`
takes strictly negative values at large momentum. -/
theorem exists_boseJuttner_neg_of_temp_neg {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R) (hTE : T_E < 0)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    ∃ v : EuclideanSpace ℝ (Fin 3), boseJuttner μ_E T_E R U_E v < 0 := by
  obtain ⟨R₀, hR₀, hlt⟩ := boseJuttner_lt_neg_one_of_temp_neg hR hTE hU hU0
  let v₀ : EuclideanSpace ℝ (Fin 3) := R₀ • EuclideanSpace.single (0 : Fin 3) 1
  have hv₀ : R₀ ≤ ‖v₀‖ := by
    simp [v₀, norm_smul, Real.norm_of_nonneg hR₀.le]
  exact ⟨v₀, (hlt v₀ hv₀).trans (by norm_num)⟩

/-- Non-integrability of `boseJuttner μ_E T_E R U_E` when `T_E < 0` (`0 < R`, future-directed unit
timelike `U_E`). -/
theorem not_integrable_boseJuttner_of_temp_neg {μ_E T_E R : ℝ} {U_E : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R) (hTE : T_E < 0)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    ¬ Integrable (boseJuttner μ_E T_E R U_E) := by
  intro hf
  obtain ⟨R₀, _, hlt⟩ := boseJuttner_lt_neg_one_of_temp_neg hR hTE hU hU0
  have hbound : ∀ v ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀)ᶜ,
      ‖(1 : ℝ)‖ ≤ ‖boseJuttner μ_E T_E R U_E v‖ := by
    intro v hv
    have hgt : R₀ < ‖v‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hv
    have hval : boseJuttner μ_E T_E R U_E v < -1 := hlt v hgt.le
    have h1 : 1 ≤ -boseJuttner μ_E T_E R U_E v := by linarith
    rw [norm_one, Real.norm_eq_abs]
    exact h1.trans (neg_le_abs _)
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀)ᶜ :=
    hf.norm.integrableOn.mono' continuous_const.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_closedBall.compl hbound)
  exact not_integrableOn_compl_closedBall_const one_ne_zero R₀ hint_const

/-- For `0 < μ_E` and `0 < T_E`, `boseJuttner μ_E T_E R U_E 0 < 0` (violating nonnegativity). -/
theorem boseJuttner_zero_neg_of_chemPot_pos {μ_E T_E : ℝ} (R : ℝ)
    (U_E : EuclideanSpace ℝ (Fin 4)) (hμ : 0 < μ_E) (hTE : 0 < T_E) :
    boseJuttner μ_E T_E R U_E 0 < 0 := by
  rw [boseJuttner_apply, fourMomentum_dot_zero, zero_div, sub_zero]
  have hneg : -μ_E / T_E < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hμ) hTE
  have hexp : Real.exp (-μ_E / T_E) < 1 := Real.exp_lt_one_iff.mpr hneg
  exact div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hexp)

/-- Condensation boundary singularity at `μ_E = 0`: for `0 < R`, `0 < T_E`, and a future-directed
unit timelike four-velocity `U_E`, `boseJuttner 0 T_E R U_E 0 = 0` yet `boseJuttner 0 T_E R U_E`
is discontinuous at `0` (exhibiting the `‖v‖⁻¹` pole). -/
theorem not_continuousAt_boseJuttner_zero_of_chemPot_zero {T_E R : ℝ}
    {U_E : EuclideanSpace ℝ (Fin 4)} (hR : 0 < R) (hTE : 0 < T_E)
    (hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1) (hU0 : 0 < U_E 0) :
    boseJuttner 0 T_E R U_E 0 = 0 ∧ ¬ ContinuousAt (boseJuttner 0 T_E R U_E) 0 := by
  have hb0 : boseJuttner 0 T_E R U_E 0 = 0 := by
    simp [boseJuttner_apply, fourMomentum_dot_zero]
  refine ⟨hb0, fun hc ↦ ?_⟩
  have hmem : {v : EuclideanSpace ℝ (Fin 3) | boseJuttner 0 T_E R U_E v < 1} ∈
      nhds (0 : EuclideanSpace ℝ (Fin 3)) :=
    hc.tendsto (Iio_mem_nhds (by rw [hb0]; exact zero_lt_one))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hmem
  have hα : 0 < U_E 0 / R - ‖spatialVelocity U_E‖ :=
    sub_pos.mpr (spatialNorm_lt_div_of_timelike hR hU hU0)
  let β : ℝ := (U_E 0 / R + ‖spatialVelocity U_E‖) / T_E
  have hβ : 0 < β :=
    div_pos (add_pos_of_pos_of_nonneg (div_pos hU0 hR) (norm_nonneg _)) hTE
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let t : ℝ := min (δ / 2) (Real.log 2 / (2 * β))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos hlog2 (mul_pos zero_lt_two hβ))
  let v : EuclideanSpace ℝ (Fin 3) := t • EuclideanSpace.single (0 : Fin 3) 1
  have hv_norm : ‖v‖ = t := by
    simp [v, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hv_mem : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
    rw [Metric.mem_ball, dist_zero_right, hv_norm]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hlt1 : boseJuttner 0 T_E R U_E v < 1 := hδ_ball hv_mem
  have hlb := neg_fourMomentum_dot_lower_bound hR U_E v
  have hub := neg_fourMomentum_dot_upper_bound hR U_E v
  have harg_pos : 0 < (-0 / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) := by
    have h1 : 0 < (U_E 0 / R - ‖spatialVelocity U_E‖) * ‖v‖ := by
      rw [hv_norm]; exact mul_pos hα ht_pos
    have h2 : 0 < -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) := lt_of_lt_of_le h1 hlb
    have h3 : 0 < -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E := div_pos h2 hTE
    simpa [sub_eq_add_neg, neg_div] using h3
  have harg_lt : (-0 / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) <
      Real.log 2 := by
    have hdiv : -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E ≤ β * ‖v‖ := by
      rw [div_le_iff₀ hTE]
      calc -(∑ α : Fin 4, U_E α * covariantFourMomentum R v α)
          ≤ (U_E 0 / R + ‖spatialVelocity U_E‖) * ‖v‖ := hub
        _ = β * ‖v‖ * T_E := by
          dsimp only [β]
          field_simp [hTE.ne']
    have hβt : β * t ≤ Real.log 2 / 2 := by
      calc β * t ≤ β * (Real.log 2 / (2 * β)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le
        _ = Real.log 2 / 2 := by field_simp [hβ.ne']
    have hhalf : Real.log 2 / 2 < Real.log 2 := half_lt_self hlog2
    rw [hv_norm] at hdiv
    simpa [sub_eq_add_neg, neg_div] using lt_of_le_of_lt (hdiv.trans hβt) hhalf
  have hexp_gt1 : 1 < Real.exp
      (-0 / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) :=
    Real.one_lt_exp_iff.mpr harg_pos
  have hexp_lt2 : Real.exp
      (-0 / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) < 2 := by
    calc Real.exp (-0 / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E)
        < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr harg_lt
      _ = 2 := Real.exp_log zero_lt_two
  have hden_pos : 0 < Real.exp
      (-0 / T_E - (∑ α : Fin 4, U_E α * covariantFourMomentum R v α) / T_E) - 1 := by linarith
  have hgt1 : 1 < boseJuttner 0 T_E R U_E v := by
    rw [boseJuttner_apply, lt_div_iff₀ hden_pos]
    linarith
  linarith

/-! ### Non-Comoving Unit Timelike Witness -/

/-- Non-vacuity witness for a non-comoving future-directed unit timelike four-velocity: for every
`0 < R`, the four-velocity `(√2, R⁻¹, 0, 0)` satisfies `flrwMetric (fun _ ↦ R) 0 U_E U_E = -1`,
`0 < U_E 0`, and `U_E ≠ landauLifshitzVelocity`, while both `maxwellJuttner (-1) 1 R U_E` and
`boseJuttner (-1) 1 R U_E` are integrable. -/
theorem exists_noncomoving_timelike_integrable_witness {R : ℝ} (hR : 0 < R) :
    ∃ U_E : EuclideanSpace ℝ (Fin 4),
      flrwMetric (fun _ ↦ R) 0 U_E U_E = -1 ∧
      0 < U_E 0 ∧
      U_E ≠ landauLifshitzVelocity ∧
      Integrable (maxwellJuttner (-1) 1 R U_E) ∧
      Integrable (boseJuttner (-1) 1 R U_E) := by
  let U_E : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 (Fin.cons (Real.sqrt 2) (EuclideanSpace.single (0 : Fin 3) R⁻¹))
  have hU0_eq : U_E 0 = Real.sqrt 2 := rfl
  have hU_succ : ∀ i : Fin 3, U_E i.succ = if i = 0 then R⁻¹ else 0 := by
    intro i
    change EuclideanSpace.single (0 : Fin 3) R⁻¹ i = if i = 0 then R⁻¹ else 0
    simp
  have hU : flrwMetric (fun _ ↦ R) 0 U_E U_E = -1 := by
    rw [flrwMetric_apply, hU0_eq]
    simp_rw [hU_succ]
    rw [Fin.sum_univ_three]
    simp only [↓reduceIte, Fin.reduceEq, mul_zero, add_zero]
    rw [Real.mul_self_sqrt zero_le_two]
    field_simp [hR.ne']
    ring
  have hU0 : 0 < U_E 0 := by
    rw [hU0_eq]
    exact Real.sqrt_pos.mpr zero_lt_two
  have hne : U_E ≠ landauLifshitzVelocity := by
    intro heq
    have h0 : U_E 0 = landauLifshitzVelocity 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) heq
    have hsq : U_E 0 ^ 2 = landauLifshitzVelocity 0 ^ 2 := by rw [h0]
    rw [hU0_eq, landauLifshitzVelocity_zero, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  exact ⟨U_E, hU, hU0, hne, integrable_maxwellJuttner hR zero_lt_one hU hU0,
    integrable_boseJuttner (by norm_num : (-1 : ℝ) < 0) zero_lt_one hR hU hU0⟩

end Papers.arxiv_2104_13405

end
