module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Papers.arxiv_2105_05373.MultidimConstraint

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Linear-Constraint Tangent Equality and Non-Degenerate Capture–Recapture Witness

This module strengthens Appendix Section `` (lines 1397–1411 of
`main.tex`) for multidimensional linear expectation constraints
$\Phi(Q)_j = \int f_j\,\mathrm{d}Q$ and furnishes a non-degenerate `ObservedHistory 3` witness:

- Canonical gradient `isCanonicalGradientAt_linearConstraintVec` of `linearConstraintVec f` on
  `probMeasureModel 𝒳`, constructed coordinatewise from `isCanonicalGradientAt_meanFunctional1`.
- Converse tangent inclusion `mem_tangentSet_linearConstraintVec_of_bound`: every a.e.-bounded
  $g \in \mathrm{constrainedTangentSpace}\,(L^2_0(P))\,D$ is realized as the DQM score of the
  linear-tilting path $P_t = (1 + t g) P$.
- Exact finite-space tangent equality `semiparametricTangentSpace_linearConstraintVec_eq`:
  `semiparametricTangentSpace {Q ∈ probMeasureModel 𝒳 | linearConstraintVec f Q = 0} P =
  constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P) D`.
- Concrete `ObservedHistory 3` witness `exists_multidimConstraint_witness_three` simultaneously
  exhibiting exact tangent equality, positive-definite covariance `(l2CovMatrix P D).PosDef`,
  strict tangent inclusion (`⊥ < T < zeroMeanL2 P`), and nontrivial constrained canonical gradient
  projection (`canonicalGradient_constrained_eq`).

## Main declarations

- `Papers.arxiv_2105_05373.linearConstraintVec`,
  `Papers.arxiv_2105_05373.isCanonicalGradientAt_linearConstraintVec`:
  vector-valued linear expectation constraint and its nonparametric canonical gradient.
- `Papers.arxiv_2105_05373.mem_tangentSet_linearConstraintVec_of_bound`,
  `Papers.arxiv_2105_05373.semiparametricTangentSpace_linearConstraintVec_eq`:
  linear-tilting score realization and exact finite-space tangent equality.
- `Papers.arxiv_2105_05373.exists_multidimConstraint_witness_three`: non-degenerate
  `ObservedHistory 3` witness with `(l2CovMatrix P D).PosDef`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Appendix A.3 (lines 1397–1411, Lemma): `linearConstraintVec`,
  `isCanonicalGradientAt_linearConstraintVec`, `mem_tangentSet_linearConstraintVec_of_bound`,
  `semiparametricTangentSpace_linearConstraintVec_eq`, `exists_multidimConstraint_witness_three`.

## Formalization Notes

None beyond those recorded in `MultidimConstraint.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal InnerProductSpace Topology
open Filter Finset MeasureTheory

section LinearConstraintEquality

variable {𝒳 ι : Type*} [MeasurableSpace 𝒳]

/-- Vector-valued linear expectation constraint $\Phi(Q)_j = \int f_j\,\mathrm{d}Q$. -/
noncomputable def linearConstraintVec (f : ι → 𝒳 → ℝ) (Q : Measure 𝒳) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun j ↦ ∫ x, f j x ∂Q

/-- Definitional unfolding of `linearConstraintVec`. -/
lemma linearConstraintVec_def (f : ι → 𝒳 → ℝ) (Q : Measure 𝒳) :
    linearConstraintVec f Q = (EuclideanSpace.equiv ι ℝ).symm fun j ↦ ∫ x, f j x ∂Q := rfl

/-- Coordinate evaluation of `linearConstraintVec`. -/
@[simp, grind =]
theorem linearConstraintVec_apply (f : ι → 𝒳 → ℝ) (Q : Measure 𝒳) (j : ι) :
    (linearConstraintVec f Q).ofLp j = ∫ x, f j x ∂Q := rfl

/-- For any finite tuple of bounded measurable functions $f : \iota \to \mathcal{X} \to \mathbb{R}$,
`linearConstraintVec f` is pathwise differentiable at $P$ relative to `probMeasureModel 𝒳` with
canonical gradient $D_j = \Pi_{L^2_0(P)}(f_j)$. -/
theorem isCanonicalGradientAt_linearConstraintVec [Fintype ι]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {f : ι → 𝒳 → ℝ}
    (hf_meas : ∀ j, Measurable (f j)) (hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, |f j x| ≤ C)
    (hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦
      let ⟨C, hC⟩ := hf_bdd j
      MemLp.of_bound (hf_meas j).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)) :
    IsCanonicalGradientAt (probMeasureModel 𝒳) (linearConstraintVec f) P
      (fun j ↦ (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j))) := by
  refine ⟨fun j ↦ ?_, fun P_path g hg ↦ ?_⟩
  · rw [semiparametricTangentSpace_probMeasureModel]
    exact Submodule.starProjection_apply_mem (zeroMeanL2 P) _
  · have hcoord : ∀ j : ι,
        Tendsto (fun t : ℝ ↦ t⁻¹ * ((∫ x, f j x ∂(P_path t)) - ∫ x, f j x ∂P)) (𝓝[≠] 0)
          (𝓝 ⟪(zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j)), g⟫_ℝ) := by
      intro j
      have hcan := (isCanonicalGradientAt_meanFunctional1 (hf_meas j) (hf_bdd j)
        (hf_memLp j)).2 P_path g hg
      have hp := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto _).comp hcan
      simpa [Function.comp_def, meanFunctional1_apply, gradientOperator_apply_apply,
        smul_eq_mul] using hp
    have hvec : Tendsto
        (fun t : ℝ ↦ (EuclideanSpace.equiv ι ℝ).symm fun j ↦
          t⁻¹ * ((∫ x, f j x ∂(P_path t)) - ∫ x, f j x ∂P)) (𝓝[≠] 0)
        (𝓝 ((EuclideanSpace.equiv ι ℝ).symm fun j ↦
          ⟪(zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j)), g⟫_ℝ)) :=
      ((EuclideanSpace.equiv ι ℝ).symm.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr hcoord)
    exact hvec.congr fun t ↦ by ext j; simp [linearConstraintVec_apply, smul_eq_mul]

private lemma linear_tilt_sqrt_bound {u : ℝ} (hu : 0 ≤ 1 + u) :
    √(1 + u) - 1 - u / 2 = -u ^ 2 / (2 * (√(1 + u) + 1) ^ 2) := by
  have hs : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt hu
  have hden : 2 * (√(1 + u) + 1) ^ 2 ≠ 0 := by positivity [Real.sqrt_nonneg (1 + u)]
  field_simp [hden]
  nlinarith [hs]

/-- Every a.e.-bounded element $g$ of `constrainedTangentSpace (zeroMeanL2 P) D` is realized as
the DQM score of the linear-tilting path $P_t = (1 + t g) P$ inside the linearly constrained
model $\{Q \in \mathrm{probMeasureModel}\,\mathcal{X} \mid \mathrm{linearConstraintVec}\,f\,Q =
0\}$. -/
theorem mem_tangentSet_linearConstraintVec_of_bound
    {P : Measure 𝒳} [IsProbabilityMeasure P] {f : ι → 𝒳 → ℝ}
    (hf_meas : ∀ j, Measurable (f j)) (hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, |f j x| ≤ C)
    (hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦
      let ⟨C, hC⟩ := hf_bdd j
      MemLp.of_bound (hf_meas j).aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x))
    (hP : linearConstraintVec f P = 0) {g : Lp ℝ 2 P}
    (hg : g ∈ constrainedTangentSpace (zeroMeanL2 P)
      (fun j ↦ (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j))))
    (hg_bdd : ∃ B : ℝ, ∀ᵐ x ∂P, |g x| ≤ B) :
    g ∈ tangentSet {Q ∈ probMeasureModel 𝒳 | linearConstraintVec f Q = 0} P := by
  obtain ⟨hg_zm, hg_orth⟩ := mem_constrainedTangentSpace_iff.mp hg
  obtain ⟨B, hB⟩ := hg_bdd
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hB_ae : ∀ᵐ x ∂P, |g x| ≤ B₀ := hB.mono fun x hx ↦ hx.trans (le_max_left B 0)
  let g₀ : 𝒳 → ℝ := fun x ↦ max (-B₀) (min B₀ (g x))
  have hg₀_meas : Measurable g₀ :=
    measurable_const.max (measurable_const.min g.1.measurable)
  have hg₀_bdd : ∀ x : 𝒳, |g₀ x| ≤ B₀ := fun x ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg₀_ae : g₀ =ᵐ[P] g := by
    filter_upwards [hB_ae] with x hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    simp only [g₀, min_eq_right hhi, max_eq_right hlo]
  have hg₀_int : Integrable g₀ P :=
    (integrable_const B₀).mono' hg₀_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg₀_bdd x)
  have hg₀_mean : ∫ x, g₀ x ∂P = 0 := by
    rw [integral_congr_ae hg₀_ae]
    exact mem_zeroMeanL2_iff.mp hg_zm
  have hg₀_orth : ∀ j : ι, ∫ x, f j x * g₀ x ∂P = 0 := by
    intro j
    have hfg_ae : (fun x ↦ f j x * g₀ x) =ᵐ[P] fun x ↦ f j x * g x :=
      hg₀_ae.mono fun x hx ↦ congrArg (f j x * ·) hx
    have h_zero : ⟪(hf_memLp j).toLp (f j) -
        (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j)), g⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hg_zm (Submodule.sub_starProjection_mem_orthogonal _)
    have h_inner : ⟪(hf_memLp j).toLp (f j), g⟫_ℝ = 0 := by
      have h1 := sub_eq_zero.mp (by rwa [inner_sub_left] at h_zero)
      rw [h1, real_inner_comm]
      exact hg_orth j
    rw [L2.inner_def] at h_inner
    rw [integral_congr_ae hfg_ae, ← h_inner]
    refine integral_congr_ae ?_
    filter_upwards [(hf_memLp j).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  let r : ℝ := (2 * (B₀ + 1))⁻¹
  have hr_pos : 0 < r := by positivity
  let P_path : ℝ → Measure 𝒳 := fun t ↦ P.withDensity fun x ↦ ENNReal.ofReal (1 + t * g₀ x)
  have ht_pos_val :
      ∀ {t : ℝ}, |t| < r → ∀ x : 𝒳, 1 / 2 ≤ 1 + t * g₀ x ∧ 1 + t * g₀ x ≤ 3 / 2 := by
    intro t ht x
    have hmul : |t * g₀ x| < 1 / 2 := by
      rw [abs_mul]
      calc |t| * |g₀ x| ≤ |t| * B₀ := mul_le_mul_of_nonneg_left (hg₀_bdd x) (abs_nonneg t)
        _ ≤ |t| * (B₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        _ < r * (B₀ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = 1 / 2 := by simp only [r]; field_simp [(by positivity : B₀ + 1 ≠ 0)]
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hmul
    exact ⟨by linarith, by linarith⟩
  have hpath_prob : ∀ {t : ℝ}, |t| < r → IsProbabilityMeasure (P_path t) := fun {t} ht ↦ by
    refine ⟨?_⟩
    have hρ_int : Integrable (fun x ↦ 1 + t * g₀ x) P :=
      (integrable_const 1).add (hg₀_int.const_mul t)
    have hρ_nn : ∀ x, 0 ≤ 1 + t * g₀ x := fun x ↦ by linarith [(ht_pos_val ht x).1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn),
      integral_add (integrable_const 1) (hg₀_int.const_mul t), integral_const_mul, hg₀_mean,
      mul_zero, add_zero, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one]
  have hpath_mem : ∀ᶠ t in 𝓝 (0 : ℝ),
      P_path t ∈ {Q ∈ probMeasureModel 𝒳 | linearConstraintVec f Q = 0} := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    have htr : |t| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have hprob := hpath_prob htr
    refine ⟨hprob, ?_⟩
    ext j
    rw [linearConstraintVec_apply, PiLp.zero_apply]
    have hf_meas' : Measurable fun x ↦ ENNReal.ofReal (1 + t * g₀ x) :=
      (measurable_const.add (measurable_const.mul hg₀_meas)).ennreal_ofReal
    have hlt_top : ∀ᵐ x ∂P, ENNReal.ofReal (1 + t * g₀ x) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas' hlt_top]
    have hrew : (fun x ↦ (ENNReal.ofReal (1 + t * g₀ x)).toReal • f j x) =
        fun x ↦ f j x + t * (f j x * g₀ x) := by
      ext x
      have hnn : 0 ≤ 1 + t * g₀ x := by linarith [(ht_pos_val htr x).1]
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      ring
    obtain ⟨C, hC⟩ := hf_bdd j
    have hf_int : Integrable (f j) P :=
      (integrable_const C).mono' (hf_meas j).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
    have hfg_int : Integrable (fun x ↦ f j x * g₀ x) P :=
      (integrable_const (C * B₀)).mono' ((hf_meas j).mul hg₀_meas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hC x) (hg₀_bdd x) (abs_nonneg _)
            ((abs_nonneg (f j x)).trans (hC x)))
    have hPj : ∫ x, f j x ∂P = 0 := by
      simpa [linearConstraintVec_apply] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) hP
    rw [hrew, integral_add hf_int (hfg_int.const_mul t), integral_const_mul, hPj, hg₀_orth j,
      mul_zero, add_zero]
  have hpath0 : P_path 0 = P := by
    have h1 : (fun x ↦ ENNReal.ofReal (1 + (0 : ℝ) * g₀ x)) = 1 := by ext x; simp
    dsimp only [P_path]
    rw [h1, withDensity_one]
  have hprob_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P_path t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    exact hpath_prob (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht)
  refine ⟨P_path, hpath_mem, hpath0, hprob_ev, ?_⟩
  refine squeeze_zero' (g := fun t : ℝ ↦ t ^ 2 * (B₀ ^ 4 / 4))
    (Eventually.of_forall fun t ↦
      mul_nonneg (sq_nonneg _) (dqmRemainderSq_nonneg P (P_path t) t g)) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_pos),
      self_mem_nhdsWithin] with t ht ht_ne
    have htr : |t| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have : IsProbabilityMeasure (P_path t) := hpath_prob htr
    have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (1 + t * g₀ x)) :=
      (measurable_const.add (measurable_const.mul hg₀_meas)).ennreal_ofReal
    rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g, ← integral_const_mul]
    have h_ae_eq :
        (fun x ↦ t⁻¹ ^ 2 * (√(((P_path t).rnDeriv P x).toReal) - √((P.rnDeriv P x).toReal) -
          (t / 2) * g x * √((P.rnDeriv P x).toReal)) ^ 2) =ᵐ[P]
        fun x ↦ (t⁻¹ * (√(1 + t * g₀ x) - 1 - (t / 2) * g₀ x)) ^ 2 := by
      filter_upwards [Measure.rnDeriv_self P, Measure.rnDeriv_withDensity P hρ_meas,
        hg₀_ae] with x hxP hxQ hxg
      change P.rnDeriv P x = 1 at hxP
      have hnn : 0 ≤ 1 + t * g₀ x := by linarith [(ht_pos_val htr x).1]
      rw [hxP, hxQ, ENNReal.toReal_one, Real.sqrt_one, mul_one, ENNReal.toReal_ofReal hnn, ← hxg]
      ring
    rw [integral_congr_ae h_ae_eq]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_const (t ^ 2 * (B₀ ^ 4 / 4)))
      (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp [probReal_univ])
    have hnn : 0 ≤ 1 + t * g₀ x := by linarith [(ht_pos_val htr x).1]
    have hsq := linear_tilt_sqrt_bound hnn
    have hden_ge : (1 : ℝ) ≤ √(1 + t * g₀ x) + 1 := by linarith [Real.sqrt_nonneg (1 + t * g₀ x)]
    have hden_pos : 0 < 2 * (√(1 + t * g₀ x) + 1) ^ 2 := by positivity
    have hpt : |t⁻¹ * (√(1 + t * g₀ x) - 1 - (t / 2) * g₀ x)| ≤ |t| * B₀ ^ 2 / 2 := by
      rw [div_mul_eq_mul_div, hsq]
      have hid : t⁻¹ * (-(t * g₀ x) ^ 2 / (2 * (√(1 + t * g₀ x) + 1) ^ 2)) =
          -(t * g₀ x ^ 2) / (2 * (√(1 + t * g₀ x) + 1) ^ 2) := by
        have ht0 : t ≠ 0 := ht_ne
        field_simp [ht0]
      rw [hid, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (g₀ x)), abs_of_pos hden_pos]
      have hnum : |t| * g₀ x ^ 2 ≤ |t| * B₀ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg₀_bdd x) 2
      have hden2 : 2 ≤ 2 * (√(1 + t * g₀ x) + 1) ^ 2 := by nlinarith [hden_ge]
      calc |t| * g₀ x ^ 2 / (2 * (√(1 + t * g₀ x) + 1) ^ 2)
          ≤ |t| * B₀ ^ 2 / (2 * (√(1 + t * g₀ x) + 1) ^ 2) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ |t| * B₀ ^ 2 / 2 :=
            div_le_div_of_nonneg_left (by positivity) two_pos hden2
    rw [← sq_abs (t⁻¹ * _)]
    calc |t⁻¹ * (√(1 + t * g₀ x) - 1 - (t / 2) * g₀ x)| ^ 2
        ≤ (|t| * B₀ ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpt 2
      _ = t ^ 2 * (B₀ ^ 4 / 4) := by rw [mul_div_assoc, mul_pow, sq_abs]; ring
  · have ht0 : Tendsto (fun t : ℝ ↦ t ^ 2 * (B₀ ^ 4 / 4)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_pow 2).tendsto (0 : ℝ))).mul_const (B₀ ^ 4 / 4)
    exact ht0

omit [MeasurableSpace 𝒳] in
private lemma exists_bound_finite [Finite 𝒳] (u : 𝒳 → ℝ) : ∃ C : ℝ, ∀ x, |u x| ≤ C := by
  classical
  cases nonempty_fintype 𝒳
  rcases (Finset.univ : Finset 𝒳).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, fun x ↦ absurd (Finset.mem_univ x) (by rw [hemp]; simp)⟩
  · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x ↦ |u x|) hne
    exact ⟨|u x₀|, fun x ↦ hx₀ x (Finset.mem_univ x)⟩

/-- Every real-valued function on a finite measurable singleton space lies in $L^2(P)$. -/
theorem memLp_two_of_finite [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Measure 𝒳) [IsFiniteMeasure P] (u : 𝒳 → ℝ) : MemLp u 2 P :=
  let ⟨C, hC⟩ := exists_bound_finite u
  MemLp.of_bound (measurable_of_finite u).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- **Exact tangent-space equality for linear expectation constraints on finite spaces**
(Appendix A.3): when $\mathcal{X}$ is finite with measurable singletons and $P$ satisfies
$\mathrm{linearConstraintVec}\,f\,P = 0$, the semiparametric tangent space of the linearly
constrained model $\{Q \in \mathrm{probMeasureModel}\,\mathcal{X} \mid \Phi(Q) = 0\}$ equals
`constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P) D` identically. -/
theorem semiparametricTangentSpace_linearConstraintVec_eq [Finite 𝒳] [MeasurableSingletonClass 𝒳]
    [Finite ι] {P : Measure 𝒳} [IsProbabilityMeasure P] {f : ι → 𝒳 → ℝ}
    (hP : linearConstraintVec f P = 0) :
    semiparametricTangentSpace {Q ∈ probMeasureModel 𝒳 | linearConstraintVec f Q = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel 𝒳) P)
        (fun j ↦ (zeroMeanL2 P).starProjection
          ((memLp_two_of_finite P (f j)).toLp (f j))) := by
  classical
  cases nonempty_fintype ι
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_of_finite (f j)
  have hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, |f j x| ≤ C := fun j ↦ exists_bound_finite (f j)
  have hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦ memLp_two_of_finite P (f j)
  have hcan := isCanonicalGradientAt_linearConstraintVec hf_meas hf_bdd hf_memLp
  refine le_antisymm (semiparametricTangentSpace_constrained_le hP hcan) ?_
  rw [semiparametricTangentSpace_probMeasureModel]
  intro g hg
  obtain ⟨B, hB⟩ := exists_bound_finite (g : 𝒳 → ℝ)
  exact mem_semiparametricTangentSpace_of_mem_tangentSet
    (mem_tangentSet_linearConstraintVec_of_bound hf_meas hf_bdd hf_memLp hP hg
      ⟨B, ae_of_all _ hB⟩)

end LinearConstraintEquality

section MultidimWitness

private lemma sum_observedHistory_three (u : ObservedHistory 3 → ℝ) :
    ∑ b : ObservedHistory 3, u b =
      u ⟨![false, false, true], fun h ↦ absurd (congrFun h 2) (by decide)⟩ +
      u ⟨![false, true, false], fun h ↦ absurd (congrFun h 1) (by decide)⟩ +
      u ⟨![false, true, true], fun h ↦ absurd (congrFun h 1) (by decide)⟩ +
      u ⟨![true, false, false], fun h ↦ absurd (congrFun h 0) (by decide)⟩ +
      u ⟨![true, false, true], fun h ↦ absurd (congrFun h 0) (by decide)⟩ +
      u ⟨![true, true, false], fun h ↦ absurd (congrFun h 0) (by decide)⟩ +
      u ⟨![true, true, true], fun h ↦ absurd (congrFun h 0) (by decide)⟩ := by
  let g : CaptureHistory 3 → ℝ := fun b ↦ if h : b = zeroHistory 3 then 0 else u ⟨b, h⟩
  have h1 := sum_captureHistory_eq_zero_add_observed g
  have h0 : g (zeroHistory 3) = 0 := by simp [g]
  have hobs : ∑ b : ObservedHistory 3, g b.1 = ∑ b : ObservedHistory 3, u b :=
    Finset.sum_congr rfl fun b _ ↦ by simp [g, b.2]
  rw [h0, zero_add, hobs, sum_captureHistory_three] at h1
  have hz : g ![false, false, false] = 0 := by
    have heq : (![false, false, false] : CaptureHistory 3) = zeroHistory 3 := by
      ext i; fin_cases i <;> rfl
    rw [heq, h0]
  rw [hz, zero_add] at h1
  rw [← h1]
  have hval : ∀ {b : CaptureHistory 3} (hb : b ≠ zeroHistory 3), g b = u ⟨b, hb⟩ :=
    fun hb ↦ by simp [g, hb]
  rw [hval (fun h ↦ absurd (congrFun h 2) (by decide)),
      hval (fun h ↦ absurd (congrFun h 1) (by decide)),
      hval (fun h ↦ absurd (congrFun h 1) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide)),
      hval (fun h ↦ absurd (congrFun h 0) (by decide))]

/-- Concrete non-degenerate `ObservedHistory 3` witness for the Appendix A.3 multidimensional
linear-constraint framework under the uniform probability measure $P(b) = 1/7$:
1. Two constraints $f_0(b) = 3 \mathbf{1}_{b_0 = 1} - 4 \mathbf{1}_{b_0 = 0}$ and
   $f_1(b) = 3 \mathbf{1}_{b_1 = 1} - 4 \mathbf{1}_{b_1 = 0}$ satisfy $\Phi(P) = 0$ and have
   canonical gradient $D$ on `probMeasureModel (ObservedHistory 3)` with strictly positive-definite
   covariance matrix `(l2CovMatrix P D).PosDef`.
2. The constrained model attains the exact equality
   `semiparametricTangentSpace {Q ∈ probMeasureModel _ | linearConstraintVec f Q = 0} P =
   constrainedTangentSpace (zeroMeanL2 P) D`, which is a nontrivial proper subspace
   (`⊥ < T < zeroMeanL2 P`).
3. For $\psi(Q) = \int g_3\,\mathrm{d}Q$ with $g_3(b) = 3 \mathbf{1}_{b_2 = 1} -
   4 \mathbf{1}_{b_2 = 0}$, `canonicalGradient_constrained_eq` gives the constrained EIF
   $D^*_{\mathcal{M}}(P) = D^*_{\mathcal{M}_1}(P) - \Pi_D(D^*_{\mathcal{M}_1}(P))$ with
   nontrivial projection `spanProjection P D (canonicalGradient (probMeasureModel _) ψ P 0) ≠ 0`. -/
theorem exists_multidimConstraint_witness_three :
    let P₀ : ObservedHistory 3 → ℝ := fun _ ↦ 1 / 7
    ∃ (hP₀ : IsObservedDist P₀),
      let P : Measure (ObservedHistory 3) := hP₀.toPMF.toMeasure
      let f : Fin 2 → ObservedHistory 3 → ℝ := fun j b ↦
        if b.1 (Fin.castLT j (by omega)) = true then 3 else -4
      let g₃ : ObservedHistory 3 → ℝ := fun b ↦ if b.1 2 = true then 3 else -4
      let D : Fin 2 → Lp ℝ 2 P := fun j ↦
        (zeroMeanL2 P).starProjection
          ((MemLp.of_bound (measurable_of_finite (f j)).aestronglyMeasurable 4
            (Eventually.of_forall fun b ↦ by
              dsimp [f]; split_ifs <;> norm_num)).toLp (f j))
      linearConstraintVec f P = 0 ∧
      IsCanonicalGradientAt (probMeasureModel (ObservedHistory 3)) (linearConstraintVec f) P D ∧
      (l2CovMatrix P D).PosDef ∧
      semiparametricTangentSpace
          {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0} P =
        constrainedTangentSpace (zeroMeanL2 P) D ∧
      (⊥ < constrainedTangentSpace (zeroMeanL2 P) D ∧
        constrainedTangentSpace (zeroMeanL2 P) D < zeroMeanL2 P) ∧
      (canonicalGradient {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
          (meanFunctional1 g₃) P 0 =
        canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0 -
          spanProjection P D
            (canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) ∧
        spanProjection P D
          (canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) ≠
            0) := by
  intro P₀
  have hP₀ : IsObservedDist P₀ := by
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    rw [sum_observedHistory_three]
    simp [P₀]
    norm_num
  refine ⟨hP₀, ?_⟩
  let P : Measure (ObservedHistory 3) := hP₀.toPMF.toMeasure
  let f : Fin 2 → ObservedHistory 3 → ℝ := fun j b ↦
    if b.1 (Fin.castLT j (by omega)) = true then 3 else -4
  let g₃ : ObservedHistory 3 → ℝ := fun b ↦ if b.1 2 = true then 3 else -4
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_of_finite (f j)
  have hg₃_meas : Measurable g₃ := measurable_of_finite g₃
  have hf_bdd : ∀ j, ∃ C : ℝ, ∀ b, |f j b| ≤ C := fun j ↦
    ⟨4, fun b ↦ by dsimp [f]; split_ifs <;> norm_num⟩
  have hg₃_bdd : ∃ C : ℝ, ∀ b, |g₃ b| ≤ C :=
    ⟨4, fun b ↦ by dsimp [g₃]; split_ifs <;> norm_num⟩
  let hf_memLp : ∀ j, MemLp (f j) 2 P := fun j ↦
    MemLp.of_bound (hf_meas j).aestronglyMeasurable 4
      (Eventually.of_forall fun b ↦ by dsimp [f]; split_ifs <;> norm_num)
  let hg₃_memLp : MemLp g₃ 2 P :=
    MemLp.of_bound hg₃_meas.aestronglyMeasurable 4
      (Eventually.of_forall fun b ↦ by dsimp [g₃]; split_ifs <;> norm_num)
  let D : Fin 2 → Lp ℝ 2 P := fun j ↦ (zeroMeanL2 P).starProjection ((hf_memLp j).toLp (f j))
  have h_int_formula : ∀ u : ObservedHistory 3 → ℝ,
      ∫ b, u b ∂P = ∑ b : ObservedHistory 3, (1 / 7 : ℝ) * u b := fun u ↦ by
    rw [PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hP₀.toReal_toPMF_apply b, smul_eq_mul]
  have h_inner_toLp : ∀ {u v : ObservedHistory 3 → ℝ}
      (hu : MemLp u 2 P) (hv : MemLp v 2 P),
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ b, u b * v b ∂P := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux, hvx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hf0_int : ∫ b, f 0 b ∂P = 0 := by
    rw [h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero]
    norm_num
  have hf1_int : ∫ b, f 1 b ∂P = 0 := by
    rw [h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hg₃_int : ∫ b, g₃ b ∂P = 0 := by
    rw [h_int_formula, sum_observedHistory_three]
    simp [g₃, Matrix.cons_val]
    norm_num
  have hP_zero : linearConstraintVec f P = 0 := by
    ext j
    rw [linearConstraintVec_apply, PiLp.zero_apply]
    fin_cases j <;> simp [hf0_int, hf1_int]
  have hcan := isCanonicalGradientAt_linearConstraintVec hf_meas hf_bdd hf_memLp
  have hD_eq : ∀ j : Fin 2, D j = (hf_memLp j).toLp (f j) := fun j ↦ by
    dsimp [D]
    rw [Submodule.starProjection_eq_self_iff, mem_zeroMeanL2_iff,
      integral_congr_ae (hf_memLp j).coeFn_toLp]
    fin_cases j <;> simp [hf0_int, hf1_int]
  have hcov_eq : ∀ i j : Fin 2, l2CovMatrix P D i j = ∫ b, f i b * f j b ∂P := fun i j ↦ by
    rw [l2CovMatrix_apply, hD_eq i, hD_eq j, h_inner_toLp]
  have hcov00 : l2CovMatrix P D 0 0 = 12 := by
    rw [hcov_eq 0 0, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero]
    norm_num
  have hcov11 : l2CovMatrix P D 1 1 = 12 := by
    rw [hcov_eq 1 1, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hcov01 : l2CovMatrix P D 0 1 = -2 := by
    rw [hcov_eq 0 1, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcov10 : l2CovMatrix P D 1 0 = -2 := by
    rw [hcov_eq 1 0, h_int_formula, sum_observedHistory_three]
    simp [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpos : (l2CovMatrix P D).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_l2CovMatrix P D) fun x hx ↦ ?_
    have hdot : star x ⬝ᵥ (l2CovMatrix P D).mulVec x =
        10 * x 0 ^ 2 + 10 * x 1 ^ 2 + 2 * (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        hcov00, hcov01, hcov10, hcov11]
      ring
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hsq_pos : 0 < 10 * x 0 ^ 2 + 10 * x 1 ^ 2 := by
      rcases hx01 with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
    rw [hdot]
    linarith [sq_nonneg (x 0 - x 1)]
  have htan :
      semiparametricTangentSpace
          {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0} P =
        constrainedTangentSpace (zeroMeanL2 P) D := by
    rw [← semiparametricTangentSpace_probMeasureModel P]
    exact semiparametricTangentSpace_linearConstraintVec_eq hP_zero
  let w : ObservedHistory 3 → ℝ := fun b ↦
    match b.1 0, b.1 1, b.1 2 with
    | false, false, true => 0
    | false, true, false => 1
    | false, true, true => -1
    | true, false, false => 1
    | true, false, true => -1
    | true, true, false => 1
    | true, true, true => -1
    | false, false, false => 0
  have hw_meas : Measurable w := measurable_of_finite w
  have hw_memLp : MemLp w 2 P :=
    MemLp.of_bound hw_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ by
        dsimp [w]
        cases b.1 0 <;> cases b.1 1 <;> cases b.1 2 <;> norm_num)
  let wLp : Lp ℝ 2 P := hw_memLp.toLp w
  have hw_zm : wLp ∈ zeroMeanL2 P := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae hw_memLp.coeFn_toLp, h_int_formula,
      sum_observedHistory_three]
    simp [w]
  have hw_orth : ∀ j : Fin 2, ⟪wLp, D j⟫_ℝ = 0 := fun j ↦ by
    rw [hD_eq j, h_inner_toLp, h_int_formula, sum_observedHistory_three]
    fin_cases j
    · simp [w, f, Matrix.cons_val_zero]
    · simp [w, f, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hw_mem : wLp ∈ constrainedTangentSpace (zeroMeanL2 P) D :=
    mem_constrainedTangentSpace_iff.mpr ⟨hw_zm, hw_orth⟩
  have hw_norm : ⟪wLp, wLp⟫_ℝ = 6 / 7 := by
    rw [h_inner_toLp, h_int_formula, sum_observedHistory_three]
    simp [w]
    norm_num
  have hw_ne : wLp ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hw_norm
    norm_num at hw_norm
  have hbot_lt : ⊥ < constrainedTangentSpace (zeroMeanL2 P) D := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    exact hw_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ hw_mem))
  have hD0_zm : D 0 ∈ zeroMeanL2 P := by
    rw [hD_eq 0, mem_zeroMeanL2_iff, integral_congr_ae (hf_memLp 0).coeFn_toLp]
    exact hf0_int
  have hlt_zm : constrainedTangentSpace (zeroMeanL2 P) D < zeroMeanL2 P := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have horth := (mem_constrainedTangentSpace_iff.mp (heq ▸ hD0_zm)).2 0
    rw [← l2CovMatrix_apply, hcov00] at horth
    norm_num at horth
  have hψ_can :
      canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0 =
        hg₃_memLp.toLp g₃ := by
    rw [canonicalGradient_meanFunctional1_probMeasureModel hg₃_meas hg₃_bdd hg₃_memLp,
      Submodule.starProjection_eq_self_iff, mem_zeroMeanL2_iff,
      integral_congr_ae hg₃_memLp.coeFn_toLp]
    exact hg₃_int
  have hdiff_g₃ :
      IsPathwiseDifferentiableAt (probMeasureModel (ObservedHistory 3))
        (meanFunctional1 g₃) P :=
    (isCanonicalGradientAt_meanFunctional1 hg₃_meas hg₃_bdd
      hg₃_memLp).2.isPathwiseDifferentiableAt
  have hψ_proj :
      canonicalGradient {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
          (meanFunctional1 g₃) P 0 =
        canonicalGradient (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0 -
          spanProjection P D (canonicalGradient
            (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) := by
    have htan' :
        semiparametricTangentSpace
            {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0} P =
          constrainedTangentSpace (semiparametricTangentSpace (probMeasureModel _) P) D := by
      rw [semiparametricTangentSpace_probMeasureModel]
      exact htan
    exact canonicalGradient_constrained_eq hcan hpos htan' hdiff_g₃ 0
  have hspan_ne :
      spanProjection P D (canonicalGradient
        (probMeasureModel (ObservedHistory 3)) (meanFunctional1 g₃) P 0) ≠ 0 := by
    intro h0
    have heq := hψ_proj
    rw [h0, sub_zero, hψ_can] at heq
    have hdiff : IsPathwiseDifferentiableAt
        {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
        (meanFunctional1 g₃) P :=
      hdiff_g₃.mono fun _ h ↦ h.1
    have hmem_can :
        canonicalGradient {Q ∈ probMeasureModel (ObservedHistory 3) | linearConstraintVec f Q = 0}
          (meanFunctional1 g₃) P 0 ∈
          constrainedTangentSpace (zeroMeanL2 P) D := by
      rw [← htan]
      exact hdiff.isCanonicalGradientAt_canonicalGradient.1 0
    rw [heq] at hmem_can
    have horth := (mem_constrainedTangentSpace_iff.mp hmem_can).2 0
    rw [hD_eq 0, h_inner_toLp, h_int_formula, sum_observedHistory_three] at horth
    simp [g₃, f, Matrix.cons_val, Matrix.cons_val_zero] at horth
    norm_num at horth
  exact ⟨hP_zero, hcan, hpos, htan, ⟨hbot_lt, hlt_zm⟩, hψ_proj, hspan_ne⟩

end MultidimWitness

end Papers.arxiv_2105_05373
