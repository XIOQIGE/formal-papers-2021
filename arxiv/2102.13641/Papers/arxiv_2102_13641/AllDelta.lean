module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Estrada, Kevin Kellinsky-Gonzalez,
   "Distributional Point Values and Delta Sequences", arXiv:2102.13641 (v1),
   https://arxiv.org/abs/2102.13641. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_13641.Defs
public import Papers.arxiv_2102_13641.DeltaSequences

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Point Values for the Family of All Positive Normalized Delta Sequences

This module formalizes Section 7.4 of Estrada and Kellinsky-Gonzalez (`arXiv:2102.13641v1`):
Example 7.9 showing that `f(x) = sin(1/x)` has Łojasiewicz distributional point value `0` at `0`
without having `f(0) = 0 (𝔉_all)`, tail mass concentration for nonnegative delta sequences
(Lemma 7.10, `(7.25)`), and the `L^∞` local regularity and `L^∞` oscillation-vanishing
characterization of point values with respect to `𝔉_all` (Proposition 7.11, `(7.27)`, `(1)`,
`(2)`).

## Main declarations

* `Papers.«arxiv-2102.13641».example3Fun`,
  `Papers.«arxiv-2102.13641».locallyIntegrable_example3Fun`,
  `Papers.«arxiv-2102.13641».example3Dist`,
  `Papers.«arxiv-2102.13641».hasDistributionalPointValue_example3Dist`,
  `Papers.«arxiv-2102.13641».not_hasDeltaPointValue_allPosNormFamily_example3Dist`:
  Example 7.9, `sin(1/x)` has distributional point value `0` at `0` but not `0 (𝔉_all)`.
* `Papers.«arxiv-2102.13641».tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_nonneg`:
  Lemma 7.10 (`(7.25)`, compact-closure repair), `∫_{B \ U} φ_n → 0` when `closure B` is
  compact.
* `Papers.«arxiv-2102.13641».tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_isPosNormalizedTest`:
  Lemma 7.10 (`(7.25)`, normalized repair), `∫_{B \ U} φ_n → 0` for general `B` when
  `IsPosNormalizedTest (φ_n)`.
* `Papers.«arxiv-2102.13641».exists_not_tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_nonneg`:
  counterexample showing the unguarded literal statement of Lemma 7.10 fails on
  `B = Set.univ` without compactness or normalization.
* `Papers.«arxiv-2102.13641».exists_ball_memLp_top_and_tendsto_eLpNorm_sub_const`,
  `Papers.«arxiv-2102.13641».tendsto_of_isDeltaSeq_of_isPosNormalizedTest_of_subset_ball`:
  Proposition 7.11 (`(7.27)`, `(1)`, `(2)`), `L^∞` local regularity and oscillation vanishing
  characterization of `f(x₀) = γ (𝔉_all)`.

## Source correspondence

* `main.tex` (`arXiv:2102.13641v1`, Section 7.4):
  * Example 7.9: `example3Fun`, `locallyIntegrable_example3Fun`,
    `example3Dist`, `hasDistributionalPointValue_example3Dist`,
    `not_hasDeltaPointValue_allPosNormFamily_example3Dist`.
  * Lemma 7.10 / `(7.25)`:
    `tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_nonneg` (compact-closure repair),
    `tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_isPosNormalizedTest` (normalized repair),
    `exists_not_tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_nonneg` (counterexample).
  * Proposition 7.11 / `(7.27)`, `(1)`, `(2)`:
    `exists_ball_memLp_top_and_tendsto_eLpNorm_sub_const`,
    `tendsto_of_isDeltaSeq_of_isPosNormalizedTest_of_subset_ball`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13641

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace Interval
  NNReal RealInnerProductSpace Topology

/-! ### Section 7.4: The family of all positive normalized test functions -/

section AllDeltaSequences

/-- **`Example 3` (oscillating function)**: `f(x) = sin(1/x)` for `x ≠ 0` and `f(0) = 0`. -/
def example3Fun : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.sin (1 / x)

/-- `example3Fun` is locally Lebesgue-integrable on `ℝ`. -/
theorem locallyIntegrable_example3Fun : LocallyIntegrable example3Fun volume := by
  have hmeas : Measurable example3Fun :=
    Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
      (Real.measurable_sin.comp (measurable_const.div measurable_id))
  have hbound : ∀ x : ℝ, ‖example3Fun x‖ ≤ 1 := fun x ↦ by
    dsimp only [example3Fun]
    split_ifs
    · norm_num
    · rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
  rw [locallyIntegrable_iff]
  intro K hK
  exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
    (Eventually.of_forall hbound)

/-- **`Example 3` (regular distribution)**: the distribution `sin(1/x)` in `𝓓'(ℝ, ℝ)`. -/
def example3Dist : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ) example3Fun volume (⊤ : ℕ∞)

private lemma exists_bound_example3_Ioo_pos (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport (φ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, ε ≠ 0 →
      |∫ x in Ioo (0 : ℝ) R, φ x * Real.sin (1 / (ε * x))| ≤ C * |ε| := by
  have hφ_deriv_bound : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x : ℝ, |deriv φ x| ≤ M₁ := by
    obtain ⟨M₁, hM₁⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      ((contDiff_infty_iff_deriv.mp φ.contDiff).2.continuous.norm.continuousOn)
    refine ⟨max M₁ 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
    · simpa using (hM₁ x hx).trans (le_max_left M₁ 0)
    · have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      rw [hev.deriv_eq]
      simp
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hφ_deriv_bound
  let M₀ : ℝ := ‖(φ : ℝ →ᵇ ℝ)‖
  refine ⟨R * (M₁ * R ^ 2 + M₀ * (2 * R)), by positivity, fun {ε} hε ↦ ?_⟩
  let G : ℝ → ℝ := fun x ↦ ε * x ^ 2 * Real.cos (1 / (ε * x))
  have hG_deriv : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt G (2 * ε * x * Real.cos (1 / (ε * x)) + Real.sin (1 / (ε * x))) x := by
    intro x hx
    have hεx : ε * x ≠ 0 := mul_ne_zero hε hx
    have h1 : HasDerivAt (fun t : ℝ ↦ ε * t ^ 2) (2 * ε * x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul ε)
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 / (ε * t)) (-1 / (ε * x ^ 2)) x := by
      have hm : HasDerivAt (fun t : ℝ ↦ ε * t) ε x := by
        simpa using (hasDerivAt_id x).const_mul ε
      have hi := hm.inv hεx
      simp only [one_div]
      convert hi using 1
      field_simp [hε, hx]
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.cos (1 / (ε * t)))
        (Real.sin (1 / (ε * x)) / (ε * x ^ 2)) x := by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (1 / (ε * t)))
          (-Real.sin (1 / (ε * x)) * (-1 / (ε * x ^ 2))) x :=
        HasDerivAt.comp (h₂ := Real.cos) (h := fun t : ℝ ↦ 1 / (ε * t)) x
          (Real.hasDerivAt_cos (1 / (ε * x))) h2
      convert hc using 1
      ring
    have hprod := h1.fun_mul h3
    convert hprod using 1
    field_simp [hε, hx]
  have hφ_R : φ R = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hm' := mem_ball_zero_iff.mp (hsupp hm)
    rw [Real.norm_of_nonneg hR.le] at hm'
    linarith
  have hG_bound : ∀ x ∈ Ioo (0 : ℝ) R, |G x| ≤ |ε| * R ^ 2 := fun x hx ↦ by
    dsimp only [G]
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hx.1]
    calc |ε| * x ^ 2 * |Real.cos (1 / (ε * x))|
        ≤ |ε| * x ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      _ = |ε| * x ^ 2 := mul_one _
      _ ≤ |ε| * R ^ 2 := mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (by rw [abs_of_pos hx.1, abs_of_pos hR]; exact hx.2.le)) (abs_nonneg _)
  let f_sin : ℝ → ℝ := fun x ↦ φ x * Real.sin (1 / (ε * x))
  let f_1 : ℝ → ℝ := fun x ↦ deriv φ x * G x
  let f_2 : ℝ → ℝ := fun x ↦ φ x * (2 * ε * x * Real.cos (1 / (ε * x)))
  have hf_sin_int : IntegrableOn f_sin (Ioo (0 : ℝ) R) volume := by
    have hmeas : Measurable f_sin :=
      φ.continuous.measurable.mul
        (Real.measurable_sin.comp (measurable_const.div (measurable_const.mul measurable_id)))
    refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas.aestronglyMeasurable M₀
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f_sin, M₀]
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm (φ : ℝ →ᵇ ℝ) x)
      (Real.abs_sin_le_one _) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one M₀)
  have hf_1_int : IntegrableOn f_1 (Ioo (0 : ℝ) R) volume := by
    have hmeas : Measurable f_1 :=
      (contDiff_infty_iff_deriv.mp φ.contDiff).2.continuous.measurable.mul
        ((measurable_const.mul (measurable_id.pow_const 2)).mul
          (Real.measurable_cos.comp (measurable_const.div (measurable_const.mul measurable_id))))
    refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas.aestronglyMeasurable (M₁ * (|ε| * R ^ 2))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    dsimp only [f_1]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM₁ x) (hG_bound x hx) (abs_nonneg _) hM₁_nn
  have hf_2_int : IntegrableOn f_2 (Ioo (0 : ℝ) R) volume := by
    have hmeas : Measurable f_2 :=
      φ.continuous.measurable.mul
        (((measurable_const.mul measurable_id).mul
          (Real.measurable_cos.comp (measurable_const.div (measurable_const.mul measurable_id)))))
    refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas.aestronglyMeasurable
      (M₀ * (2 * |ε| * R)) (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    dsimp only [f_2, M₀]
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |2 * ε * x * Real.cos (1 / (ε * x))| ≤ 2 * |ε| * R := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hx.1]
      calc 2 * |ε| * x * |Real.cos (1 / (ε * x))|
          ≤ 2 * |ε| * x * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
              (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg ε)) hx.1.le)
        _ = 2 * |ε| * x := mul_one _
        _ ≤ 2 * |ε| * R :=
            mul_le_mul_of_nonneg_left hx.2.le (mul_nonneg zero_le_two (abs_nonneg ε))
    exact mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm (φ : ℝ →ᵇ ℝ) x)
      h2 (abs_nonneg _) (norm_nonneg _)
  let δ : ℕ → ℝ := fun n ↦ R / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_lt : ∀ n : ℕ, δ n < R := fun n ↦ by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [δ, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
  have hIoc_sub : ∀ n : ℕ, Ioc (δ n) R ⊆ Ioc (0 : ℝ) R := fun n _ hx ↦
    ⟨(hδ_pos n).trans hx.1, hx.2⟩
  have hlim_interval : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioo (0 : ℝ) R) volume →
      Tendsto (fun n : ℕ ↦ ∫ x in (δ n)..R, h x) atTop (𝓝 (∫ x in Ioo (0 : ℝ) R, h x)) := by
    intro h hh
    have hh_ioc : IntegrableOn h (Ioc (0 : ℝ) R) volume :=
      hh.congr_set_ae Ioo_ae_eq_Ioc.symm
    have heq : (fun n : ℕ ↦ ∫ x in (δ n)..R, h x) =
        fun n : ℕ ↦ ∫ x in Ioc (0 : ℝ) R, (Ioc (δ n) R).indicator h x := by
      ext n
      rw [intervalIntegral.integral_of_le (hδ_lt n).le, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (hIoc_sub n)]
    rw [heq, setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ ‖h x‖)
      (fun n ↦ (hh_ioc.aestronglyMeasurable.indicator measurableSet_Ioc))
      hh_ioc.norm (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · by_cases hx : x ∈ Ioc (δ n) R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim x hx.1
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hδn : δ n < x := by
        have h1 := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at h1
      have hmem : x ∈ Ioc (δ n) R := ⟨hδn, hx.2⟩
      exact (indicator_of_mem hmem h).symm
  have hibp_n : ∀ n : ℕ,
      (∫ x in (δ n)..R, f_2 x) + (∫ x in (δ n)..R, f_sin x) =
        -φ (δ n) * G (δ n) - ∫ x in (δ n)..R, f_1 x := by
    intro n
    have hsub : Icc (δ n) R ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 ↦ by
      rw [mem_singleton_iff] at h0
      subst h0
      linarith [hδ_pos n, hx.1]
    have hcont_cos : ContinuousOn (fun x : ℝ ↦ Real.cos (1 / (ε * x))) (Icc (δ n) R) :=
      Real.continuous_cos.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx ↦
          mul_ne_zero hε (hsub hx))
    have hcont_sin : ContinuousOn (fun x : ℝ ↦ Real.sin (1 / (ε * x))) (Icc (δ n) R) :=
      Real.continuous_sin.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx ↦
          mul_ne_zero hε (hsub hx))
    have hderiv_φ : ∀ x ∈ uIcc (δ n) R, HasDerivAt φ (deriv φ x) x := fun x _ ↦
      (φ.contDiff.differentiable (by simp) x).hasDerivAt
    have hderiv_G : ∀ x ∈ uIcc (δ n) R,
        HasDerivAt G (2 * ε * x * Real.cos (1 / (ε * x)) + Real.sin (1 / (ε * x))) x := by
      intro x hx
      rw [uIcc_of_le (hδ_lt n).le] at hx
      exact hG_deriv x (hsub hx)
    have hint_dφ : IntervalIntegrable (deriv φ) volume (δ n) R :=
      (contDiff_infty_iff_deriv.mp φ.contDiff).2.continuous.intervalIntegrable _ _
    have hint_dG : IntervalIntegrable
        (fun x : ℝ ↦ 2 * ε * x * Real.cos (1 / (ε * x)) + Real.sin (1 / (ε * x)))
        volume (δ n) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (hδ_lt n).le]
      exact (((continuousOn_const.mul continuousOn_id).mul hcont_cos).add hcont_sin)
    have hparts :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_φ hderiv_G hint_dφ hint_dG
    have hsplit_lhs :
        (∫ x in (δ n)..R, φ x * (2 * ε * x * Real.cos (1 / (ε * x)) + Real.sin (1 / (ε * x)))) =
          (∫ x in (δ n)..R, f_2 x) + (∫ x in (δ n)..R, f_sin x) := by
      have heq : (fun x : ℝ ↦ φ x * (2 * ε * x * Real.cos (1 / (ε * x)) + Real.sin (1 / (ε * x)))) =
          fun x : ℝ ↦ f_2 x + f_sin x := by
        ext x; dsimp only [f_2, f_sin]; ring
      rw [heq, intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hδ_lt n).le).mpr
          ((hf_2_int.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (hIoc_sub n)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hδ_lt n).le).mpr
          ((hf_sin_int.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (hIoc_sub n)))]
    rw [hsplit_lhs, hφ_R, zero_mul, zero_sub] at hparts
    linarith
  have hlim_bdry : Tendsto (fun n : ℕ ↦ -φ (δ n) * G (δ n)) atTop (𝓝 0) := by
    have hG0 : Tendsto (fun n : ℕ ↦ G (δ n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using (hδ_lim.pow 2).const_mul |ε|)
      rw [Real.norm_eq_abs]
      dsimp only [G]
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (hδ_pos n)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq (mul_one _)
    have hφ0 : Tendsto (fun n : ℕ ↦ -φ (δ n)) atTop (𝓝 (-φ 0)) :=
      (φ.continuous.neg.continuousAt.tendsto).comp hδ_lim
    simpa using hφ0.mul hG0
  have hlim_eq : (∫ x in Ioo (0 : ℝ) R, f_2 x) + (∫ x in Ioo (0 : ℝ) R, f_sin x) =
      -∫ x in Ioo (0 : ℝ) R, f_1 x := by
    have h1 := (hlim_interval hf_2_int).add (hlim_interval hf_sin_int)
    have h2 := hlim_bdry.sub (hlim_interval hf_1_int)
    have h12 := tendsto_nhds_unique (h1.congr hibp_n) h2
    simpa using h12
  have hsin_eq : ∫ x in Ioo (0 : ℝ) R, f_sin x =
      -(∫ x in Ioo (0 : ℝ) R, f_1 x) - ∫ x in Ioo (0 : ℝ) R, f_2 x := by
    linarith
  have hvol_R : volume.real (Ioo (0 : ℝ) R) = R := by
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left hR.le]
  have hb1 : |∫ x in Ioo (0 : ℝ) R, f_1 x| ≤ R * (M₁ * (|ε| * R ^ 2)) := by
    have hint_c : IntegrableOn (fun _ : ℝ ↦ M₁ * (|ε| * R ^ 2)) (Ioo (0 : ℝ) R) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    calc |∫ x in Ioo (0 : ℝ) R, f_1 x|
        ≤ ∫ x in Ioo (0 : ℝ) R, |f_1 x| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioo (0 : ℝ) R, M₁ * (|ε| * R ^ 2) :=
          setIntegral_mono_on hf_1_int.abs hint_c measurableSet_Ioo fun x hx ↦ by
            dsimp only [f_1]
            rw [abs_mul]
            exact mul_le_mul (hM₁ x) (hG_bound x hx) (abs_nonneg _) hM₁_nn
      _ = R * (M₁ * (|ε| * R ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul, hvol_R]
  have hb2 : |∫ x in Ioo (0 : ℝ) R, f_2 x| ≤ R * (M₀ * (2 * |ε| * R)) := by
    have hint_c : IntegrableOn (fun _ : ℝ ↦ M₀ * (2 * |ε| * R)) (Ioo (0 : ℝ) R) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    calc |∫ x in Ioo (0 : ℝ) R, f_2 x|
        ≤ ∫ x in Ioo (0 : ℝ) R, |f_2 x| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioo (0 : ℝ) R, M₀ * (2 * |ε| * R) :=
          setIntegral_mono_on hf_2_int.abs hint_c measurableSet_Ioo fun x hx ↦ by
            dsimp only [f_2, M₀]
            rw [abs_mul]
            have h2 : |2 * ε * x * Real.cos (1 / (ε * x))| ≤ 2 * |ε| * R := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos hx.1]
              calc 2 * |ε| * x * |Real.cos (1 / (ε * x))|
                  ≤ 2 * |ε| * x * 1 :=
                    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                      (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg ε)) hx.1.le)
                _ = 2 * |ε| * x := mul_one _
                _ ≤ 2 * |ε| * R :=
                    mul_le_mul_of_nonneg_left hx.2.le (mul_nonneg zero_le_two (abs_nonneg ε))
            exact mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm (φ : ℝ →ᵇ ℝ) x)
              h2 (abs_nonneg _) (norm_nonneg _)
      _ = R * (M₀ * (2 * |ε| * R)) := by
          rw [setIntegral_const, smul_eq_mul, hvol_R]
  have habs_tri : |∫ x in Ioo (0 : ℝ) R, f_sin x| ≤
      |∫ x in Ioo (0 : ℝ) R, f_1 x| + |∫ x in Ioo (0 : ℝ) R, f_2 x| := by
    rw [hsin_eq]
    calc |-(∫ x in Ioo (0 : ℝ) R, f_1 x) - ∫ x in Ioo (0 : ℝ) R, f_2 x|
        ≤ |-(∫ x in Ioo (0 : ℝ) R, f_1 x)| + |∫ x in Ioo (0 : ℝ) R, f_2 x| := abs_sub _ _
      _ = |∫ x in Ioo (0 : ℝ) R, f_1 x| + |∫ x in Ioo (0 : ℝ) R, f_2 x| := by rw [abs_neg]
  calc |∫ x in Ioo (0 : ℝ) R, φ x * Real.sin (1 / (ε * x))|
      ≤ R * (M₁ * (|ε| * R ^ 2)) + R * (M₀ * (2 * |ε| * R)) := habs_tri.trans (add_le_add hb1 hb2)
    _ = R * (M₁ * R ^ 2 + M₀ * (2 * R)) * |ε| := by ring

/-- **`Example 3` (Łojasiewicz point value)**: `sin(1/x)` has distributional point value `0` at
`0`. -/
theorem hasDistributionalPointValue_example3Dist :
    HasDistributionalPointValue example3Dist 0 0 := by
  rw [hasDistributionalPointValue_iff]
  intro φ
  rw [zero_mul]
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hlt_R : max R₀ 1 < R := lt_add_of_le_of_pos le_rfl one_pos
  have hsupp : tsupport (φ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_ball ((le_max_left R₀ 1).trans_lt hlt_R))
  let φ_neg : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.reflectCLM (mapsTo_univ Neg.neg _) φ
  have hsupp_neg : tsupport (φ_neg : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) R := by
    refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball ((le_max_left R₀ 1).trans_lt hlt_R))
    by_contra hx_not
    refine hx ?_
    dsimp only [φ_neg]
    rw [TestFunction.reflectCLM_apply]
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not ?_
    have hm' : ‖-x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
    rw [norm_neg] at hm'
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hm'
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_example3_Ioo_pos φ hR hsupp
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_example3_Ioo_pos φ_neg hR hsupp_neg
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ (C₁ + C₂) * |ε|) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [dite_eq_right_of_eq_false (eq_false hε), translateDilateDist_apply,
      Real.norm_eq_abs]
    dsimp only [example3Dist]
    rw [Distribution.ofFun_apply (locallyIntegrable_example3Fun.locallyIntegrableOn _)]
    have hpair_eq : (∫ y : ℝ, (translateDilateTest (0 : ℝ) hε φ : ℝ → ℝ) y • example3Fun y) =
        ∫ x : ℝ, φ x * example3Fun (ε * x) := by
      have hscale0 := Measure.integral_comp_mul_left
        (fun y : ℝ ↦ (translateDilateTest (0 : ℝ) hε φ : ℝ → ℝ) y • example3Fun y) ε
      rw [smul_eq_mul, abs_inv] at hscale0
      have hscale : (∫ y : ℝ, (translateDilateTest (0 : ℝ) hε φ : ℝ → ℝ) y • example3Fun y) =
          |ε| * ∫ x : ℝ, (translateDilateTest (0 : ℝ) hε φ : ℝ →
            ℝ) (ε * x) • example3Fun (ε * x) := by
        calc (∫ y : ℝ, (translateDilateTest (0 : ℝ) hε φ : ℝ → ℝ) y • example3Fun y)
            = |ε| * (|ε|⁻¹ *
                ∫ y : ℝ, (translateDilateTest (0 : ℝ) hε φ : ℝ → ℝ) y • example3Fun y) := by
              rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hε), one_mul]
          _ = |ε| * ∫ x : ℝ,
                (translateDilateTest (0 : ℝ) hε φ : ℝ → ℝ) (ε * x) • example3Fun (ε * x) := by
              rw [hscale0]
      rw [hscale, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [translateDilateTest_apply, Module.finrank_self, Nat.cast_one, sub_zero,
        smul_eq_mul, inv_mul_cancel_left₀ hε]
      rw [Real.rpow_neg_one]
      calc |ε| * (|ε|⁻¹ * φ x * example3Fun (ε * x))
          = (|ε| * |ε|⁻¹) * (φ x * example3Fun (ε * x)) := by ring
        _ = φ x * example3Fun (ε * x) := by
          rw [mul_inv_cancel₀ (abs_ne_zero.mpr hε), one_mul]
    rw [hpair_eq]
    let g : ℝ → ℝ := fun x ↦ φ x * example3Fun (ε * x)
    have hg_int : Integrable g volume := by
      have hmeas : Measurable g :=
        φ.continuous.measurable.mul
          ((Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
            (Real.measurable_sin.comp (measurable_const.div measurable_id))).comp
              (measurable_const.mul measurable_id))
      have heq_ind : g = (Metric.closedBall (0 : ℝ) R).indicator g := by
        ext x
        by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hx (Metric.ball_subset_closedBall (hsupp hm))
          simp [g, h0]
      rw [heq_ind, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      refine IntegrableOn.of_bound measure_closedBall_lt_top hmeas.aestronglyMeasurable
        ‖(φ : ℝ →ᵇ ℝ)‖ (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g, example3Fun]
      rw [Real.norm_eq_abs, abs_mul]
      split_ifs
      · simp [norm_nonneg]
      · exact (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm (φ : ℝ →ᵇ ℝ) x)
          (Real.abs_sin_le_one _) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    have hsplit_ball : ∫ x : ℝ, g x =
        (∫ x in Ioo (-R) 0, g x) + ∫ x in Ioo (0 : ℝ) R, g x := by
      have h1 : ∫ x : ℝ, g x = ∫ x in Metric.closedBall (0 : ℝ) R, g x := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (Metric.ball_subset_closedBall (hsupp hm))
        simp [g, h0]
      have hae_set : (Metric.closedBall (0 : ℝ) R : Set ℝ) =ᵐ[volume]
          (Ioo (-R) 0 ∪ Ioo (0 : ℝ) R : Set ℝ) := by
        refine ae_iff.mpr ?_
        have hsub : {a : ℝ | ¬(a ∈ Metric.closedBall (0 : ℝ) R ↔
            a ∈ Ioo (-R) 0 ∪ Ioo (0 : ℝ) R)} ⊆ ({-R, 0, R} : Set ℝ) := by
          intro x hx
          simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
            Real.norm_eq_abs, abs_le, mem_union, mem_Ioo, mem_insert_iff,
            mem_singleton_iff] at hx ⊢
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨h1, h2, h3⟩
          apply hx
          constructor
          · rintro ⟨hl, hr⟩
            rcases lt_trichotomy x 0 with hlt | rfl | hgt
            · exact Or.inl ⟨lt_of_le_of_ne hl (Ne.symm h1), hlt⟩
            · exact absurd rfl h2
            · exact Or.inr ⟨hgt, lt_of_le_of_ne hr h3⟩
          · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> constructor <;> linarith
        refine measure_mono_null hsub ?_
        exact (Set.toFinite _).measure_zero volume
      rw [h1, setIntegral_congr_set hae_set, setIntegral_union
        (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1])
        measurableSet_Ioo hg_int.integrableOn hg_int.integrableOn]
    have hpos_eq : ∫ x in Ioo (0 : ℝ) R, g x =
        ∫ x in Ioo (0 : ℝ) R, φ x * Real.sin (1 / (ε * x)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hεx : ε * x ≠ 0 := mul_ne_zero hε hx.1.ne'
      dsimp only [g, example3Fun]
      split_ifs with h0
      · exact absurd h0 hεx
      · rfl
    have hneg_eq : ∫ x in Ioo (-R) 0, g x =
        ∫ y in Ioo (0 : ℝ) R, φ_neg y * Real.sin (1 / ((-ε) * y)) := by
      have hind : ∀ y : ℝ,
          (Ioo (-R) 0).indicator g (-y) =
            (Ioo (0 : ℝ) R).indicator (fun z : ℝ ↦ φ_neg z * Real.sin (1 / ((-ε) * z))) y := by
        intro y
        by_cases hy : y ∈ Ioo (0 : ℝ) R
        · have hy' : -y ∈ Ioo (-R) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [indicator_of_mem hy', indicator_of_mem hy]
          have hεy : ε * (-y) ≠ 0 := mul_ne_zero hε (neg_ne_zero.mpr hy.1.ne')
          have hφy : φ_neg y = φ (-y) := by simp [φ_neg, TestFunction.reflectCLM_apply]
          dsimp only [g, example3Fun]
          split_ifs with h0
          · exact absurd h0 hεy
          · rw [hφy, mul_neg, neg_mul]
        · have hy' : -y ∉ Ioo (-R) 0 := fun hm ↦ hy ⟨by linarith [hm.2], by linarith [hm.1]⟩
          rw [indicator_of_notMem hy', indicator_of_notMem hy]
      rw [← integral_indicator measurableSet_Ioo,
        ← integral_neg_eq_self ((Ioo (-R) 0).indicator g)]
      simp_rw [hind]
      exact integral_indicator measurableSet_Ioo
    rw [hsplit_ball, hpos_eq, hneg_eq]
    have hbd₂' : |∫ y in Ioo (0 : ℝ) R, φ_neg y * Real.sin (1 / ((-ε) * y))| ≤ C₂ * |ε| := by
      simpa [abs_neg] using hbd₂ (neg_ne_zero.mpr hε)
    calc |(∫ y in Ioo (0 : ℝ) R, φ_neg y * Real.sin (1 / ((-ε) * y))) +
            ∫ x in Ioo (0 : ℝ) R, φ x * Real.sin (1 / (ε * x))|
        ≤ |∫ y in Ioo (0 : ℝ) R, φ_neg y * Real.sin (1 / ((-ε) * y))| +
            |∫ x in Ioo (0 : ℝ) R, φ x * Real.sin (1 / (ε * x))| := abs_add_le _ _
      _ ≤ C₂ * |ε| + C₁ * |ε| := add_le_add hbd₂' (hbd₁ hε)
      _ = (C₁ + C₂) * |ε| := by ring
  · have hlim_abs : Tendsto (fun ε : ℝ ↦ (C₁ + C₂) * |ε|) (𝓝 0) (𝓝 ((C₁ + C₂) * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simp only [abs_zero, mul_zero] at hlim_abs
    exact hlim_abs.mono_left nhdsWithin_le_nhds

/-- **`Example 3` (failure for `𝔉_all`)**: `sin(1/x)` does not satisfy `f(0) = 0 (𝔉_all)`. -/
theorem not_hasDeltaPointValue_allPosNormFamily_example3Dist :
    ¬ HasDeltaPointValue (allPosNormFamily ℝ) example3Dist 0 0 := by
  intro hdelta
  rw [hasDeltaPointValue_iff] at hdelta
  let a : ℕ → ℝ := fun n ↦ 1 / (2 * Real.pi * ((n : ℝ) + 1) + Real.pi / 6)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    dsimp only [a]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have ha_val : ∀ n : ℕ, example3Fun (a n) = 1 / 2 := fun n ↦ by
    dsimp only [example3Fun]
    split_ifs with h0
    · exact absurd h0 (ha_pos n).ne'
    · have hinv : 1 / a n = Real.pi / 6 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp only [a]
        rw [one_div_one_div, Nat.cast_add, Nat.cast_one]
        ring
      rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_six]
  have hstep : ∀ n : ℕ, ∃ (δ : ℝ) (φ_n : 𝓓((⊤ : Opens ℝ), ℝ)),
      0 < δ ∧ δ < 1 / ((n : ℝ) + 1) ∧ IsPosNormalizedTest φ_n ∧
      tsupport (φ_n : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (a n + δ) ∧
      (1 : ℝ) / 4 ≤ example3Dist (translateTest (0 : ℝ) φ_n) := by
    intro n
    have hcont_at : ContinuousAt example3Fun (a n) := by
      have hev : example3Fun =ᶠ[𝓝 (a n)] fun x : ℝ ↦ Real.sin (1 / x) := by
        filter_upwards [Ioi_mem_nhds (ha_pos n)] with x (hx : 0 < x)
        dsimp only [example3Fun]
        split_ifs with h0
        · exact absurd h0 hx.ne'
        · rfl
      rw [continuousAt_congr hev]
      exact Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div continuousAt_id (ha_pos n).ne')
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_at (1 / 4) (by norm_num)
    let δ : ℝ := min (δ₀ / 2) (1 / (2 * ((n : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
    have hδ_lt_n : δ < 1 / ((n : ℝ) + 1) := by
      refine (min_le_right _ _).trans_lt ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    obtain ⟨φ_n, hφ_n_supp_ball, hφ_n_nn, hφ_n_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one
        (Ω := (⊤ : Opens ℝ)) (n := (⊤ : ℕ∞)) (μ := volume)
        (U := Metric.ball (a n) δ) Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ_pos)
        (subset_univ _)
    have hφ_n_pos : IsPosNormalizedTest φ_n :=
      (isPosNormalizedTest_iff φ_n).mpr ⟨hφ_n_nn, hφ_n_int⟩
    have hφ_n_supp0 : tsupport (φ_n : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (a n + δ) := by
      intro x hx
      have hx_an := Metric.mem_ball.mp (hφ_n_supp_ball hx)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have htri : |x| ≤ |x - a n| + |a n| := by
        simpa using abs_add_le (x - a n) (a n)
      rw [Real.dist_eq] at hx_an
      rw [abs_of_pos (ha_pos n)] at htri
      linarith
    have hpair_ge : (1 : ℝ) / 4 ≤ example3Dist (translateTest (0 : ℝ) φ_n) := by
      rw [translateTest_zero]
      dsimp only [example3Dist]
      rw [Distribution.ofFun_apply (locallyIntegrable_example3Fun.locallyIntegrableOn _)]
      have hint_lhs : Integrable (fun x : ℝ ↦ (1 / 4 : ℝ) * φ_n x) volume :=
        ((φ_n.continuous.integrable_of_hasCompactSupport φ_n.hasCompactSupport).const_mul _)
      have hint_rhs : Integrable (fun x : ℝ ↦ φ_n x • example3Fun x) volume := by
        have hloc : IntegrableOn (fun x : ℝ ↦ φ_n x * example3Fun x)
            (tsupport (φ_n : ℝ → ℝ)) volume :=
          (locallyIntegrable_example3Fun.integrableOn_isCompact
            φ_n.hasCompactSupport.isCompact).mul_continuousOn
            φ_n.continuous.continuousOn φ_n.hasCompactSupport.isCompact |>.congr_fun
            (fun x _ ↦ mul_comm _ _) (isClosed_tsupport _).measurableSet
        have heq_ind : (fun x : ℝ ↦ φ_n x • example3Fun x) =
            (tsupport (φ_n : ℝ → ℝ)).indicator (fun x : ℝ ↦ φ_n x * example3Fun x) := by
          ext x
          by_cases hx : x ∈ tsupport (φ_n : ℝ → ℝ)
          · simp [hx, smul_eq_mul]
          · simp [hx, image_eq_zero_of_notMem_tsupport hx]
        rw [heq_ind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
        exact hloc
      have hpt : ∀ x : ℝ, (1 / 4 : ℝ) * φ_n x ≤ φ_n x • example3Fun x := fun x ↦ by
        rw [smul_eq_mul]
        by_cases hx : x ∈ tsupport (φ_n : ℝ → ℝ)
        · have hx_ball := hφ_n_supp_ball hx
          have hx_δ₀ : dist x (a n) < δ₀ :=
            (Metric.mem_ball.mp hx_ball).trans_le
              ((min_le_left _ _).trans (half_le_self hδ₀_pos.le))
          have hdist_val := hδ₀ hx_δ₀
          rw [Real.dist_eq, ha_val n, abs_lt] at hdist_val
          nlinarith [(isPosNormalizedTest_iff φ_n).mp hφ_n_pos |>.1 x]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      calc (1 : ℝ) / 4 = (1 / 4 : ℝ) * ∫ x : ℝ, φ_n x := by
            rw [((isPosNormalizedTest_iff φ_n).mp hφ_n_pos).2, mul_one]
        _ = ∫ x : ℝ, (1 / 4 : ℝ) * φ_n x := (integral_const_mul _ _).symm
        _ ≤ ∫ x : ℝ, φ_n x • example3Fun x := integral_mono hint_lhs hint_rhs hpt
    exact ⟨δ, φ_n, hδ_pos, hδ_lt_n, hφ_n_pos, hφ_n_supp0, hpair_ge⟩
  choose δ φ hδ_pos hδ_lt hφ_pos hφ_supp hpair_ge using hstep
  have hrad_lim : Tendsto (fun n : ℕ ↦ a n + δ n) atTop (𝓝 0) := by
    have ha_lim : Tendsto a atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1) + Real.pi / 6) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by positivity : 0 < 2 * Real.pi)).atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hden).congr fun n ↦ by simp [a]
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (hδ_pos n).le) (fun n ↦ (hδ_lt n).le)
        ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
            fun n ↦ by simp)
    simpa using ha_lim.add hδ_lim
  have hφ_delta : IsTestDeltaSeq φ :=
    isTestDeltaSeq_of_tsupport_subset_ball hφ_pos
      ⟨fun n ↦ a n + δ n, fun n ↦ add_pos (ha_pos n) (hδ_pos n), hrad_lim, hφ_supp⟩
  have hlim0 := hdelta φ (mem_allPosNormFamily_iff.mpr ⟨hφ_delta, hφ_pos⟩)
  have hge0 : (1 : ℝ) / 4 ≤ 0 :=
    ge_of_tendsto' hlim0 hpair_ge
  norm_num at hge0

section GeneralDimensionAllDelta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`Lemma last lemma` (`(a)`, compact-closure repair)**: if `{φ_n}` is a delta sequence of
nonnegative test functions, `U` is a neighborhood of `0`, and `closure B` is compact, then
`‖φ_n‖_{L¹(B \ U)} → 0` as `n → ∞`. -/
theorem tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_nonneg
    {φ : ℕ → 𝓓((⊤ : Opens E), ℝ)} (hφ : IsTestDeltaSeq φ)
    (hφ_nonneg : ∀ (n : ℕ) (x : E), 0 ≤ φ n x)
    {B U : Set E} (hU : U ∈ 𝓝 (0 : E))
    (hB_cpt : IsCompact (closure B)) :
    Tendsto (fun n : ℕ ↦ ∫ x in B \ U, φ n x) atTop (𝓝 0) := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  let K : Set E := closure B \ Metric.ball (0 : E) r
  have hK : IsCompact K := hB_cpt.diff Metric.isOpen_ball
  have hK0 : K ⊆ ({0}ᶜ : Set E) := fun x hx h0 ↦ by
    rw [mem_singleton_iff] at h0
    subst h0
    exact hx.2 (Metric.mem_ball_self hr)
  obtain ⟨ψ, hψ_01, hψ_K1, hψ_supp⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (Ω := (⊤ : Opens E)) (n := (⊤ : ℕ∞))
      hK isOpen_compl_singleton hK0 (subset_univ _)
  have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hψ_supp hm rfl
  have hψ_nn : ∀ x : E, 0 ≤ ψ x := fun x ↦ (hψ_01 x).1
  have hψ_K : ∀ x ∈ K, ψ x = 1 := fun x hx ↦ hψ_K1.self_of_nhdsSet x hx
  have hlim_ψ : Tendsto (fun n : ℕ ↦ ∫ x : E, ψ x * φ n x) atTop (𝓝 0) := by
    have h1 := (isTestDeltaSeq_iff φ).mp hφ ψ
    rw [hψ0] at h1
    refine h1.congr fun n ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  refine squeeze_zero (fun n ↦ integral_nonneg fun x ↦ hφ_nonneg n x) (fun n ↦ ?_) hlim_ψ
  have hBU_sub : B \ U ⊆ K := fun x hx ↦
    ⟨subset_closure hx.1, fun hm ↦ hx.2 (hrU hm)⟩
  have hint_φ : Integrable (fun x : E ↦ φ n x) volume :=
    (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
  have hint_prod : Integrable (fun x : E ↦ ψ x * φ n x) volume :=
    (ψ.continuous.mul (φ n).continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_right
  calc ∫ x in B \ U, φ n x
      ≤ ∫ x in K, φ n x :=
        setIntegral_mono_set hint_φ.integrableOn (Eventually.of_forall fun x ↦ hφ_nonneg n x)
          (Eventually.of_forall hBU_sub)
    _ = ∫ x in K, ψ x * φ n x := by
        refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hx ↦ ?_
        rw [hψ_K x hx, one_mul]
    _ ≤ ∫ x : E, ψ x * φ n x :=
        setIntegral_le_integral hint_prod (Eventually.of_forall fun x ↦
          mul_nonneg (hψ_nn x) (hφ_nonneg n x))

/-- **`Lemma last lemma` (`(a)`, normalized repair for general sets `B`)**: if `{φ_n}` is a delta
sequence of positive normalized test functions (`∫ φ_n = 1`) and `U` is a neighborhood of `0`,
then `‖φ_n‖_{L¹(B \ U)} → 0` as `n → ∞` for every set `B : Set E` (without compactness of
`closure B`). -/
theorem tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_isPosNormalizedTest
    {φ : ℕ → 𝓓((⊤ : Opens E), ℝ)} (hφ : IsTestDeltaSeq φ)
    (hφ_pos : ∀ n : ℕ, IsPosNormalizedTest (φ n))
    {B U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    Tendsto (fun n : ℕ ↦ ∫ x in B \ U, φ n x) atTop (𝓝 0) := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
  obtain ⟨ψ, hψ_01, hψ_ball1, hψ_supp⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (Ω := (⊤ : Opens E)) (n := (⊤ : ℕ∞))
      (isCompact_closedBall (0 : E) (r / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (half_lt_self hr)) (subset_univ _)
  have hψ0 : ψ 0 = 1 :=
    hψ_ball1.self_of_nhdsSet 0 (Metric.mem_closedBall_self (half_pos hr).le)
  have hψ_le1 : ∀ x : E, ψ x ≤ 1 := fun x ↦ (hψ_01 x).2
  have hψ_comp_ball : ∀ x ∉ Metric.ball (0 : E) r, ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_supp hm)
  have hlim_sub : Tendsto (fun n : ℕ ↦ 1 - ∫ x : E, ψ x * φ n x) atTop (𝓝 0) := by
    have h1 := (isTestDeltaSeq_iff φ).mp hφ ψ
    rw [hψ0] at h1
    have hlim' : Tendsto (fun n : ℕ ↦ 1 - ∫ x : E, φ n x * ψ x) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub h1
    rw [sub_self] at hlim'
    refine hlim'.congr fun n ↦ ?_
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  refine squeeze_zero (fun n ↦ integral_nonneg fun x ↦ ((isPosNormalizedTest_iff _).mp
    (hφ_pos n)).1 x) (fun n ↦ ?_) hlim_sub
  have hφ_nn : ∀ x : E, 0 ≤ φ n x := ((isPosNormalizedTest_iff (φ n)).mp (hφ_pos n)).1
  have hφ_int : Integrable (fun x : E ↦ φ n x) volume :=
    (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
  have hprod_int : Integrable (fun x : E ↦ ψ x * φ n x) volume :=
    (ψ.continuous.mul (φ n).continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_right
  have hBU_sub : B \ U ⊆ (Metric.ball (0 : E) r)ᶜ := fun x hx hm ↦ hx.2 (hrU hm)
  calc ∫ x in B \ U, φ n x
      ≤ ∫ x in (Metric.ball (0 : E) r)ᶜ, φ n x :=
        setIntegral_mono_set hφ_int.integrableOn (Eventually.of_forall hφ_nn)
          (Eventually.of_forall hBU_sub)
    _ ≤ ∫ x : E, (1 - ψ x) * φ n x := by
        have hint_diff : Integrable (fun x : E ↦ (1 - ψ x) * φ n x) volume := by
          have heq : (fun x : E ↦ (1 - ψ x) * φ n x) = fun x ↦ φ n x - ψ x * φ n x := by
            ext x; ring
          rw [heq]
          exact hφ_int.sub hprod_int
        have hnn_diff : ∀ x : E, 0 ≤ (1 - ψ x) * φ n x := fun x ↦
          mul_nonneg (sub_nonneg.mpr (hψ_le1 x)) (hφ_nn x)
        calc ∫ x in (Metric.ball (0 : E) r)ᶜ, φ n x
            = ∫ x in (Metric.ball (0 : E) r)ᶜ, (1 - ψ x) * φ n x := by
                refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet.compl fun x hx ↦ ?_
                rw [hψ_comp_ball x hx, sub_zero, one_mul]
          _ ≤ ∫ x : E, (1 - ψ x) * φ n x :=
                setIntegral_le_integral hint_diff (Eventually.of_forall hnn_diff)
    _ = 1 - ∫ x : E, ψ x * φ n x := by
        have heq : (fun x : E ↦ (1 - ψ x) * φ n x) = fun x ↦ φ n x - ψ x * φ n x := by
          ext x; ring
        rw [heq, integral_sub hφ_int hprod_int, ((isPosNormalizedTest_iff (φ n)).mp (hφ_pos n)).2]

/-- **`Lemma last lemma` counterexample (without compactness of `closure B` or normalization)**:
in `E = ℝ`, taking `B = univ`, `U = ball 0 1`, and `φ_n = standardDeltaSeq χ₀ n +
translateTest (n + 2) χ₀` (where `χ₀` is a positive normalized test function supported in
`ball 0 (1 / 2)`), `{φ_n}` is a delta sequence of nonnegative test functions satisfying all literal
hypotheses of `Lemma last lemma`, yet `∫ x in B \ U, φ_n x = 1` for every `n : ℕ`. -/
theorem exists_not_tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_nonneg :
    ∃ (φ : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)) (B U : Set ℝ),
      IsTestDeltaSeq φ ∧ (∀ (n : ℕ) (x : ℝ), 0 ≤ φ n x) ∧
      B ∈ 𝓝 (0 : ℝ) ∧ U ∈ 𝓝 (0 : ℝ) ∧
      ¬ Tendsto (fun n : ℕ ↦ ∫ x in B \ U, φ n x) atTop (𝓝 0) := by
  obtain ⟨χ₀, hχ₀_supp, hχ₀_nn, hχ₀_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one
      (Ω := (⊤ : Opens ℝ)) (n := (⊤ : ℕ∞)) (μ := volume)
      (U := Metric.ball (0 : ℝ) (1 / 2)) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (by norm_num)) (subset_univ _)
  have hχ₀_pos : IsPosNormalizedTest χ₀ := (isPosNormalizedTest_iff χ₀).mpr ⟨hχ₀_nn, hχ₀_int⟩
  let φ : ℕ → 𝓓((⊤ : Opens ℝ), ℝ) := fun n ↦
    standardDeltaSeq χ₀ n + translateTest ((n : ℝ) + 2) χ₀
  have hφ_nn : ∀ (n : ℕ) (x : ℝ), 0 ≤ φ n x := fun n x ↦ by
    change 0 ≤ standardDeltaSeq χ₀ n x + translateTest ((n : ℝ) + 2) χ₀ x
    exact add_nonneg
      (((isPosNormalizedTest_iff _).mp (isPosNormalizedTest_standardDeltaSeq hχ₀_pos n)).1 x)
      (by rw [translateTest_apply]; exact hχ₀_nn _)
  have hφ_delta : IsTestDeltaSeq φ := by
    rw [isTestDeltaSeq_iff]
    intro ψ
    have hstd := (isTestDeltaSeq_iff _).mp (isTestDeltaSeq_standardDeltaSeq hχ₀_pos) ψ
    obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (max R₀ 0 + 1)
    have htail : ∀ n ≥ N, ∫ x : ℝ, translateTest ((n : ℝ) + 2) χ₀ x * ψ x = 0 := by
      intro n hn
      have hzero : ∀ x : ℝ, translateTest ((n : ℝ) + 2) χ₀ x * ψ x = 0 := fun x ↦ by
        by_cases hx : x - ((n : ℝ) + 2) ∈ tsupport (χ₀ : ℝ → ℝ)
        · have hx_ball : |x - ((n : ℝ) + 2)| < 1 / 2 := by
            simpa [Metric.mem_ball, dist_zero_right] using hχ₀_supp hx
          have hNx : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have hx_gt : R₀ < |x| := by
            have h1 := (abs_lt.mp hx_ball).1
            have h2 : max R₀ 0 + 1 < (N : ℝ) := hN
            have h3 : R₀ < x := by linarith [le_max_left R₀ 0]
            exact h3.trans_le (le_abs_self x)
          have hx_not : x ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
            have hm' : |x| ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
            linarith
          rw [image_eq_zero_of_notMem_tsupport hx_not, mul_zero]
        · rw [translateTest_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]
      simp_rw [hzero, integral_zero]
    have hev_shift : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, translateTest ((n : ℝ) + 2) χ₀ x * ψ x)
        atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := N) htail
    have hsum_lim :
        Tendsto (fun n : ℕ ↦ (∫ x : ℝ, standardDeltaSeq χ₀ n x * ψ x) +
          ∫ x : ℝ, translateTest ((n : ℝ) + 2) χ₀ x * ψ x) atTop (𝓝 (ψ 0 + 0)) :=
      hstd.add hev_shift
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr fun n ↦ ?_
    have hint1 : Integrable (fun x : ℝ ↦ standardDeltaSeq χ₀ n x * ψ x) volume :=
      ((standardDeltaSeq χ₀ n).continuous.mul ψ.continuous).integrable_of_hasCompactSupport
        (standardDeltaSeq χ₀ n).hasCompactSupport.mul_right
    have hint2 : Integrable (fun x : ℝ ↦ translateTest ((n : ℝ) + 2) χ₀ x * ψ x) volume :=
      ((translateTest ((n : ℝ) + 2) χ₀).continuous.mul ψ.continuous).integrable_of_hasCompactSupport
        (translateTest ((n : ℝ) + 2) χ₀).hasCompactSupport.mul_right
    have heq : (fun x : ℝ ↦ φ n x * ψ x) =
        fun x : ℝ ↦ standardDeltaSeq χ₀ n x * ψ x + translateTest ((n : ℝ) + 2) χ₀ x * ψ x := by
      ext x
      dsimp only [φ]
      change (standardDeltaSeq χ₀ n x + translateTest ((n : ℝ) + 2) χ₀ x) * ψ x = _
      ring
    rw [heq, integral_add hint1 hint2]
  refine ⟨φ, univ, Metric.ball (0 : ℝ) 1, hφ_delta, hφ_nn, univ_mem,
    Metric.ball_mem_nhds (0 : ℝ) one_pos, ?_⟩
  have hval : ∀ n : ℕ, ∫ x in (univ : Set ℝ) \ Metric.ball (0 : ℝ) 1, φ n x = 1 := by
    intro n
    have hstd_zero : ∀ x ∈ (univ : Set ℝ) \ Metric.ball (0 : ℝ) 1,
        standardDeltaSeq χ₀ n x = 0 := by
      intro x hx
      rw [standardDeltaSeq_apply]
      have hx_ge : 1 ≤ |x| := by
        simpa [Metric.mem_ball, dist_zero_right] using hx.2
      have hnot : ((n : ℝ) + 1) • x ∉ tsupport (χ₀ : ℝ → ℝ) := fun hm ↦ by
        have hm' : |((n : ℝ) + 1) * x| < 1 / 2 := by
          simpa [Metric.mem_ball, dist_zero_right, smul_eq_mul] using hχ₀_supp hm
        rw [abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)] at hm'
        have h1 : 1 ≤ ((n : ℝ) + 1) * |x| := by nlinarith
        linarith
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have htr_supp : ∀ x ∉ (univ : Set ℝ) \ Metric.ball (0 : ℝ) 1,
        translateTest ((n : ℝ) + 2) χ₀ x = 0 := by
      intro x hx
      have hx_ball : |x| < 1 := by
        by_contra hnot
        exact hx ⟨trivial, by simpa [Metric.mem_ball, dist_zero_right] using hnot⟩
      have hnot : x - ((n : ℝ) + 2) ∉ tsupport (χ₀ : ℝ → ℝ) := fun hm ↦ by
        have hm' : |x - ((n : ℝ) + 2)| < 1 / 2 := by
          simpa [Metric.mem_ball, dist_zero_right] using hχ₀_supp hm
        have h1 := (abs_lt.mp hm').1
        have h2 := (abs_lt.mp hx_ball).2
        linarith
      rw [translateTest_apply, image_eq_zero_of_notMem_tsupport hnot]
    calc ∫ x in (univ : Set ℝ) \ Metric.ball (0 : ℝ) 1, φ n x
        = ∫ x in (univ : Set ℝ) \ Metric.ball (0 : ℝ) 1,
            translateTest ((n : ℝ) + 2) χ₀ x := by
          refine setIntegral_congr_fun
            (MeasurableSet.univ.diff Metric.isOpen_ball.measurableSet) fun x hx ↦ ?_
          change standardDeltaSeq χ₀ n x + translateTest ((n : ℝ) + 2) χ₀ x = _
          rw [hstd_zero x hx, zero_add]
      _ = ∫ x : ℝ, translateTest ((n : ℝ) + 2) χ₀ x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero htr_supp
      _ = 1 := by
          have heq : (fun x : ℝ ↦ translateTest ((n : ℝ) + 2) χ₀ x) =
              fun x : ℝ ↦ χ₀ (x + (-((n : ℝ) + 2))) := by
            ext x; simp [translateTest_apply, sub_eq_add_neg]
          rw [heq, integral_add_right_eq_self, hχ₀_int]
  intro hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ)) tendsto_const_nhds
    (hlim.congr hval)
  norm_num at h10

private lemma isPosNormalizedTest_translateTest_neg_mono
    {x₀ : E} {r : ℝ} (φ : 𝓓(⟨Metric.ball x₀ r, Metric.isOpen_ball⟩, ℝ))
    (hφ : IsPosNormalizedTest φ) :
    IsPosNormalizedTest
      (translateTest (-x₀) (TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) φ)) := by
  rw [isPosNormalizedTest_iff] at hφ ⊢
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [translateTest_apply, TestFunction.monoCLM_apply]
    split_ifs
    · exact hφ.1 _
    · exact le_rfl
  · have heq :
        (fun x : E ↦
          translateTest (-x₀)
            (TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) φ) x) =
        fun x : E ↦
          (TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) φ : E → ℝ) (x + x₀) := by
      ext x
      simp [translateTest_apply, sub_eq_add_neg, neg_neg]
    rw [heq, integral_add_right_eq_self]
    have hmono : ∀ x : E,
        (TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) φ : E → ℝ) x = φ x :=
      fun x ↦ by simp [TestFunction.monoCLM_apply]
    simp_rw [hmono]
    exact hφ.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_translateTest_neg_mono_subset_ball
    {x₀ : E} {r : ℝ} (φ : 𝓓(⟨Metric.ball x₀ r, Metric.isOpen_ball⟩, ℝ)) :
    tsupport
        (translateTest (-x₀)
          (TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) φ) : E → ℝ) ⊆
      Metric.ball (0 : E) r := by
  have hcl : IsClosed {x : E | x + x₀ ∈ tsupport (φ : E → ℝ)} :=
    (isClosed_tsupport _).preimage (continuous_add_const x₀)
  refine (closure_minimal (fun x hx ↦ ?_) hcl).trans fun x hx ↦ ?_
  · by_contra hx_not
    refine hx ?_
    simp only [translateTest_apply, TestFunction.monoCLM_apply, sub_neg_eq_add]
    split_ifs
    · exact image_eq_zero_of_notMem_tsupport hx_not
    · rfl
  · have hx_ball := Metric.mem_ball.mp (φ.tsupport_subset hx)
    rw [Metric.mem_ball, dist_zero_right]
    simpa [dist_eq_norm, add_sub_cancel_right] using hx_ball

private lemma integrableOn_mul_test_ball {x₀ : E} {r : ℝ} {g : E → ℝ}
    (hg : IntegrableOn g (Metric.ball x₀ r) volume) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    IntegrableOn (fun x : E ↦ g x * φ x) (Metric.ball x₀ r) volume :=
  hg.mul_bdd φ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ BoundedContinuousFunction.norm_coe_le_norm (φ : E →ᵇ ℝ) x)

private lemma ae_abs_le_of_memLp_top_ball {x₀ : E} {r : ℝ} {g : E → ℝ}
    (hg : MemLp g ∞ (volume.restrict (Metric.ball x₀ r))) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)),
      |g x| ≤ (eLpNorm g ∞ (volume.restrict (Metric.ball x₀ r))).toReal := by
  have hae0 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)),
      ‖g x‖ₑ ≤ eLpNorm g ∞ (volume.restrict (Metric.ball x₀ r)) := by
    rw [eLpNorm_exponent_top]
    · exact eNorm_ae_le_eLpNormEssSup g _
    · exact hg.aestronglyMeasurable
  filter_upwards [hae0] with x hx
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  exact hx

private lemma integrableOn_ball_of_memLp_top {x₀ : E} {r : ℝ} {g : E → ℝ}
    (hg : MemLp g ∞ (volume.restrict (Metric.ball x₀ r))) :
    IntegrableOn g (Metric.ball x₀ r) volume :=
  IntegrableOn.of_bound measure_ball_lt_top hg.aestronglyMeasurable _
    (by simpa [Real.norm_eq_abs] using ae_abs_le_of_memLp_top_ball hg)

private lemma ae_abs_add_left_le_ball {x₀ : E} {r C : ℝ} {g : E → ℝ}
    (hae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), |g x| ≤ C) :
    ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : E) r)), |g (x₀ + y)| ≤ C := by
  have hpre : ((· + x₀) ⁻¹' Metric.ball x₀ r) = Metric.ball (0 : E) r := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  have hmp : MeasurePreserving (fun y : E ↦ y + x₀)
      (volume.restrict (Metric.ball (0 : E) r))
      (volume.restrict (Metric.ball x₀ r)) := by
    rw [← hpre]
    exact (measurePreserving_add_right volume x₀).restrict_preimage
      Metric.isOpen_ball.measurableSet
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with y hy
  simpa [add_comm y x₀] using hy

/-- **`Prop LastS 1` (forward direction, `(cond A)` → `(1)` & `(2)`)**: if
`f(x₀) = γ (𝔉_all)` holds for all delta sequences of positive normalized test functions, then:
(1) `f` is represented on some ball `B(x₀, r*)` (`r* > 0`) by a function `f₀ ∈ L^∞(B(x₀, r*))`; and
(2) for any such `L^∞` representative `f₀` on `B(x₀, r*)`, `‖f₀ - γ‖_{L^∞(B(x₀, r))} → 0` as
`r → 0⁺`. -/
theorem exists_ball_memLp_top_and_tendsto_eLpNorm_sub_const
    (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ)
    (h : HasDeltaPointValue (allPosNormFamily E) f x₀ γ) :
    (∃ r_star : ℝ, 0 < r_star ∧ ∃ f₀ : E → ℝ,
      MemLp f₀ ∞ (volume.restrict (Metric.ball x₀ r_star)) ∧
      ∀ ψ : 𝓓(⟨Metric.ball x₀ r_star, Metric.isOpen_ball⟩, ℝ),
        Distribution.restrictCLM f ψ = ∫ x in Metric.ball x₀ r_star, f₀ x * ψ x) ∧
    (∀ f₀ : E → ℝ,
      (∃ r_star : ℝ, 0 < r_star ∧
        MemLp f₀ ∞ (volume.restrict (Metric.ball x₀ r_star)) ∧
        ∀ ψ : 𝓓(⟨Metric.ball x₀ r_star, Metric.isOpen_ball⟩, ℝ),
          Distribution.restrictCLM f ψ = ∫ x in Metric.ball x₀ r_star, f₀ x * ψ x) →
      Tendsto
        (fun r : ℝ ↦
          (eLpNorm (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r))).toReal)
        (𝓝[>] 0) (𝓝 0)) := by
  rw [hasDeltaPointValue_iff] at h
  have hpart1 : ∃ r_star : ℝ, 0 < r_star ∧ ∃ f₀ : E → ℝ,
      MemLp f₀ ∞ (volume.restrict (Metric.ball x₀ r_star)) ∧
      ∀ ψ : 𝓓(⟨Metric.ball x₀ r_star, Metric.isOpen_ball⟩, ℝ),
        Distribution.restrictCLM f ψ = ∫ x in Metric.ball x₀ r_star, f₀ x * ψ x := by
    by_contra hno
    push Not at hno
    have hstep : ∀ n : ℕ, ∃ φ_n : 𝓓(⟨Metric.ball x₀ (1 / ((n : ℝ) + 1)), Metric.isOpen_ball⟩, ℝ),
        IsPosNormalizedTest φ_n ∧ ((n : ℝ) + 1) < |Distribution.restrictCLM f φ_n| := by
      intro n
      have hrn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hnot_bdd : ¬ ∃ M : ℝ, 0 < M ∧
          ∀ φ : 𝓓(⟨Metric.ball x₀ (1 / ((n : ℝ) + 1)), Metric.isOpen_ball⟩, ℝ),
            IsPosNormalizedTest φ → |Distribution.restrictCLM f φ| ≤ M := by
        intro hbdd
        obtain ⟨f₀, hf₀_mem, hf₀_rep⟩ :=
          (exists_memLp_top_iff_bdd_posNormalizedTest f
            ⟨Metric.ball x₀ (1 / ((n : ℝ) + 1)), Metric.isOpen_ball⟩).mpr hbdd
        obtain ⟨ψ_bad, hψ_bad⟩ := hno (1 / ((n : ℝ) + 1)) hrn f₀ hf₀_mem
        exact hψ_bad (hf₀_rep ψ_bad)
      push Not at hnot_bdd
      obtain ⟨φ_n, hφ_n, hgt⟩ := hnot_bdd ((n : ℝ) + 1) (by positivity)
      exact ⟨φ_n, hφ_n, hgt⟩
    choose φ_n hφ_n_pos hφ_n_gt using hstep
    let ψ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun n ↦
      translateTest (-x₀) (TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) (φ_n n))
    have hψ_pos : ∀ n : ℕ, IsPosNormalizedTest (ψ n) := fun n ↦
      isPosNormalizedTest_translateTest_neg_mono (φ_n n) (hφ_n_pos n)
    have hψ_supp : ∀ n : ℕ,
        tsupport (ψ n : E → ℝ) ⊆ Metric.ball (0 : E) (1 / ((n : ℝ) + 1)) :=
      fun n ↦ tsupport_translateTest_neg_mono_subset_ball (φ_n n)
    have hψ_delta : IsTestDeltaSeq ψ :=
      isTestDeltaSeq_of_tsupport_subset_ball hψ_pos
        ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity,
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
              fun n ↦ by simp,
          hψ_supp⟩
    have hlim := (h ψ (mem_allPosNormFamily_iff.mpr ⟨hψ_delta, hψ_pos⟩)).norm
    have hpair_eq : ∀ n : ℕ, ‖f (translateTest x₀ (ψ n))‖ = |Distribution.restrictCLM f (φ_n n)| :=
      fun n ↦ by
        have ht :
            translateTest x₀ (ψ n) =
              TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) (φ_n n) := by
          dsimp only [ψ]
          rw [translateTest_translateTest, add_neg_cancel, translateTest_zero]
        rw [ht, ← Distribution.restrictCLM_apply, Real.norm_eq_abs]
    simp_rw [hpair_eq] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    obtain ⟨M, hM⟩ := exists_nat_gt (‖γ‖ + 1)
    let n : ℕ := max N M
    have hn1 := hN n (le_max_left N M)
    have hn2 := hφ_n_gt n
    rw [Real.dist_eq, abs_lt] at hn1
    have hM_le : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N M)
    linarith [abs_nonneg (Distribution.restrictCLM f (φ_n n))]
  refine ⟨hpart1, ?_⟩
  rintro f₀ ⟨r_star, hr_star, hf₀_mem, hf₀_rep⟩
  let g : ℝ → ℝ := fun r ↦
    (eLpNorm (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r))).toReal
  have hg_mono : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ r_star → g r₁ ≤ g r₂ := by
    intro r₁ r₂ _ hr₁₂ hr₂s
    have hsub₁₂ : Metric.ball x₀ r₁ ⊆ Metric.ball x₀ r₂ := Metric.ball_subset_ball hr₁₂
    have hsub₂s : Metric.ball x₀ r₂ ⊆ Metric.ball x₀ r_star := Metric.ball_subset_ball hr₂s
    have hmem₂ : MemLp (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r₂)) :=
      (hf₀_mem.mono_measure (Measure.restrict_mono hsub₂s le_rfl)).sub (memLp_top_const γ)
    exact ENNReal.toReal_mono hmem₂.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub₁₂ le_rfl))
  by_contra hnot_tendsto
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot_tendsto
  push Not at hnot_tendsto
  obtain ⟨C, hC_pos, hC⟩ := hnot_tendsto
  have hC_all : ∀ n : ℕ, C ≤ g (r_star / ((n : ℝ) + 2)) := by
    intro n
    have hrn_pos : 0 < r_star / ((n : ℝ) + 2) := by positivity
    have hrn_lt : r_star / ((n : ℝ) + 2) < r_star := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨r, hr_mem, hr_dist, hr_ge⟩ := hC (r_star / ((n : ℝ) + 2)) hrn_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_mem] at hr_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hr_ge
    exact hr_ge.trans (hg_mono hr_mem hr_dist.le hrn_lt.le)
  let γ_dist : 𝓓'((⊤ : Opens E), ℝ) := Distribution.ofFun (⊤ : Opens E) (fun _ : E ↦ γ) volume ⊤
  have hstep : ∀ n : ℕ,
      ∃ φ_n : 𝓓(⟨Metric.ball x₀ (r_star / ((n : ℝ) + 2)), Metric.isOpen_ball⟩, ℝ),
        IsPosNormalizedTest φ_n ∧ C / 2 < |Distribution.restrictCLM f φ_n - γ| := by
    intro n
    let rn : ℝ := r_star / ((n : ℝ) + 2)
    have hrn_pos : 0 < rn := by dsimp only [rn]; positivity
    have hrn_lt : rn < r_star := by
      dsimp only [rn]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    let Un : Opens E := ⟨Metric.ball x₀ rn, Metric.isOpen_ball⟩
    let B_star : Opens E := ⟨Metric.ball x₀ r_star, Metric.isOpen_ball⟩
    have hUn_ne : (Un : Set E).Nonempty := ⟨x₀, Metric.mem_ball_self hrn_pos⟩
    have hsub_Un : (Un : Set E) ⊆ (B_star : Set E) := Metric.ball_subset_ball hrn_lt.le
    have hmem_Un : MemLp (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Un : Set E)) :=
      (hf₀_mem.mono_measure (Measure.restrict_mono hsub_Un le_rfl)).sub (memLp_top_const γ)
    have hrep_Un : ∀ ψ : 𝓓(Un, ℝ),
        Distribution.restrictCLM (f - γ_dist) ψ = ∫ x in (Un : Set E), (f₀ x - γ) * ψ x := by
      intro ψ
      let ψ_star : 𝓓(B_star, ℝ) :=
        ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hsub_Un⟩
      have hrest_f : Distribution.restrictCLM f ψ = Distribution.restrictCLM f ψ_star := by
        simp only [Distribution.restrictCLM_apply]
        congr 1; ext x; simp [ψ_star, TestFunction.monoCLM_apply]
      have hset_eq : ∀ {U : Opens E} (φ : 𝓓(U, ℝ)) (h : E → ℝ),
          ∫ x in (U : Set E), h x * φ x = ∫ x : E, h x * φ x := fun φ h ↦
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]
      have hset_star_eq : (∫ x in (B_star : Set E), f₀ x * ψ_star x) =
          ∫ x in (Un : Set E), f₀ x * ψ x :=
        (hset_eq ψ_star f₀).trans (hset_eq ψ f₀).symm
      rw [map_sub, sub_apply, hrest_f, hf₀_rep ψ_star,
        show (∫ x in Metric.ball x₀ r_star, f₀ x * ψ_star x) =
          ∫ x in (B_star : Set E), f₀ x * ψ_star x from rfl,
        hset_star_eq]
      have hint_γ : Distribution.restrictCLM γ_dist ψ = ∫ x in (Un : Set E), γ * ψ x := by
        rw [Distribution.restrictCLM_apply]
        dsimp only [γ_dist]
        rw [Distribution.ofFun_apply ((locallyIntegrable_const γ).locallyIntegrableOn _),
          hset_eq ψ _]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [TestFunction.monoCLM_apply, smul_eq_mul, mul_comm]
      rw [hint_γ]
      let ψ_top : 𝓓((⊤ : Opens E), ℝ) :=
        ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans (subset_univ _)⟩
      have hint1 : IntegrableOn (fun x : E ↦ f₀ x * ψ x) (Un : Set E) volume :=
        integrableOn_mul_test_ball
          (integrableOn_ball_of_memLp_top
            (hf₀_mem.mono_measure (Measure.restrict_mono hsub_Un le_rfl)))
          ψ_top
      have hint2 : IntegrableOn (fun x : E ↦ γ * ψ x) (Un : Set E) volume :=
        ((ψ.continuous.integrable_of_hasCompactSupport
          ψ.hasCompactSupport).const_mul γ).integrableOn
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun (Opens.isOpen Un).measurableSet fun x _ ↦ by ring
    have hsup_eq := eLpNorm_top_eq_sSup_posNormalizedTest hUn_ne hmem_Un hrep_Un
    have hlt_sup : C / 2 < sSup {r : ℝ | ∃ φ : 𝓓(Un, ℝ),
        IsPosNormalizedTest φ ∧ r = |Distribution.restrictCLM (f - γ_dist) φ|} := by
      rw [← hsup_eq]
      exact (half_lt_self hC_pos).trans_le (hC_all n)
    obtain ⟨_, ⟨φ_n, hφ_n, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup
        (by
          obtain ⟨φ₀, _, hφ₀_nn, hφ₀_int⟩ :=
            TestFunction.exists_nonneg_integral_eq_one
              (Ω := Un) (n := (⊤ : ℕ∞)) (μ := volume) (Opens.isOpen Un) hUn_ne Subset.rfl
          exact ⟨_, φ₀, (isPosNormalizedTest_iff φ₀).mpr ⟨hφ₀_nn, hφ₀_int⟩, rfl⟩)
        hlt_sup
    have heq_sub :
        Distribution.restrictCLM (f - γ_dist) φ_n = Distribution.restrictCLM f φ_n - γ := by
      rw [map_sub, sub_apply]
      congr 1
      rw [Distribution.restrictCLM_apply]
      dsimp only [γ_dist]
      rw [Distribution.ofFun_apply ((locallyIntegrable_const γ).locallyIntegrableOn _)]
      have h_eq : ∫ x : E,
          (TestFunction.monoCLM ℝ (Ω₁ := Un) (Ω₂ := (⊤ : Opens E))
            (n₁ := (⊤ : ℕ∞)) (n₂ := (⊤ : ℕ∞)) φ_n : E → ℝ) x • γ = γ * ∫ x : E, φ_n x := by
        calc ∫ x : E,
            (TestFunction.monoCLM ℝ (Ω₁ := Un) (Ω₂ := (⊤ : Opens E))
              (n₁ := (⊤ : ℕ∞)) (n₂ := (⊤ : ℕ∞)) φ_n : E → ℝ) x • γ
            = ∫ x : E, γ * φ_n x := integral_congr_ae (Eventually.of_forall fun x ↦ by
                simp [TestFunction.monoCLM_apply, smul_eq_mul, mul_comm])
          _ = γ * ∫ x : E, φ_n x := integral_const_mul γ _
      rw [h_eq, ((isPosNormalizedTest_iff φ_n).mp hφ_n).2, mul_one]
    rw [heq_sub] at hgt
    exact ⟨φ_n, hφ_n, hgt⟩
  choose φ_n hφ_n_pos hφ_n_gt using hstep
  let ψ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun n ↦
    translateTest (-x₀) (TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) (φ_n n))
  have hψ_pos : ∀ n : ℕ, IsPosNormalizedTest (ψ n) := fun n ↦
    isPosNormalizedTest_translateTest_neg_mono (φ_n n) (hφ_n_pos n)
  have hψ_supp : ∀ n : ℕ,
      tsupport (ψ n : E → ℝ) ⊆ Metric.ball (0 : E) (r_star / ((n : ℝ) + 2)) :=
    fun n ↦ tsupport_translateTest_neg_mono_subset_ball (φ_n n)
  have hrn_lim : Tendsto (fun n : ℕ ↦ r_star / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
  have hψ_delta : IsTestDeltaSeq ψ :=
    isTestDeltaSeq_of_tsupport_subset_ball hψ_pos
      ⟨fun n ↦ r_star / ((n : ℝ) + 2), fun n ↦ by positivity, hrn_lim, hψ_supp⟩
  have hlim := h ψ (mem_allPosNormFamily_iff.mpr ⟨hψ_delta, hψ_pos⟩)
  have hpair_eq : ∀ n : ℕ, f (translateTest x₀ (ψ n)) = Distribution.restrictCLM f (φ_n n) :=
    fun n ↦ by
      have ht :
          translateTest x₀ (ψ n) =
            TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) (φ_n n) := by
        dsimp only [ψ]
        rw [translateTest_translateTest, add_neg_cancel, translateTest_zero]
      rw [ht, ← Distribution.restrictCLM_apply]
  simp_rw [hpair_eq] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (C / 2) (half_pos hC_pos)
  have hN1 := hN N le_rfl
  have hN2 := hφ_n_gt N
  rw [Real.dist_eq] at hN1
  linarith

/-- **`Prop LastS 1` (converse direction, `(1)` & `(2)` → `(cond A)` on `B(0, r*)`)**: if `f` is
represented on `B(x₀, r*)` (`r* > 0`) by `f₀ ∈ L^∞(B(x₀, r*))` with
`‖f₀ - γ‖_{L^∞(B(x₀, r))} → 0` as `r → 0⁺`, then `lim_{n → ∞} ⟨f(x₀ + x), ψ_n(x)⟩ = γ` for every
delta sequence `{ψ_n}` of positive normalized test functions supported in `B(0, r*)`. -/
theorem tendsto_of_isDeltaSeq_of_isPosNormalizedTest_of_subset_ball
    (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ)
    {r_star : ℝ} (hr_star : 0 < r_star) {f₀ : E → ℝ}
    (hf₀_mem : MemLp f₀ ∞ (volume.restrict (Metric.ball x₀ r_star)))
    (hf₀_rep : ∀ ψ : 𝓓(⟨Metric.ball x₀ r_star, Metric.isOpen_ball⟩, ℝ),
      Distribution.restrictCLM f ψ = ∫ x in Metric.ball x₀ r_star, f₀ x * ψ x)
    (hlim : Tendsto
      (fun r : ℝ ↦
        (eLpNorm (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r))).toReal)
      (𝓝[>] 0) (𝓝 0))
    {ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)}
    (hψ_delta : IsTestDeltaSeq ψ)
    (hψ_pos : ∀ n : ℕ, IsPosNormalizedTest (ψ n))
    (hψ_supp : ∀ n : ℕ, tsupport (ψ n : E → ℝ) ⊆ Metric.ball (0 : E) r_star) :
    Tendsto (fun n : ℕ ↦ f (translateTest x₀ (ψ n))) atTop (𝓝 γ) := by
  let B_star : Opens E := ⟨Metric.ball x₀ r_star, Metric.isOpen_ball⟩
  let M : ℝ :=
    (eLpNorm (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r_star))).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hmem_diff_star : MemLp (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r_star)) :=
    hf₀_mem.sub (memLp_top_const γ)
  have hae_M : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r_star)), |f₀ x - γ| ≤ M :=
    (ae_abs_le_of_memLp_top_ball hmem_diff_star).mono fun _ hx ↦
      hx.trans (le_add_of_nonneg_right zero_le_one)
  have hdiff_eq : ∀ n : ℕ, f (translateTest x₀ (ψ n)) - γ =
      ∫ y in Metric.ball (0 : E) r_star, (f₀ (x₀ + y) - γ) * ψ n y := by
    intro n
    have hsupp_tr : tsupport (translateTest x₀ (ψ n) : E → ℝ) ⊆ Metric.ball x₀ r_star := by
      have hcl : IsClosed {x : E | x - x₀ ∈ tsupport (ψ n : E → ℝ)} :=
        (isClosed_tsupport _).preimage (continuous_sub_right x₀)
      refine (closure_minimal (fun x hx ↦ ?_) hcl).trans fun x hx ↦ ?_
      · by_contra hx_not
        refine hx ?_
        rw [translateTest_apply]
        exact image_eq_zero_of_notMem_tsupport hx_not
      · have hy := Metric.mem_ball.mp (hψ_supp n hx)
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [dist_zero_right] using hy
    let φ_n : 𝓓(B_star, ℝ) :=
      ⟨fun x : E ↦ translateTest x₀ (ψ n) x,
        (translateTest x₀ (ψ n)).contDiff,
        (translateTest x₀ (ψ n)).hasCompactSupport,
        hsupp_tr⟩
    have hmono_φn :
        TestFunction.monoCLM ℝ (Ω₂ := (⊤ : Opens E)) (n₂ := (⊤ : ℕ∞)) φ_n =
          translateTest x₀ (ψ n) := by
      ext x
      simp [φ_n, TestFunction.monoCLM_apply]
    have hf_φn : f (translateTest x₀ (ψ n)) =
        ∫ x in Metric.ball x₀ r_star, f₀ x * translateTest x₀ (ψ n) x := by
      rw [← hmono_φn, ← Distribution.restrictCLM_apply, hf₀_rep φ_n]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      simp [φ_n]
    have hγ_φn : γ = ∫ x in Metric.ball x₀ r_star, γ * translateTest x₀ (ψ n) x := by
      have h1 : ∫ x in Metric.ball x₀ r_star, translateTest x₀ (ψ n) x =
          ∫ x : E, translateTest x₀ (ψ n) x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp_tr hm)
      have h2 : ∫ x : E, translateTest x₀ (ψ n) x = 1 := by
        have heq : (fun x : E ↦ translateTest x₀ (ψ n) x) = fun x : E ↦ ψ n (x + (-x₀)) := by
          ext x; simp [translateTest_apply, sub_eq_add_neg]
        rw [heq, integral_add_right_eq_self]
        exact ((isPosNormalizedTest_iff (ψ n)).mp (hψ_pos n)).2
      rw [integral_const_mul, h1, h2, mul_one]
    have hint1 : IntegrableOn (fun x : E ↦ f₀ x * translateTest x₀ (ψ n) x)
        (Metric.ball x₀ r_star) volume :=
      integrableOn_mul_test_ball (integrableOn_ball_of_memLp_top hf₀_mem)
        (translateTest x₀ (ψ n))
    have hint2 : IntegrableOn (fun x : E ↦ γ * translateTest x₀ (ψ n) x)
        (Metric.ball x₀ r_star) volume :=
      (((translateTest x₀ (ψ n)).continuous.integrable_of_hasCompactSupport
        (translateTest x₀ (ψ n)).hasCompactSupport).const_mul γ).integrableOn
    have hsub_x : f (translateTest x₀ (ψ n)) - γ =
        ∫ x in Metric.ball x₀ r_star, (f₀ x - γ) * translateTest x₀ (ψ n) x := by
      conv_lhs => rw [hf_φn, hγ_φn]
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by ring
    rw [hsub_x]
    have hind_eq : ∀ y : E,
        (Metric.ball x₀ r_star).indicator
            (fun x : E ↦ (f₀ x - γ) * translateTest x₀ (ψ n) x) (y + x₀) =
          (Metric.ball (0 : E) r_star).indicator (fun z : E ↦ (f₀ (x₀ + z) - γ) * ψ n z) y := by
      intro y
      by_cases hy : y ∈ Metric.ball (0 : E) r_star
      · have hy' : y + x₀ ∈ Metric.ball x₀ r_star := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        rw [indicator_of_mem hy', indicator_of_mem hy, translateTest_apply,
          add_sub_cancel_right, add_comm y x₀]
      · have hy' : y + x₀ ∉ Metric.ball x₀ r_star := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        rw [indicator_of_notMem hy', indicator_of_notMem hy]
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_add_right_eq_self
        ((Metric.ball x₀ r_star).indicator (fun x : E ↦ (f₀ x - γ) * translateTest x₀ (ψ n) x)) x₀]
    simp_rw [hind_eq]
    exact integral_indicator Metric.isOpen_ball.measurableSet
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (1 + M))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim η hη_pos
  let r₀ : ℝ := min (r_star / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr_star) (half_pos hδ_pos)
  have hr₀_lt_star : r₀ < r_star :=
    (min_le_left _ _).trans_lt (half_lt_self hr_star)
  have hr₀_lt_δ : r₀ < δ :=
    (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hη_norm :
      (eLpNorm (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r₀))).toReal < η := by
    have h1 := hδ hr₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; exact hr₀_lt_δ)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
  have hmem_diff_r₀ : MemLp (fun x : E ↦ f₀ x - γ) ∞ (volume.restrict (Metric.ball x₀ r₀)) :=
    hmem_diff_star.mono_measure
      (Measure.restrict_mono (Metric.ball_subset_ball hr₀_lt_star.le) le_rfl)
  have hae_η : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)), |f₀ x - γ| ≤ η :=
    (ae_abs_le_of_memLp_top_ball hmem_diff_r₀).mono fun _ hx ↦ hx.trans hη_norm.le
  have htail_lim : Tendsto
      (fun n : ℕ ↦ ∫ y in Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀, ψ n y)
      atTop (𝓝 0) :=
    tendsto_setIntegral_diff_zero_of_isDeltaSeq_of_nonneg hψ_delta
      (fun n x ↦ ((isPosNormalizedTest_iff (ψ n)).mp (hψ_pos n)).1 x)
      (Metric.ball_mem_nhds (0 : E) hr₀_pos)
      ((isCompact_closedBall (0 : E) r_star).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim η hη_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, hdiff_eq n]
  have hV_sub : Metric.ball (0 : E) r₀ ⊆ Metric.ball (0 : E) r_star :=
    Metric.ball_subset_ball hr₀_lt_star.le
  have hint_ball_star : IntegrableOn (fun y : E ↦ (f₀ (x₀ + y) - γ) * ψ n y)
      (Metric.ball (0 : E) r_star) volume := by
    have h2 : Integrable ((Metric.ball x₀ r_star).indicator (fun x : E ↦ f₀ x - γ)) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_ball_of_memLp_top hmem_diff_star)
    have h3 : Integrable
        (fun y : E ↦ (Metric.ball x₀ r_star).indicator (fun x : E ↦ f₀ x - γ) (y + x₀)) volume :=
      (measurePreserving_add_right volume x₀).integrable_comp_emb
        (Homeomorph.addRight x₀).measurableEmbedding |>.mpr h2
    have h4 : (fun y : E ↦ (Metric.ball x₀ r_star).indicator (fun x : E ↦ f₀ x - γ) (y + x₀)) =
        (Metric.ball (0 : E) r_star).indicator (fun y : E ↦ f₀ (x₀ + y) - γ) := by
      ext y
      by_cases hy : y ∈ Metric.ball (0 : E) r_star
      · have hy' : y + x₀ ∈ Metric.ball x₀ r_star := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        rw [indicator_of_mem hy', indicator_of_mem hy, add_comm y x₀]
      · have hy' : y + x₀ ∉ Metric.ball x₀ r_star := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        rw [indicator_of_notMem hy', indicator_of_notMem hy]
    rw [h4, integrable_indicator_iff Metric.isOpen_ball.measurableSet] at h3
    exact h3.mul_bdd (ψ n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ BoundedContinuousFunction.norm_coe_le_norm (ψ n : E →ᵇ ℝ) y)
  have hsplit : (∫ y in Metric.ball (0 : E) r_star, (f₀ (x₀ + y) - γ) * ψ n y) =
      (∫ y in Metric.ball (0 : E) r₀, (f₀ (x₀ + y) - γ) * ψ n y) +
      (∫ y in Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀,
        (f₀ (x₀ + y) - γ) * ψ n y) := by
    rw [← setIntegral_union (disjoint_sdiff_self_right)
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
      (hint_ball_star.mono_set hV_sub)
      (hint_ball_star.mono_set Set.sdiff_subset),
      union_sdiff_cancel hV_sub]
  have hae_V : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : E) r₀)), |f₀ (x₀ + y) - γ| ≤ η :=
    ae_abs_add_left_le_ball hae_η
  have hae_diff : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀)),
      |f₀ (x₀ + y) - γ| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset (ae_abs_add_left_le_ball hae_M)
  have hψ_int : Integrable (fun y : E ↦ ψ n y) volume :=
    (ψ n).continuous.integrable_of_hasCompactSupport (ψ n).hasCompactSupport
  have hψ_nn : ∀ y : E, 0 ≤ ψ n y := ((isPosNormalizedTest_iff (ψ n)).mp (hψ_pos n)).1
  have hterm1 : ‖∫ y in Metric.ball (0 : E) r₀, (f₀ (x₀ + y) - γ) * ψ n y‖ ≤ η := by
    have hpt : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : E) r₀)),
        ‖(f₀ (x₀ + y) - γ) * ψ n y‖ ≤ η * ψ n y := by
      filter_upwards [hae_V] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn y)]
      exact mul_le_mul_of_nonneg_right hy (hψ_nn y)
    calc ‖∫ y in Metric.ball (0 : E) r₀, (f₀ (x₀ + y) - γ) * ψ n y‖
        ≤ ∫ y in Metric.ball (0 : E) r₀, η * ψ n y :=
          norm_integral_le_of_norm_le (hψ_int.integrableOn.const_mul η) hpt
      _ = η * ∫ y in Metric.ball (0 : E) r₀, ψ n y := integral_const_mul η _
      _ ≤ η * ∫ y : E, ψ n y :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hψ_int (Eventually.of_forall hψ_nn)) hη_pos.le
      _ = η := by rw [((isPosNormalizedTest_iff (ψ n)).mp (hψ_pos n)).2, mul_one]
  have htail_lt : ∫ y in Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀, ψ n y < η := by
    have h1 := hN n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
        fun y _ ↦ hψ_nn y)] at h1
  have hterm2 : ‖∫ y in Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀,
      (f₀ (x₀ + y) - γ) * ψ n y‖ ≤ M * η := by
    have hpt : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀)),
        ‖(f₀ (x₀ + y) - γ) * ψ n y‖ ≤ M * ψ n y := by
      filter_upwards [hae_diff] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn y)]
      exact mul_le_mul_of_nonneg_right hy (hψ_nn y)
    calc ‖∫ y in Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀,
            (f₀ (x₀ + y) - γ) * ψ n y‖
        ≤ ∫ y in Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀, M * ψ n y :=
          norm_integral_le_of_norm_le (hψ_int.integrableOn.const_mul M) hpt
      _ = M * ∫ y in Metric.ball (0 : E) r_star \ Metric.ball (0 : E) r₀, ψ n y :=
          integral_const_mul M _
      _ ≤ M * η := mul_le_mul_of_nonneg_left htail_lt.le hM_pos.le
  have hsum_lt : η + M * η < ε := by
    have hmul : (1 + M) * η = ε / 2 := by
      dsimp only [η]
      field_simp [hM_pos.ne']
    linarith [half_lt_self hε]
  rw [← Real.norm_eq_abs, hsplit]
  exact (norm_add_le _ _).trans_lt ((add_le_add hterm1 hterm2).trans_lt hsum_lt)

end GeneralDimensionAllDelta

end AllDeltaSequences

end Papers.arxiv_2102_13641

end
