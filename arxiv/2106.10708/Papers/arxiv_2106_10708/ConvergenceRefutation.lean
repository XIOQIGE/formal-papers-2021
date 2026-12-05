module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul-Aymeric McRae, Prasanna Parthasarathi,
   Mahmoud Assran, Sarath Chandar, "Memory Augmented Optimizers for Deep Learning",
   arXiv:2106.10708 (v1), https://arxiv.org/abs/2106.10708. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2106_10708.CriticalBuffer
public import Papers.arxiv_2106_10708.SmoothConvexTheory

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Refutation of Theorem 1 and Standing-Hypothesis Non-Vacuity

Refutes `` of `arXiv:2106.10708v1` on multiple independent grounds,
refutes the expectation + subdiagonal-companion + spectral-radius repair for `K = 2`, and proves
joint non-vacuity of all standing assumptions on an anisotropic `Fin 2` strongly convex smooth
objective with non-degenerate i.i.d. stochastic gradient noise under standard Lean axioms.

## Main declarations

* `one_le_spectralNorm_lambdaMatrix_of_two_le`, `one_le_qRate_of_two_le`,
  `not_qRate_lt_one_of_two_le`: `1 ≤ qRate K α μ L` whenever `K ≥ 2` and `μ ≤ L`.
* `one_le_spectralNorm_lambdaCompanion_of_two_le`, `one_le_qCompanionRate_of_two_le`,
  `not_qCompanionRate_lt_one_of_two_le`: `1 ≤ qCompanionRate K α μ L` whenever `K ≥ 2`, `μ ≤ L`.
* `not_sgdc_convergence_literal`, `not_sgdc_convergence_literal_pointwise`,
  `not_sgdc_convergence_literal_finiteSum`: literal refutation (almost-sure, pointwise, and
  uniform-i.i.d. finite-sum empirical risk) at `K = 1` with `qRate 1 (1 / 2) 1 1 = 1 / 2 < 1`.
* `qCompanionSpectralRate_two_half_one_one_le`, `qCompanionSpectralRate_two_half_one_one_lt_one`,
  `not_sgdc_convergence_expectation_spectralRadius`,
  `not_sgdc_convergence_expectation_spectralRadius_rollout`: companion spectral radius
  `≤ √(1 / 2) < 1` at `K = 2, α = 1 / 2, μ = L = 1` and transient-growth refutation at `t = 2`
  (`9 / 64 > 1 / 16`) for all `t ≥ 0` (including the `CriticalBuffer` `aggrSum 1` rollout).
* `nonvacuity_standing_hypotheses_two`, `nonvacuity_standing_hypotheses_one`: joint non-vacuity
  on `(x₀² + 4 x₁²) / 2` (`μ = 1 < L = 4`, `σ = 1` Rademacher noise), realizing `aggrSum 1`
  (`K = 2`) and `aggrMean 0` (`K = 1`) plus `expected_sq_norm_sub_le_of_k_eq_one_of_indep`.

## Source correspondence & formalization notes

* `Sections/Theory.tex:29-42`: block-identity `Λ` forces `1 ≤ qRate K α μ L` for `K ≥ 2`; even
  corrected `lambdaCompanion` satisfies `1 ≤ qCompanionRate K α μ L`.
* `Sections/Theory.tex:25-46`: omitted expectation `𝔼[·]` makes ``
  false even at `K = 1` (`not_sgdc_convergence_literal`, `not_sgdc_convergence_literal_pointwise`,
  `not_sgdc_convergence_literal_finiteSum`).
* `Appendix-Sections/Theory.tex:27-95`: replacing `‖Λ‖₂` by `qCompanionSpectralRate` in
  expectation still fails at `K = 2, σ = 0` (`not_sgdc_convergence_expectation_spectralRadius`).
* `Sections/Theory.tex:4-18`: joint non-vacuity (`nonvacuity_standing_hypotheses_two`,
  `nonvacuity_standing_hypotheses_one`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2106_10708

/-! ### Private Objective, Measure, and Independence Helpers -/

section PrivateHelpers

private def halfNormSq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x‖ ^ 2 / 2

private lemma contDiff_halfNormSq (d : ℕ) : ContDiff ℝ 2 (halfNormSq (d := d)) := by
  have heq : (halfNormSq (d := d)) = fun x ↦ (2 : ℝ)⁻¹ * ⟪x, x⟫_ℝ := by
    ext x; rw [halfNormSq, real_inner_self_eq_norm_sq, div_eq_inv_mul, mul_comm]
  rw [heq]; exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).of_le (by norm_cast)

private lemma strongConvexOn_halfNormSq (d : ℕ) :
    StrongConvexOn Set.univ 1 (halfNormSq (d := d)) := by
  rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin d) ↦
      halfNormSq x - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 from
    funext fun x ↦ by simp [halfNormSq]; ring]
  exact convexOn_const 0 convex_univ

private lemma gradient_halfNormSq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (halfNormSq (d := d)) x = x :=
  (hasGradientAt_iff_hasFDerivAt.2 ((TauCeti.hasLipschitzGrad_half_norm_sq
    (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt x)).gradient

private lemma hasLipschitzGrad_halfNormSq (d : ℕ) :
    TauCeti.HasLipschitzGrad 1 (halfNormSq (d := d)) (gradient (halfNormSq (d := d))) := by
  rw [show gradient (halfNormSq (d := d)) = id from funext (gradient_halfNormSq (d := d))]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

private lemma isMinOn_halfNormSq (d : ℕ) : IsMinOn (halfNormSq (d := d)) Set.univ 0 :=
  fun x _ ↦ by simpa [halfNormSq] using div_nonneg (sq_nonneg ‖x‖) (by norm_num)

private lemma isMinOn_halfNormSq_unique {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : IsMinOn (halfNormSq (d := d)) Set.univ y) : y = 0 := by
  have h0 : halfNormSq y ≤ halfNormSq (0 : EuclideanSpace ℝ (Fin d)) := hy (Set.mem_univ 0)
  rw [halfNormSq, halfNormSq, norm_zero] at h0
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg y, sq_nonneg ‖y‖])

private def anisoObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 ^ 2 + 4 * x 1 ^ 2) / 2

private def anisoGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (x 0) + EuclideanSpace.single (1 : Fin 2) (4 * x 1)

private lemma anisoGrad_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : anisoGrad x 0 = x 0 := by
  simp [anisoGrad]

private lemma anisoGrad_apply_one (x : EuclideanSpace ℝ (Fin 2)) : anisoGrad x 1 = 4 * x 1 := by
  simp [anisoGrad]

private lemma anisoGrad_zero : anisoGrad 0 = 0 := by ext i; fin_cases i <;> simp [anisoGrad]

private lemma hasFDerivAt_anisoObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt anisoObj (innerSL ℝ (anisoGrad x)) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
    simpa [one_mul, pow_one, mul_comm] using hp0.pow 2
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p1) x := by
    simpa [one_mul, pow_one, mul_comm] using hp1.pow 2
  refine (((hd0.add (hd1.const_mul 4)).const_mul (2 : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [anisoObj, div_eq_inv_mul])
  ext v; change (2 : ℝ)⁻¹ * (2 * x 0 * p0 v + 4 * (2 * x 1 * p1 v)) = ⟪anisoGrad x, v⟫_ℝ
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, anisoGrad_apply_zero, anisoGrad_apply_one,
    p0, p1, EuclideanSpace.proj, PiLp.proj_apply]; ring

private lemma gradient_anisoObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient anisoObj x = anisoGrad x :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_anisoObj x)).gradient

private lemma contDiff_anisoObj : ContDiff ℝ 2 anisoObj :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.of_le (by norm_cast)).pow 2 |>.add
    (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.of_le
      (by norm_cast)).pow 2))).div_const 2

private lemma strongConvexOn_anisoObj : StrongConvexOn Set.univ 1 anisoObj := by
  rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 2) ↦
      anisoObj x - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ (3 / 2 : ℝ) * (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2) x) ^ 2 from funext fun x ↦ by
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    simp only [anisoObj, hnorm, EuclideanSpace.projₗ, PiLp.projₗ_apply]; ring]
  have hconv_sq : ConvexOn ℝ Set.univ (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ 2) := by
    simpa [smul_eq_mul] using
      (Even.convexOn_pow (by decide : Even 2)).smul (by norm_num : (0 : ℝ) ≤ 3 / 2)
  simpa [Function.comp_def] using
    hconv_sq.comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))

private lemma hasLipschitzGrad_anisoObj :
    TauCeti.HasLipschitzGrad 4 anisoObj (gradient anisoObj) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_anisoObj]; exact hasFDerivAt_anisoObj x
  · rw [gradient_anisoObj, gradient_anisoObj]
    have hdiff_sq : ‖anisoGrad x - anisoGrad y‖ ^ 2 = (x 0 - y 0) ^ 2 + 16 * (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [anisoGrad_apply_zero, anisoGrad_apply_one, Real.norm_eq_abs, sq_abs]; ring
    have hxy_sq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hsq_le : ‖anisoGrad x - anisoGrad y‖ ^ 2 ≤ (4 * ‖x - y‖) ^ 2 := by
      rw [hdiff_sq, mul_pow, hxy_sq]; nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    nlinarith [norm_nonneg (anisoGrad x - anisoGrad y), norm_nonneg (x - y)]

private lemma isMinOn_anisoObj : IsMinOn anisoObj Set.univ 0 := fun x _ ↦ by
  simpa [anisoObj] using
    div_nonneg (add_nonneg (sq_nonneg (x 0)) (mul_nonneg (by norm_num) (sq_nonneg (x 1))))
      (by norm_num)

private lemma isMinOn_anisoObj_unique {y : EuclideanSpace ℝ (Fin 2)}
    (hy : IsMinOn anisoObj Set.univ y) : y = 0 := by
  have h0 : anisoObj y ≤ anisoObj 0 := hy (Set.mem_univ 0)
  simp only [anisoObj, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_div] at h0
  have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  ext i; fin_cases i <;> simp [hy0, hy1]

private lemma measurable_of_depends_lt {S E : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] [MeasurableSpace E] (s₀ : S) {k : ℕ} {f : (ℕ → S) → E}
    (hdep : ∀ ω₁ ω₂ : ℕ → S, (∀ i < k, ω₁ i = ω₂ i) → f ω₁ = f ω₂) : Measurable f := by
  let extend : (Fin k → S) → (ℕ → S) := fun u i ↦ if hi : i < k then u ⟨i, hi⟩ else s₀
  rw [show f = (f ∘ extend) ∘ (fun ω : ℕ → S ↦ fun i : Fin k ↦ ω i.1) from
    funext fun ω ↦ (hdep (extend fun i ↦ ω i.1) ω fun i hi ↦ by simp [extend, hi]).symm]
  exact (measurable_of_countable (f ∘ extend)).comp
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)

private lemma indepFun_infinitePi_of_depends_lt {S E F : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (s₀ : S) (ν : Measure S) [IsProbabilityMeasure ν]
    [MeasurableSpace E] [MeasurableSpace F] {k : ℕ} {f : (ℕ → S) → E}
    (hdep : ∀ ω₁ ω₂ : ℕ → S, (∀ i < k, ω₁ i = ω₂ i) → f ω₁ = f ω₂) {g : S → F}
    (hg : Measurable g) :
    IndepFun f (fun ω ↦ g (ω k)) (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  have hcoord : iIndepFun (fun i (ω : ℕ → S) ↦ ω i) (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    iIndepFun_infinitePi (X := fun _ (x : S) ↦ x) fun _ ↦ measurable_id
  have hind := hcoord.indepFun_finset (Finset.range k) {k} (by simp) fun i ↦ measurable_pi_apply i
  let extend : (Finset.range k → S) → (ℕ → S) :=
    fun u i ↦ if hi : i < k then u ⟨i, Finset.mem_range.2 hi⟩ else s₀
  have hleft : (fun ω ↦ f (extend (fun i : Finset.range k ↦ ω i.1))) = f :=
    funext fun ω ↦ hdep (extend (fun i : Finset.range k ↦ ω i.1)) ω fun i hi ↦ by simp [extend, hi]
  simpa only [Function.comp_def, hleft] using
    hind.comp (measurable_of_countable (f ∘ extend))
      (hg.comp (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩))

private lemma infinitePi_eval_integral {S E : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : S → E} (hf : AEStronglyMeasurable f ν) (k : ℕ) :
    ∫ ω, f (ω k) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) = ∫ x, f x ∂ν := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
  conv_rhs => rw [← hmap]
  exact (integral_map (measurable_pi_apply k).aemeasurable (by simpa [hmap] using hf)).symm

private lemma integrable_sq_of_depends_lt {S E : Type*} [MeasurableSpace S] [Finite S]
    [MeasurableSingletonClass S] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure (ℕ → S)} [IsProbabilityMeasure P] (s₀ : S) {k : ℕ} {f : (ℕ → S) → E}
    (hdep : ∀ ω₁ ω₂ : ℕ → S, (∀ i < k, ω₁ i = ω₂ i) → f ω₁ = f ω₂) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  let extend : (Fin k → S) → (ℕ → S) := fun u i ↦ if hi : i < k then u ⟨i, hi⟩ else s₀
  obtain ⟨B, hB⟩ := (Set.finite_range fun u : Fin k → S ↦ ‖f (extend u)‖).bddAbove
  refine (integrable_const (B ^ 2)).mono'
    ((measurable_of_depends_lt s₀ hdep).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),
    ← hdep (extend fun i ↦ ω i.1) ω fun i hi ↦ by simp [extend, hi]]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB ⟨fun i ↦ ω i.1, rfl⟩) 2

private lemma infinitePi_noise_props {S E : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : PMF S) (noise : S → E) (B : ℝ) (hB : ∀ x, ‖noise x‖ ≤ B)
    (hmean : ∫ x, noise x ∂ν.toMeasure = 0)
    (hvar : ∫ x, ‖noise x‖ ^ 2 ∂ν.toMeasure = 1) :
    (∀ k, Measurable (fun ω : ℕ → S ↦ noise (ω k))) ∧
    (∀ k, Integrable (fun ω : ℕ → S ↦ noise (ω k)) (Measure.infinitePi (fun _ ↦ ν.toMeasure))) ∧
    (∀ k, Integrable (fun ω : ℕ → S ↦ ‖noise (ω k)‖ ^ 2)
      (Measure.infinitePi (fun _ ↦ ν.toMeasure))) ∧
    (∀ k, ∫ ω : ℕ → S, noise (ω k) ∂(Measure.infinitePi (fun _ ↦ ν.toMeasure)) = 0) ∧
    (∀ k, ∫ ω : ℕ → S, ‖noise (ω k)‖ ^ 2 ∂(Measure.infinitePi (fun _ ↦ ν.toMeasure)) = 1) ∧
    iIndepFun (fun k (ω : ℕ → S) ↦ noise (ω k)) (Measure.infinitePi (fun _ ↦ ν.toMeasure)) := by
  have hm : Measurable noise := measurable_of_countable noise
  refine ⟨fun k ↦ hm.comp (measurable_pi_apply k),
    fun k ↦ (integrable_const B).mono' (hm.comp (measurable_pi_apply k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hB (ω k)),
    fun k ↦ (integrable_const (B ^ 2)).mono'
      ((hm.comp (measurable_pi_apply k)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB (ω k)) 2),
    fun k ↦ (infinitePi_eval_integral ν.toMeasure hm.aestronglyMeasurable k).trans hmean,
    fun k ↦ (infinitePi_eval_integral ν.toMeasure
      (hm.norm.pow_const 2).aestronglyMeasurable k).trans hvar,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν.toMeasure) (X := fun _ ↦ noise) fun _ ↦ hm⟩

private def threePointPMF : PMF (Fin 3) :=
  PMF.ofFintype ![(↑((1 : ℝ≥0) / 8) : ℝ≥0∞), (↑((1 : ℝ≥0) / 8) : ℝ≥0∞),
      (↑((3 : ℝ≥0) / 4) : ℝ≥0∞)] (by
    rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]; norm_cast; norm_num)

private def threePointNoise : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | 0 => EuclideanSpace.single (0 : Fin 1) (2 : ℝ)
  | 1 => EuclideanSpace.single (0 : Fin 1) (-2 : ℝ)
  | 2 => 0

private lemma threePointNoise_mean : ∫ x, threePointNoise x ∂threePointPMF.toMeasure = 0 := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_three]
  simp only [threePointPMF, PMF.ofFintype_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    threePointNoise, smul_zero, add_zero]
  ext i; fin_cases i; norm_num

private lemma threePointNoise_var :
    ∫ x, ‖threePointNoise x‖ ^ 2 ∂threePointPMF.toMeasure = 1 := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_three]
  simp [threePointPMF, threePointNoise, PiLp.norm_single]; norm_num

private lemma norm_threePointNoise_le (x : Fin 3) : ‖threePointNoise x‖ ≤ 2 := by
  fin_cases x <;> simp [threePointNoise, PiLp.norm_single]

private def refNoise (k : ℕ) (ω : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 1) := threePointNoise (ω k)

private def refTheta : ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | k + 1, ω => refTheta k ω - (1 / 2 : ℝ) • (refTheta k ω + refNoise k ω)

private lemma refTheta_depends_lt (k : ℕ) :
    ∀ ω₁ ω₂ : ℕ → Fin 3, (∀ i < k, ω₁ i = ω₂ i) → refTheta k ω₁ = refTheta k ω₂ := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro ω₁ ω₂ h
    simp only [refTheta, refNoise, ih ω₁ ω₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

private def finiteSumComp : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0 => fun x ↦ halfNormSq (x - EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  | 1 => fun x ↦ halfNormSq (x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma contDiff_finiteSumComp (i : Fin 2) : ContDiff ℝ 2 (finiteSumComp i) := by
  fin_cases i
  · exact (contDiff_halfNormSq 1).comp ((contDiff_id.sub contDiff_const).of_le (by norm_cast))
  · exact (contDiff_halfNormSq 1).comp ((contDiff_id.add contDiff_const).of_le (by norm_cast))

private lemma strongConvexOn_finiteSumComp (i : Fin 2) :
    StrongConvexOn Set.univ 1 (finiteSumComp i) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  rcases i with ⟨_ | _ | i, hi⟩
  · change StrongConvexOn Set.univ 1 (finiteSumComp 0)
    rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 1) ↦
        finiteSumComp 0 x - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
        fun x ↦ -(innerSL ℝ e₀ x) + ‖e₀‖ ^ 2 / 2 from funext fun x ↦ by
      simp only [finiteSumComp, halfNormSq, norm_sub_sq_real, innerSL_apply_apply,
        real_inner_comm x e₀, e₀]
      ring]
    exact ((-(innerSL ℝ e₀)).toLinearMap.convexOn convex_univ).add
      (convexOn_const (‖e₀‖ ^ 2 / 2) convex_univ)
  · change StrongConvexOn Set.univ 1 (finiteSumComp 1)
    rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 1) ↦
        finiteSumComp 1 x - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
        fun x ↦ innerSL ℝ e₀ x + ‖e₀‖ ^ 2 / 2 from funext fun x ↦ by
      simp only [finiteSumComp, halfNormSq, norm_add_sq_real, innerSL_apply_apply,
        real_inner_comm x e₀, e₀]
      ring]
    exact ((innerSL ℝ e₀).toLinearMap.convexOn convex_univ).add
      (convexOn_const (‖e₀‖ ^ 2 / 2) convex_univ)
  · omega

private lemma hasFDerivAt_finiteSumComp_zero (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (finiteSumComp 0)
      (innerSL ℝ (x - EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have h1 : HasFDerivAt (halfNormSq (d := 1)) (innerSL ℝ (x - e₀)) (id x - e₀) :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt (x - e₀)
  have hcomp := h1.comp x ((hasFDerivAt_id x).sub_const e₀)
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

private lemma hasFDerivAt_finiteSumComp_one (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (finiteSumComp 1)
      (innerSL ℝ (x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have h1 : HasFDerivAt (halfNormSq (d := 1)) (innerSL ℝ (x + e₀)) (id x + e₀) :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt (x + e₀)
  have hcomp := h1.comp x ((hasFDerivAt_id x).add_const e₀)
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

private lemma gradient_finiteSumComp_zero (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (finiteSumComp 0) x = x - EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_finiteSumComp_zero x)).gradient

private lemma gradient_finiteSumComp_one (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (finiteSumComp 1) x = x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_finiteSumComp_one x)).gradient

private lemma hasLipschitzGrad_finiteSumComp (i : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (finiteSumComp i) (gradient (finiteSumComp i)) := by
  rcases i with ⟨_ | _ | i, hi⟩
  · change TauCeti.HasLipschitzGrad 1 (finiteSumComp 0) (gradient (finiteSumComp 0))
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_finiteSumComp_zero]; exact hasFDerivAt_finiteSumComp_zero x
    · rw [gradient_finiteSumComp_zero, gradient_finiteSumComp_zero, sub_sub_sub_cancel_right,
        one_mul]
  · change TauCeti.HasLipschitzGrad 1 (finiteSumComp 1) (gradient (finiteSumComp 1))
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_finiteSumComp_one]; exact hasFDerivAt_finiteSumComp_one x
    · rw [gradient_finiteSumComp_one, gradient_finiteSumComp_one, add_sub_add_right_eq_sub,
        one_mul]
  · omega

private lemma finiteSumObj_finiteSumComp_eq (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.finiteSumObj finiteSumComp x = halfNormSq x + 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀, PiLp.norm_single]
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, finiteSumComp, halfNormSq, norm_sub_sq_real, norm_add_sq_real,
    e₀, he₀]
  ring

private lemma gradient_finiteSumObj_finiteSumComp (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (TauCeti.finiteSumObj finiteSumComp) x = x := by
  rw [show TauCeti.finiteSumObj finiteSumComp = fun y ↦ halfNormSq y + 1 / 2 from
    funext finiteSumObj_finiteSumComp_eq]
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ halfNormSq y + 1 / 2)
      (innerSL ℝ x) x :=
    ((TauCeti.hasLipschitzGrad_half_norm_sq (E :=
      EuclideanSpace ℝ (Fin 1))).hasFDerivAt x).add_const
      (1 / 2 : ℝ)
  exact (hasGradientAt_iff_hasFDerivAt.2 hd).gradient

private def unifTwoPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (↑((1 : ℝ≥0) / 2) : ℝ≥0∞))
    (by rw [Fin.sum_univ_two, ← ENNReal.coe_add]; norm_cast; norm_num)

private lemma unifTwoPMF_toMeasure_eq :
    unifTwoPMF.toMeasure = Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [PMF.toMeasure_apply_singleton unifTwoPMF a (measurableSet_singleton _),
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a)]
  simp [unifTwoPMF]

private def twoPointNoise : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => -EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  | 1 => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma twoPointNoise_mean : ∫ x, twoPointNoise x ∂unifTwoPMF.toMeasure = 0 := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_two]
  simp only [unifTwoPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, twoPointNoise]
  ext i; fin_cases i; norm_num

private lemma twoPointNoise_var : ∫ x, ‖twoPointNoise x‖ ^ 2 ∂unifTwoPMF.toMeasure = 1 := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_two]
  simp [unifTwoPMF, twoPointNoise, PiLp.norm_single]; norm_num

private lemma norm_twoPointNoise_le (x : Fin 2) : ‖twoPointNoise x‖ ≤ 1 := by
  fin_cases x <;> simp [twoPointNoise, PiLp.norm_single]

private def finiteSumTheta : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | k + 1, ω =>
    finiteSumTheta k ω - (1 / 2 : ℝ) • (finiteSumTheta k ω + twoPointNoise (ω k))

private lemma finiteSumTheta_depends_lt (k : ℕ) :
    ∀ ω₁ ω₂ : ℕ → Fin 2, (∀ i < k, ω₁ i = ω₂ i) →
      finiteSumTheta k ω₁ = finiteSumTheta k ω₂ := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro ω₁ ω₂ h
    simp only [finiteSumTheta, ih ω₁ ω₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

private def specCounterTheta : ℕ → Unit → EuclideanSpace ℝ (Fin 1)
  | 0, _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  | 1, _ => EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
  | t + 2, ω =>
    specCounterTheta (t + 1) ω - (1 / 2 : ℝ) • (specCounterTheta (t + 1) ω + specCounterTheta t ω)

private lemma specCounterTheta_coord_odd :
    ∀ k : ℕ, ∃ a : ℤ, Odd a ∧ specCounterTheta k () 0 = (a : ℝ) / (2 : ℝ) ^ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact ⟨1, ⟨0, by norm_num⟩, by simp [specCounterTheta]⟩
    · exact ⟨1, ⟨0, by norm_num⟩, by simp [specCounterTheta]⟩
    · rcases ih (k + 1) (Nat.lt_succ_self _) with ⟨a1, ⟨r, hr⟩, h1⟩
      rcases ih k (by omega) with ⟨a0, _, h0⟩
      refine ⟨a1 - 2 * a0, ⟨r - a0, by rw [hr]; ring⟩, ?_⟩
      change (specCounterTheta (k + 1) () -
        (1 / 2 : ℝ) • (specCounterTheta (k + 1) () + specCounterTheta k ())) 0 = _
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, h1, h0]
      push_cast; field_simp; ring

private lemma specCounterTheta_pos_norm (k : ℕ) : 0 < ‖specCounterTheta k ()‖ := by
  refine norm_pos_iff.2 fun h0 ↦ ?_
  have hc0 : specCounterTheta k () 0 = 0 := by rw [h0]; simp
  rcases specCounterTheta_coord_odd k with ⟨a, ha, hval⟩
  rw [hval, div_eq_zero_iff] at hc0
  rcases hc0 with ha0 | hpow
  · exact (Int.not_even_iff_odd.2 ha) ⟨0, by exact_mod_cast (by linarith : (a : ℝ) = 0)⟩
  · exact (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)) hpow

private lemma specCounterTheta_rollout_eq (ω : Unit) (m : ℕ) :
    bufferRollout 1 0 (fun k ↦ specCounterTheta k ω) (m + 1) =
      [⟨0, specCounterTheta m ω⟩] := by
  induction m with
  | zero => simp [bufferRollout_succ, bufferRollout_zero, bufferStep_apply]
  | succ m ih =>
    rw [bufferRollout_succ, ih, bufferStep_apply,
      bufferInsert_of_le_of_lt Nat.one_ne_zero (by simp)
        (by simpa [minProxyNorm_singleton] using specCounterTheta_pos_norm (m + 1)),
      minProxyNorm_singleton, replaceFirstMin_cons_of_eq _ rfl]
    simp

private def coinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (↑((1 : ℝ≥0) / 2) : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ← ENNReal.coe_add]; norm_cast; norm_num)

private abbrev coinPi : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ coinPMF.toMeasure)

private def rademacherNoise : Bool → EuclideanSpace ℝ (Fin 2)
  | true => EuclideanSpace.single (0 : Fin 2) 1
  | false => EuclideanSpace.single (0 : Fin 2) (-1)

private lemma rademacherNoise_mean : ∫ b, rademacherNoise b ∂coinPMF.toMeasure = 0 := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [coinPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, rademacherNoise]
  ext i; fin_cases i <;> norm_num

private lemma rademacherNoise_var : ∫ b, ‖rademacherNoise b‖ ^ 2 ∂coinPMF.toMeasure = 1 := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp [coinPMF, rademacherNoise, PiLp.norm_single]; norm_num

private lemma norm_rademacherNoise_le (b : Bool) : ‖rademacherNoise b‖ ≤ 1 := by
  cases b <;> simp [rademacherNoise, PiLp.norm_single]

private def nonvacNoise (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) := rademacherNoise (ω k)

private def nonvacThetaTwo : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | 1, ω => -(1 / 8 : ℝ) • nonvacNoise 0 ω
  | t + 2, ω => nonvacThetaTwo (t + 1) ω - (1 / 8 : ℝ) •
      ((anisoGrad (nonvacThetaTwo (t + 1) ω) + nonvacNoise (t + 1) ω) +
        (anisoGrad (nonvacThetaTwo t ω) + nonvacNoise t ω))

private lemma measurable_anisoGrad : Measurable anisoGrad := by
  rw [show anisoGrad = gradient anisoObj from (funext gradient_anisoObj).symm]
  exact hasLipschitzGrad_anisoObj.continuous_grad.measurable

private lemma nonvacThetaTwo_depends_lt (k : ℕ) :
    ∀ ω₁ ω₂ : ℕ → Bool, (∀ i < k, ω₁ i = ω₂ i) → nonvacThetaTwo k ω₁ = nonvacThetaTwo k ω₂ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ω₁ ω₂ h
    rcases k with _ | _ | k
    · rfl
    · simp [nonvacThetaTwo, nonvacNoise, h 0 Nat.zero_lt_one]
    · simp [nonvacThetaTwo, nonvacNoise, ih (k + 1) (Nat.lt_succ_self _) ω₁ ω₂
        (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), ih k (by omega) ω₁ ω₂ (fun i hi ↦ h i (by omega)),
        h (k + 1) (by omega), h k (by omega)]

private lemma rademacher_coord_zero_int (b : Bool) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ rademacherNoise b 0 = (s : ℝ) := by
  cases b
  · exact ⟨-1, Or.inr rfl, by simp [rademacherNoise]⟩
  · exact ⟨1, Or.inl rfl, by simp [rademacherNoise]⟩

private lemma nonvacThetaTwo_coord_zero_odd (ω : ℕ → Bool) :
    ∀ k : ℕ, 1 ≤ k → ∃ a : ℤ, Odd a ∧ nonvacThetaTwo k ω 0 = (a : ℝ) / (8 : ℝ) ^ k := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · rcases rademacher_coord_zero_int (ω 0) with ⟨s, hs, hval⟩
      refine ⟨-s, ?_, by simp [nonvacThetaTwo, nonvacNoise, hval]; ring⟩
      rcases hs with rfl | rfl <;> [exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩]
    · rcases ih (k + 1) (Nat.lt_succ_self _) (Nat.succ_pos k) with ⟨a1, ⟨r, hr⟩, hth1⟩
      rcases rademacher_coord_zero_int (ω (k + 1)) with ⟨s1, _, hs1⟩
      rcases rademacher_coord_zero_int (ω k) with ⟨s0, _, hs0⟩
      have ⟨a0, hth0⟩ : ∃ a0 : ℤ, nonvacThetaTwo k ω 0 = (a0 : ℝ) / (8 : ℝ) ^ k := by
        cases k with
        | zero => exact ⟨0, by simp [nonvacThetaTwo]⟩
        | succ m => exact ⟨(ih (m + 1) (by omega) (Nat.succ_pos m)).choose,
            (ih (m + 1) (by omega) (Nat.succ_pos m)).choose_spec.2⟩
      obtain ⟨q, hq⟩ : Even ((8 : ℤ) ^ (k + 1)) := by
        rw [pow_succ]; exact even_iff_two_dvd.2 ⟨4 * 8 ^ k, by ring⟩
      refine ⟨7 * a1 - 8 * a0 - 8 ^ (k + 1) * (s1 + s0),
        ⟨7 * r + 3 - 4 * a0 - q * (s1 + s0), by rw [hr, hq]; ring⟩, ?_⟩
      change (nonvacThetaTwo (k + 1) ω - (1 / 8 : ℝ) •
        ((anisoGrad (nonvacThetaTwo (k + 1) ω) + nonvacNoise (k + 1) ω) +
          (anisoGrad (nonvacThetaTwo k ω) + nonvacNoise k ω))) 0 = _
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
        anisoGrad_apply_zero, nonvacNoise, hth1, hth0, hs1, hs0]
      push_cast; field_simp; ring

private lemma nonvacGradTwo_pos_norm (ω : ℕ → Bool) (k : ℕ) :
    0 < ‖anisoGrad (nonvacThetaTwo k ω) + nonvacNoise k ω‖ := by
  refine norm_pos_iff.2 fun h0 ↦ ?_
  have hc0 : (anisoGrad (nonvacThetaTwo k ω) + nonvacNoise k ω) 0 = 0 := by rw [h0]; simp
  simp only [PiLp.add_apply, anisoGrad_apply_zero, nonvacNoise] at hc0
  rcases rademacher_coord_zero_int (ω k) with ⟨s, hs, hsval⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show nonvacThetaTwo 0 ω 0 = 0 from by simp [nonvacThetaTwo], zero_add, hsval] at hc0
    rcases hs with rfl | rfl <;> norm_num at hc0
  · rcases nonvacThetaTwo_coord_zero_odd ω k hk with ⟨a, ha, hth⟩
    rw [hth, hsval] at hc0
    have hint : a = -s * 8 ^ k := by
      have hreal := congrArg (· * (8 : ℝ) ^ k) hc0; field_simp at hreal
      exact_mod_cast (by linarith : (a : ℝ) = -(s : ℝ) * (8 : ℝ) ^ k)
    rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨m, rfl⟩
    exact Int.not_even_iff_odd.2 ha ⟨-s * 8 ^ m * 4, by rw [hint, pow_succ]; ring⟩

private lemma nonvacThetaTwo_rollout_eq (ω : ℕ → Bool) (m : ℕ) :
    bufferRollout 1 0 (fun k ↦ anisoGrad (nonvacThetaTwo k ω) + nonvacNoise k ω) (m + 1) =
      [⟨0, anisoGrad (nonvacThetaTwo m ω) + nonvacNoise m ω⟩] := by
  induction m with
  | zero => simp [bufferRollout_succ, bufferRollout_zero, bufferStep_apply]
  | succ m ih =>
    rw [bufferRollout_succ, ih, bufferStep_apply,
      bufferInsert_of_le_of_lt Nat.one_ne_zero (by simp)
        (by simpa [minProxyNorm_singleton] using nonvacGradTwo_pos_norm ω (m + 1)),
      minProxyNorm_singleton, replaceFirstMin_cons_of_eq _ rfl]
    simp

private lemma qCompanionSpectralRate_two_eighth_one_four_lt_one :
    qCompanionSpectralRate 2 (1 / 8) 1 4 < 1 := by
  have hle : qCompanionSpectralRate 2 (1 / 8) 1 4 ≤ 7 / 8 := by
    rw [qCompanionSpectralRate_def]
    refine csSup_le (qCompanionSpectralRate_nonempty (μ := 1) (L := 4) (by norm_num)) ?_
    rintro _ ⟨w, η, hw, hη, rfl⟩
    let A : Matrix (Fin 2) (Fin 2) ℂ := (lambdaCompanion 2 (1 / 8) w η).map Complex.ofReal
    let r : ℝ≥0 := ⟨7 / 8, by norm_num⟩
    have hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ 7 / 8 := fun z hz ↦ by
      have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - A).det = 0 := by
        by_contra hne
        exact spectrum.mem_iff.1 hz ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
      let b : ℝ := 1 - η 0 / 8
      let c : ℝ := w 1 * η 1 / 8
      have hb_lo : 1 / 2 ≤ b := by dsimp [b]; linarith [(hη 0).2]
      have hb_hi : b ≤ 7 / 8 := by dsimp [b]; linarith [(hη 0).1]
      have hc_lo : 0 ≤ c := by
        have hw0 := (hw 1).1; have hη1 := (hη 1).1
        dsimp [c]; positivity
      have hc_hi : c ≤ 1 / 2 := by
        have hw0 := (hw 1).1; have hw1 := (hw 1).2
        have hη1_lo := (hη 1).1; have hη1_hi := (hη 1).2
        dsimp [c]
        calc
          w 1 * η 1 / 8 ≤ 1 * 4 / 8 := by gcongr
          _ = 1 / 2 := by norm_num
      have hpoly : z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two] at hdet
        have hdet' :
            (z - (1 - 8⁻¹ * (η 0 : ℂ))) * z + 8⁻¹ * (w 1 : ℂ) * (η 1 : ℂ) = 0 := by
          simpa [A, lambdaCompanion_apply] using hdet
        dsimp [b, c]
        push_cast
        linear_combination hdet'
      have hre : z.re ^ 2 - z.im ^ 2 - b * z.re + c = 0 := by
        simpa [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im] using congrArg Complex.re hpoly
      have him : (2 * z.re - b) * z.im = 0 := by
        have hc : z.re * z.im + z.im * z.re - b * z.im = 0 := by
          simpa [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im] using congrArg Complex.im hpoly
        linarith
      have hnsq : ‖z‖ ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        by_cases hzm : z.im = 0
        · have hre0 : z.re ^ 2 - b * z.re + c = 0 := by simpa [hzm] using hre
          have hz_ge : 0 ≤ z.re := by nlinarith [sq_nonneg z.re]
          have hz_le : z.re ≤ b := by nlinarith [sq_nonneg (z.re - b)]
          have h1 : z.re ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          rw [hzm, mul_zero, add_zero, ← sq]
          exact h1
        · have hzre : 2 * z.re = b := sub_eq_zero.1 ((mul_eq_zero.1 him).resolve_right hzm)
          have hnorm_c : z.re * z.re + z.im * z.im = c := by nlinarith
          rw [hnorm_c]
          linarith
      nlinarith [norm_nonneg z]
    have hsr : spectralRadius ℂ A ≤ (r : ℝ≥0∞) := by
      rw [spectralRadius_eq_of_unital]
      exact iSup₂_le fun z hz ↦ by exact_mod_cast (show ‖z‖₊ ≤ r from hspec z hz)
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hsr
  exact hle.trans_lt (by norm_num)

private def nonvacThetaOne : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, ω =>
    nonvacThetaOne k ω - (1 / 4 : ℝ) • (anisoGrad (nonvacThetaOne k ω) + nonvacNoise k ω)

private lemma nonvacThetaOne_depends_lt (k : ℕ) :
    ∀ ω₁ ω₂ : ℕ → Bool, (∀ i < k, ω₁ i = ω₂ i) → nonvacThetaOne k ω₁ = nonvacThetaOne k ω₂ := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro ω₁ ω₂ h
    simp only [nonvacThetaOne, nonvacNoise, ih ω₁ ω₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

private lemma one_le_spectralNorm_of_basis_coord {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin K) (hij : A i j = 1) : 1 ≤ Matrix.spectralNorm A := by
  let e : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j (1 : ℝ)
  have hcoord : (A.toEuclideanLin e) i = 1 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e]
    rw [Finset.sum_eq_single j]
    · simp [hij]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsq : (1 : ℝ) ≤ ‖A.toEuclideanLin e‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [hcoord] using Finset.single_le_sum
      (f := fun r : Fin K ↦ ‖(A.toEuclideanLin e) r‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm A e
  rw [show ‖e‖ = 1 by simp [e, PiLp.norm_single], mul_one] at hle
  nlinarith [norm_nonneg (A.toEuclideanLin e), Matrix.spectralNorm_nonneg A]

end PrivateHelpers

/-! ### 1. Impossibility of `q_{(α, K)} < 1` for `K ≥ 2` -/

section SpectralNormLowerBounds

/-- For `K ≥ 2`, every system matrix `lambdaMatrix K α w η` has spectral norm at least `1`,
witnessed by the second standard basis vector `e₁`. -/
theorem one_le_spectralNorm_lambdaMatrix_of_two_le {K : ℕ} (hK : 2 ≤ K) (α : ℝ)
    (w η : Fin K → ℝ) : 1 ≤ Matrix.spectralNorm (lambdaMatrix K α w η) :=
  one_le_spectralNorm_of_basis_coord _ ⟨1, by omega⟩ ⟨1, by omega⟩
    (by simp [show (1 : ℕ) ≠ 0 by decide])

/-- For `K ≥ 2` and `μ ≤ L`, `1 ≤ qRate K α μ L`. -/
theorem one_le_qRate_of_two_le {K : ℕ} (hK : 2 ≤ K) (α : ℝ) {μ L : ℝ} (hμL : μ ≤ L) :
    1 ≤ qRate K α μ L :=
  (one_le_spectralNorm_lambdaMatrix_of_two_le hK α (fun _ ↦ 0) (fun _ ↦ μ)).trans
    (spectralNorm_lambdaMatrix_le_qRate (fun _ ↦ ⟨le_rfl, zero_le_one⟩) fun _ ↦ ⟨le_rfl, hμL⟩)

/-- For `K ≥ 2` and `μ ≤ L`, the contraction hypothesis `qRate K α μ L < 1` is impossible. -/
theorem not_qRate_lt_one_of_two_le {K : ℕ} (hK : 2 ≤ K) (α : ℝ) {μ L : ℝ} (hμL : μ ≤ L) :
    ¬ (qRate K α μ L < 1) :=
  not_lt.2 (one_le_qRate_of_two_le hK α hμL)

/-- For `K ≥ 2`, even the corrected subdiagonal shift companion matrix `lambdaCompanion` has
spectral norm at least `1`, witnessed by the first standard basis vector `e₀`. -/
theorem one_le_spectralNorm_lambdaCompanion_of_two_le {K : ℕ} (hK : 2 ≤ K) (α : ℝ)
    (w η : Fin K → ℝ) : 1 ≤ Matrix.spectralNorm (lambdaCompanion K α w η) :=
  one_le_spectralNorm_of_basis_coord _ ⟨1, by omega⟩ ⟨0, by omega⟩
    (by simp [show (1 : ℕ) ≠ 0 by decide])

/-- For `K ≥ 2` and `μ ≤ L`, `1 ≤ qCompanionRate K α μ L`. -/
theorem one_le_qCompanionRate_of_two_le {K : ℕ} (hK : 2 ≤ K) (α : ℝ) {μ L : ℝ} (hμL : μ ≤ L) :
    1 ≤ qCompanionRate K α μ L :=
  (one_le_spectralNorm_lambdaCompanion_of_two_le hK α (fun _ ↦ 0) (fun _ ↦ μ)).trans
    (spectralNorm_lambdaCompanion_le_qCompanionRate (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      fun _ ↦ ⟨le_rfl, hμL⟩)

/-- For `K ≥ 2` and `μ ≤ L`, `qCompanionRate K α μ L < 1` is impossible. -/
theorem not_qCompanionRate_lt_one_of_two_le {K : ℕ} (hK : 2 ≤ K) (α : ℝ) {μ L : ℝ}
    (hμL : μ ≤ L) : ¬ (qCompanionRate K α μ L < 1) :=
  not_lt.2 (one_le_qCompanionRate_of_two_le hK α hμL)

end SpectralNormLowerBounds

/-! ### 2. Literal Refutation of Theorem 1 -/

section LiteralRefutation

/-- Exact refutation of the literal almost-sure convergence bound of
`` under all standing hypotheses, witnessed at `d = 1`, `μ = L = 1`,
`K = 1`, `α = 1 / 2`, `σ = 1`, `t = 1` with `qRate 1 (1 / 2) 1 1 = 1 / 2 < 1` and a three-point
i.i.d. noise process having probability `3 / 32` of exceeding `1 / 3` (`1 > 1 / 3`). -/
theorem not_sgdc_convergence_literal :
    ¬ (∀ (d : ℕ) (_ : 0 < d) (μ L : ℝ) (_ : 0 < μ) (_ : μ ≤ L)
      (F : EuclideanSpace ℝ (Fin d) → ℝ) (_ : ContDiff ℝ 2 F)
      (_ : StrongConvexOn Set.univ μ F)
      (_ : TauCeti.HasLipschitzGrad L F (gradient F))
      (θStar : EuclideanSpace ℝ (Fin d)) (_ : IsMinOn F Set.univ θStar)
      (_ : ∀ y : EuclideanSpace ℝ (Fin d), IsMinOn F Set.univ y → y = θStar)
      (K : ℕ) (hK : 0 < K) (α : ℝ) (_ : 0 < α) (σ : ℝ) (_ : 0 ≤ σ)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (w : ℕ → Fin K → ℝ) (_ : ∀ t k, w t k ∈ Set.Icc 0 1) (_ : ∀ t, w t ⟨0, hK⟩ = 1)
      (_ : ∀ t (k : Fin K), t < k.1 → w t k = 0)
      (θ g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ∀ t ω, θ (t + 1) ω = θ t ω - α • ∑ k : Fin K, w t k • g (t - k.1) ω)
      (_ : ∀ k, Measurable (g k)) (_ : ∀ k, Measurable (θ k))
      (_ : ∀ k, Integrable (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖g k ω - gradient F (θ k ω)‖ ^ 2) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P)
      (_ : ∀ k, ∫ ω, (g k ω - gradient F (θ k ω)) ∂P = 0)
      (_ : ∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
      (_ : iIndepFun (fun k ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : qRate K α μ L < 1) (t : ℕ) (_ : 1 ≤ t),
      ∀ᵐ ω ∂P, ‖θ (t + 1) ω - θStar‖ ^ 2 ≤
        qRate K α μ L ^ (2 * t) * ‖θ 1 ω - θStar‖ ^ 2 +
          (α ^ 2 * (K : ℝ) / (1 - qRate K α μ L ^ 2)) * σ ^ 2) := by
  intro hthm
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi (fun _ ↦ threePointPMF.toMeasure)
  let w : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let g : ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ refTheta k ω + refNoise k ω
  have hnoise_pt : ∀ k ω, g k ω - gradient (halfNormSq (d := 1)) (refTheta k ω) =
      threePointNoise (ω k) := fun k ω ↦ by simp [g, gradient_halfNormSq, refNoise]
  obtain ⟨hn_meas, hn_int, hn_sq, hn_mean, hn_var, hn_ind⟩ := infinitePi_noise_props
    threePointPMF threePointNoise 2 norm_threePointNoise_le threePointNoise_mean threePointNoise_var
  have hθ_meas : ∀ k, Measurable (refTheta k) :=
    fun k ↦ measurable_of_depends_lt (0 : Fin 3) (refTheta_depends_lt k)
  have hq : qRate 1 (1 / 2) 1 1 = 1 / 2 := by rw [qRate_one_eq le_rfl]; norm_num
  have hae := hthm 1 Nat.zero_lt_one 1 1 zero_lt_one le_rfl (halfNormSq (d := 1))
    (contDiff_halfNormSq 1) (strongConvexOn_halfNormSq 1) (hasLipschitzGrad_halfNormSq 1)
    0 (isMinOn_halfNormSq 1) (fun _ ↦ isMinOn_halfNormSq_unique) 1 Nat.zero_lt_one
    (1 / 2) (by norm_num) 1 zero_le_one (ℕ → Fin 3) P w
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ rfl) (fun _ k hk ↦ absurd k.2 (by omega))
    refTheta g (fun t ω ↦ by simp [refTheta, g, w])
    (fun k ↦ (hθ_meas k).add (hn_meas k)) hθ_meas
    (fun k ↦ by simp_rw [hnoise_pt k]; exact hn_int k)
    (fun k ↦ by simp_rw [hnoise_pt k]; exact hn_sq k)
    (fun k ↦ by
      simpa using integrable_sq_of_depends_lt (P := P) (0 : Fin 3) (refTheta_depends_lt k))
    (fun k ↦ by simp_rw [hnoise_pt k]; exact hn_mean k)
    (fun k ↦ by
      simp_rw [hnoise_pt k]
      exact indepFun_infinitePi_of_depends_lt (0 : Fin 3) threePointPMF.toMeasure
        (refTheta_depends_lt k) (measurable_of_countable threePointNoise))
    (fun k ↦ by simp_rw [hnoise_pt k]; rw [hn_var k]; norm_num)
    (by
      rw [show (fun k ω ↦ g k ω - gradient (halfNormSq (d := 1)) (refTheta k ω)) =
        fun k ω ↦ threePointNoise (ω k) from funext fun k ↦ funext (hnoise_pt k)]
      exact hn_ind) (by rw [hq]; norm_num) 1 le_rfl
  let E : Set (ℕ → Fin 3) :=
    Set.pi ({0, 1} : Finset ℕ) fun i ↦ if i = 0 then ({2} : Set (Fin 3)) else ({0} : Set (Fin 3))
  have hE_meas : P E = (3 / 32 : ℝ≥0∞) := by
    have hpi := Measure.infinitePi_pi (fun _ : ℕ ↦ threePointPMF.toMeasure)
      (s := ({0, 1} : Finset ℕ))
      (t := fun i ↦ if i = 0 then ({2} : Set (Fin 3)) else ({0} : Set (Fin 3)))
      fun _ _ ↦ by split_ifs <;> exact measurableSet_singleton _
    change P E = 3 / 32; dsimp only [E]
    rw [hpi, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    rw [PMF.toMeasure_apply_singleton threePointPMF 2 (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton threePointPMF 0 (measurableSet_singleton _)]
    simp only [threePointPMF, PMF.ofFintype_apply, Matrix.cons_val_zero, Matrix.cons_val]
    rw [← ENNReal.coe_mul]; norm_cast; norm_num
  have hE_sub : E ⊆ {ω : ℕ → Fin 3 | ¬ (‖refTheta (1 + 1) ω - 0‖ ^ 2 ≤
      qRate 1 (1 / 2) 1 1 ^ (2 * 1) * ‖refTheta 1 ω - 0‖ ^ 2 +
        ((1 / 2 : ℝ) ^ 2 * (1 : ℝ) / (1 - qRate 1 (1 / 2) 1 1 ^ 2)) * (1 : ℝ) ^ 2)} := by
    intro ω hω
    have h0 : ω 0 = 2 := by simpa using hω 0 (by simp)
    have h1 : ω 1 = 0 := by simpa using hω 1 (by simp)
    have ht1 : refTheta 1 ω = 0 := by simp [refTheta, refNoise, h0, threePointNoise]
    have ht2 : refTheta 2 ω = EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) := by
      rw [refTheta, ht1]; ext i; fin_cases i; simp [refNoise, h1, threePointNoise]
    simp only [Set.mem_ofPred_eq, hq, show ‖refTheta 1 ω - 0‖ ^ 2 = 0 by simp [ht1],
      show ‖refTheta (1 + 1) ω - 0‖ ^ 2 = 1 by
        rw [show (1 + 1 : ℕ) = 2 by rfl, ht2, sub_zero, PiLp.norm_single]; norm_num, not_le]
    norm_num
  have hzero : P E = 0 := measure_mono_null hE_sub (by simpa using ae_iff.1 hae)
  rw [hE_meas] at hzero; norm_num at hzero

/-- Pointwise refutation of `` as a direct corollary of
`not_sgdc_convergence_literal`. -/
theorem not_sgdc_convergence_literal_pointwise :
    ¬ (∀ (d : ℕ) (_ : 0 < d) (μ L : ℝ) (_ : 0 < μ) (_ : μ ≤ L)
      (F : EuclideanSpace ℝ (Fin d) → ℝ) (_ : ContDiff ℝ 2 F)
      (_ : StrongConvexOn Set.univ μ F)
      (_ : TauCeti.HasLipschitzGrad L F (gradient F))
      (θStar : EuclideanSpace ℝ (Fin d)) (_ : IsMinOn F Set.univ θStar)
      (_ : ∀ y : EuclideanSpace ℝ (Fin d), IsMinOn F Set.univ y → y = θStar)
      (K : ℕ) (hK : 0 < K) (α : ℝ) (_ : 0 < α) (σ : ℝ) (_ : 0 ≤ σ)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (w : ℕ → Fin K → ℝ) (_ : ∀ t k, w t k ∈ Set.Icc 0 1) (_ : ∀ t, w t ⟨0, hK⟩ = 1)
      (_ : ∀ t (k : Fin K), t < k.1 → w t k = 0)
      (θ g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ∀ t ω, θ (t + 1) ω = θ t ω - α • ∑ k : Fin K, w t k • g (t - k.1) ω)
      (_ : ∀ k, Measurable (g k)) (_ : ∀ k, Measurable (θ k))
      (_ : ∀ k, Integrable (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖g k ω - gradient F (θ k ω)‖ ^ 2) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P)
      (_ : ∀ k, ∫ ω, (g k ω - gradient F (θ k ω)) ∂P = 0)
      (_ : ∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
      (_ : iIndepFun (fun k ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : qRate K α μ L < 1) (t : ℕ) (_ : 1 ≤ t) (ω : Ω),
      ‖θ (t + 1) ω - θStar‖ ^ 2 ≤
        qRate K α μ L ^ (2 * t) * ‖θ 1 ω - θStar‖ ^ 2 +
          (α ^ 2 * (K : ℝ) / (1 - qRate K α μ L ^ 2)) * σ ^ 2) :=
  fun h ↦ not_sgdc_convergence_literal fun d hd μ L hμ hμL F hf hconv hsmooth θStar hmin huniq
      K hK α hα σ hσ Ω _mΩ P _hP w hw_mem hw_zero hw_past θ g hstep hg_meas hθ_meas h1 h2 h3
      hmean hindep_step hvar hindep hq t ht ↦
    Filter.Eventually.of_forall
      (h d hd μ L hμ hμL F hf hconv hsmooth θStar hmin huniq K hK α hα σ hσ Ω P w hw_mem
        hw_zero hw_past θ g hstep hg_meas hθ_meas h1 h2 h3 hmean hindep_step hvar hindep hq t ht)

/-- Exact refutation of the literal almost-sure convergence bound of
`` even when `F = TauCeti.finiteSumObj L_comp` is a concrete
finite-sum objective with uniform i.i.d. component sampling from `Fin n`, witnessed at
`d = 1`, `n = 2`, `μ = L = 1`, `K = 1`, `α = 1 / 2`, `σ = 1`, `t = 1` with
`qRate 1 (1 / 2) 1 1 = 1 / 2 < 1` and cylinder event `{ω | ω 0 = 0 ∧ ω 1 = 0}` of
probability `1 / 4` (`9 / 16 > 19 / 48`). -/
theorem not_sgdc_convergence_literal_finiteSum :
    ¬ (∀ (d n : ℕ) (_ : 0 < d) [NeZero n] (μ L : ℝ) (_ : 0 < μ) (_ : μ ≤ L)
      (L_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : ∀ i, ContDiff ℝ 2 (L_comp i))
      (_ : ∀ i, StrongConvexOn Set.univ μ (L_comp i))
      (_ : ∀ i, TauCeti.HasLipschitzGrad L (L_comp i) (gradient (L_comp i)))
      (F : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : F = TauCeti.finiteSumObj L_comp)
      (θStar : EuclideanSpace ℝ (Fin d)) (_ : IsMinOn F Set.univ θStar)
      (_ : ∀ y : EuclideanSpace ℝ (Fin d), IsMinOn F Set.univ y → y = θStar)
      (K : ℕ) (hK : 0 < K) (α : ℝ) (_ : 0 < α) (σ : ℝ) (_ : 0 ≤ σ)
      (w : ℕ → Fin K → ℝ) (_ : ∀ t k, w t k ∈ Set.Icc 0 1) (_ : ∀ t, w t ⟨0, hK⟩ = 1)
      (_ : ∀ t (k : Fin K), t < k.1 → w t k = 0)
      (θ g : ℕ → (ℕ → Fin n) → EuclideanSpace ℝ (Fin d))
      (_ : ∀ k ω, g k ω = gradient (L_comp (ω k)) (θ k ω))
      (_ : ∀ t ω, θ (t + 1) ω = θ t ω - α • ∑ k : Fin K, w t k • g (t - k.1) ω)
      (_ : ∀ k, Measurable (g k)) (_ : ∀ k, Measurable (θ k))
      (_ : ∀ k, Integrable (fun ω ↦ g k ω - gradient F (θ k ω))
        (Measure.infinitePi
          (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))))
      (_ : ∀ k, Integrable (fun ω ↦ ‖g k ω - gradient F (θ k ω)‖ ^ 2)
        (Measure.infinitePi
          (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))))
      (_ : ∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2)
        (Measure.infinitePi
          (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))))
      (_ : ∀ k, ∫ ω, (g k ω - gradient F (θ k ω))
        ∂(Measure.infinitePi
          (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))) = 0)
      (_ : ∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient F (θ k ω))
        (Measure.infinitePi
          (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))))
      (_ : ∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2
        ∂(Measure.infinitePi
          (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))) ≤ σ ^ 2)
      (_ : iIndepFun (fun k ω ↦ g k ω - gradient F (θ k ω))
        (Measure.infinitePi
          (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))))
      (_ : qRate K α μ L < 1) (t : ℕ) (_ : 1 ≤ t),
      ∀ᵐ ω ∂(Measure.infinitePi
        (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))),
        ‖θ (t + 1) ω - θStar‖ ^ 2 ≤
          qRate K α μ L ^ (2 * t) * ‖θ 1 ω - θStar‖ ^ 2 +
            (α ^ 2 * (K : ℝ) / (1 - qRate K α μ L ^ 2)) * σ ^ 2) := by
  intro hthm
  let P_pmf : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ unifTwoPMF.toMeasure)
  let P : Measure (ℕ → Fin 2) :=
    Measure.infinitePi (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))
  have hP_eq : P = P_pmf := by simp only [P, P_pmf, unifTwoPMF_toMeasure_eq]
  let w : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let g : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ gradient (finiteSumComp (ω k)) (finiteSumTheta k ω)
  have hg_eq : ∀ k ω, g k ω = finiteSumTheta k ω + twoPointNoise (ω k) := by
    intro k ω; dsimp only [g]; rcases ω k with ⟨_ | _ | i, hi⟩
    · simp [gradient_finiteSumComp_zero, twoPointNoise, sub_eq_add_neg]
    · simp [gradient_finiteSumComp_one, twoPointNoise]
    · omega
  have hnoise_pt : ∀ k ω,
      g k ω - gradient (TauCeti.finiteSumObj finiteSumComp) (finiteSumTheta k ω) =
        twoPointNoise (ω k) := fun k ω ↦ by
    rw [hg_eq, gradient_finiteSumObj_finiteSumComp, add_sub_cancel_left]
  obtain ⟨hn_meas, hn_int, hn_sq, hn_mean, hn_var, hn_ind⟩ := infinitePi_noise_props
    unifTwoPMF twoPointNoise 1 norm_twoPointNoise_le twoPointNoise_mean twoPointNoise_var
  have hθ_meas : ∀ k, Measurable (finiteSumTheta k) :=
    fun k ↦ measurable_of_depends_lt (0 : Fin 2) (finiteSumTheta_depends_lt k)
  have hq : qRate 1 (1 / 2) 1 1 = 1 / 2 := by rw [qRate_one_eq le_rfl]; norm_num
  have hmin : IsMinOn (TauCeti.finiteSumObj finiteSumComp) Set.univ 0 := by
    intro x _
    change TauCeti.finiteSumObj finiteSumComp 0 ≤ TauCeti.finiteSumObj finiteSumComp x
    rw [finiteSumObj_finiteSumComp_eq, finiteSumObj_finiteSumComp_eq]
    have h0 : halfNormSq (0 : EuclideanSpace ℝ (Fin 1)) ≤ halfNormSq x :=
      isMinOn_halfNormSq 1 (Set.mem_univ x)
    linarith
  have huniq : ∀ y : EuclideanSpace ℝ (Fin 1),
      IsMinOn (TauCeti.finiteSumObj finiteSumComp) Set.univ y → y = 0 := fun y hy ↦ by
    refine isMinOn_halfNormSq_unique fun x hx ↦ ?_
    change halfNormSq y ≤ halfNormSq x
    have hxy : TauCeti.finiteSumObj finiteSumComp y ≤ TauCeti.finiteSumObj finiteSumComp x :=
      hy hx
    rw [finiteSumObj_finiteSumComp_eq, finiteSumObj_finiteSumComp_eq] at hxy
    linarith
  have hae := hthm 1 2 Nat.zero_lt_one 1 1 zero_lt_one le_rfl
    finiteSumComp contDiff_finiteSumComp strongConvexOn_finiteSumComp
    hasLipschitzGrad_finiteSumComp (TauCeti.finiteSumObj finiteSumComp) rfl
    0 hmin huniq 1 Nat.zero_lt_one (1 / 2) (by norm_num) 1 zero_le_one
    w (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ rfl) (fun _ k hk ↦ absurd k.2 (by omega))
    finiteSumTheta g (fun _ _ ↦ rfl) (fun t ω ↦ by simp [finiteSumTheta, hg_eq, w])
    (fun k ↦ by
      rw [show g k = fun ω ↦ finiteSumTheta k ω + twoPointNoise (ω k) from funext (hg_eq k)]
      exact (hθ_meas k).add (hn_meas k))
    hθ_meas
    (fun k ↦ by simp_rw [← unifTwoPMF_toMeasure_eq, hnoise_pt k]; exact hn_int k)
    (fun k ↦ by simp_rw [← unifTwoPMF_toMeasure_eq, hnoise_pt k]; exact hn_sq k)
    (fun k ↦ by
      simp_rw [← unifTwoPMF_toMeasure_eq]
      simpa using integrable_sq_of_depends_lt (P := P_pmf) (0 : Fin 2)
        (finiteSumTheta_depends_lt k))
    (fun k ↦ by simp_rw [← unifTwoPMF_toMeasure_eq, hnoise_pt k]; exact hn_mean k)
    (fun k ↦ by
      simp_rw [← unifTwoPMF_toMeasure_eq, hnoise_pt k]
      exact indepFun_infinitePi_of_depends_lt (0 : Fin 2) unifTwoPMF.toMeasure
        (finiteSumTheta_depends_lt k) (measurable_of_countable twoPointNoise))
    (fun k ↦ by simp_rw [← unifTwoPMF_toMeasure_eq, hnoise_pt k]; rw [hn_var k]; norm_num)
    (by
      simp_rw [← unifTwoPMF_toMeasure_eq]
      rw [show (fun k ω ↦ g k ω - gradient (TauCeti.finiteSumObj finiteSumComp)
        (finiteSumTheta k ω)) = fun k ω ↦ twoPointNoise (ω k) from
          funext fun k ↦ funext (hnoise_pt k)]
      exact hn_ind)
    (by rw [hq]; norm_num) 1 le_rfl
  let E : Set (ℕ → Fin 2) := Set.pi ({0, 1} : Finset ℕ) fun _ ↦ ({0} : Set (Fin 2))
  have hE_meas : P E = (1 / 4 : ℝ≥0∞) := by
    rw [hP_eq]
    have hpi := Measure.infinitePi_pi (fun _ : ℕ ↦ unifTwoPMF.toMeasure)
      (s := ({0, 1} : Finset ℕ)) (t := fun _ ↦ ({0} : Set (Fin 2)))
      fun _ _ ↦ measurableSet_singleton _
    change P_pmf E = 1 / 4; dsimp only [E]
    rw [hpi, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1),
      PMF.toMeasure_apply_singleton unifTwoPMF 0 (measurableSet_singleton _)]
    simp only [unifTwoPMF, PMF.ofFintype_apply]
    rw [← ENNReal.coe_mul]; norm_cast; norm_num
  have hE_sub : E ⊆ {ω : ℕ → Fin 2 | ¬ (‖finiteSumTheta (1 + 1) ω - 0‖ ^ 2 ≤
      qRate 1 (1 / 2) 1 1 ^ (2 * 1) * ‖finiteSumTheta 1 ω - 0‖ ^ 2 +
        ((1 / 2 : ℝ) ^ 2 * (1 : ℝ) / (1 - qRate 1 (1 / 2) 1 1 ^ 2)) * (1 : ℝ) ^ 2)} := by
    intro ω hω
    have h0 : ω 0 = 0 := by simpa using hω 0 (by simp)
    have h1 : ω 1 = 0 := by simpa using hω 1 (by simp)
    have ht1 : finiteSumTheta 1 ω = EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) := by
      ext i; fin_cases i; simp [finiteSumTheta, h0, twoPointNoise]
    have ht2 : finiteSumTheta 2 ω = EuclideanSpace.single (0 : Fin 1) (3 / 4 : ℝ) := by
      rw [finiteSumTheta, ht1]; ext i; fin_cases i; simp [h1, twoPointNoise]; norm_num
    simp only [Set.mem_ofPred_eq, hq,
      show ‖finiteSumTheta 1 ω - 0‖ ^ 2 = 1 / 4 by
        rw [ht1, sub_zero, PiLp.norm_single]; norm_num,
      show ‖finiteSumTheta (1 + 1) ω - 0‖ ^ 2 = 9 / 16 by
        rw [show (1 + 1 : ℕ) = 2 by rfl, ht2, sub_zero, PiLp.norm_single]; norm_num, not_le]
    norm_num
  have hzero : P E = 0 := measure_mono_null hE_sub (by simpa using ae_iff.1 hae)
  rw [hE_meas] at hzero; norm_num at hzero

end LiteralRefutation

/-! ### 3. Refutation of the Companion Spectral-Radius Repair -/

section SpectralRadiusRefutation

/-- For `K = 2`, `α = 1 / 2`, and `μ = L = 1`, every companion matrix `lambdaCompanion 2 (1/2) w η`
with `w k ∈ [0, 1]` and `η k ∈ [1, 1]` has complexified spectral radius at most `√(1 / 2)`. -/
theorem qCompanionSpectralRate_two_half_one_one_le :
    qCompanionSpectralRate 2 (1 / 2) 1 1 ≤ Real.sqrt (1 / 2) := by
  rw [qCompanionSpectralRate_def]
  refine csSup_le (qCompanionSpectralRate_nonempty (μ := 1) (L := 1) le_rfl) ?_
  rintro _ ⟨w, η, hw, hη, rfl⟩
  have hη0 : η 0 = 1 := le_antisymm (hη 0).2 (hη 0).1
  have hη1 : η 1 = 1 := le_antisymm (hη 1).2 (hη 1).1
  let A : Matrix (Fin 2) (Fin 2) ℂ := (lambdaCompanion 2 (1 / 2) w η).map Complex.ofReal
  let r : ℝ≥0 := ⟨Real.sqrt (1 / 2), Real.sqrt_nonneg _⟩
  have hspec : ∀ z ∈ spectrum ℂ A, ‖z‖ ≤ Real.sqrt (1 / 2) := fun z hz ↦ by
    have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - A).det = 0 := by
      by_contra hne
      exact spectrum.mem_iff.1 hz ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
    have hpoly : z ^ 2 - (1 / 2 : ℂ) * z + ((w 1 : ℂ) / 2) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two] at hdet
      have hdet' : (z - (1 - 2⁻¹)) * z + 2⁻¹ * (w 1 : ℂ) = 0 := by
        simpa [A, lambdaCompanion_apply, hη0, hη1] using hdet
      linear_combination hdet'
    have hre : z.re ^ 2 - z.im ^ 2 - (1 / 2 : ℝ) * z.re + w 1 / 2 = 0 := by
      simpa [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im] using congrArg Complex.re hpoly
    have him : 2 * z.re * z.im - (1 / 2 : ℝ) * z.im = 0 := by
      have hc := congrArg Complex.im hpoly; simp [sq] at hc; linarith
    have hw0 := (hw 1).1; have hw1 := (hw 1).2
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    by_cases hzm : z.im = 0
    · have hre0 : z.re ^ 2 - (1 / 2 : ℝ) * z.re + w 1 / 2 = 0 := by simpa [hzm] using hre
      have hzle : z.re ≤ 1 / 2 := by nlinarith
      nlinarith [hzm]
    · have hzre : z.re = 1 / 4 := mul_right_cancel₀ hzm (by linarith)
      nlinarith
  have hsr : spectralRadius ℂ A ≤ (r : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    exact iSup₂_le fun z hz ↦ by exact_mod_cast (show ‖z‖₊ ≤ r from hspec z hz)
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hsr

/-- At `K = 2, α = 1 / 2, μ = L = 1`, `qCompanionSpectralRate 2 (1 / 2) 1 1 < 1`. -/
theorem qCompanionSpectralRate_two_half_one_one_lt_one :
    qCompanionSpectralRate 2 (1 / 2) 1 1 < 1 :=
  qCompanionSpectralRate_two_half_one_one_le.trans_lt (by rw [Real.sqrt_lt' one_pos]; norm_num)

/-- Even after correcting `Λ` to the shift companion matrix `lambdaCompanion`, replacing the
spectral norm by the spectral radius `qCompanionSpectralRate`, and taking expectations, the
convergence bound still fails due to transient norm growth (`t = 2`, `9 / 64 > 1 / 16`, `σ = 0`,
satisfying the `SGD_C` step for all `t ≥ 0`). -/
theorem not_sgdc_convergence_expectation_spectralRadius :
    ¬ (∀ (d : ℕ) (_ : 0 < d) (μ L : ℝ) (_ : 0 < μ) (_ : μ ≤ L)
      (F : EuclideanSpace ℝ (Fin d) → ℝ) (_ : ContDiff ℝ 2 F)
      (_ : StrongConvexOn Set.univ μ F)
      (_ : TauCeti.HasLipschitzGrad L F (gradient F))
      (θStar : EuclideanSpace ℝ (Fin d)) (_ : IsMinOn F Set.univ θStar)
      (_ : ∀ y : EuclideanSpace ℝ (Fin d), IsMinOn F Set.univ y → y = θStar)
      (K : ℕ) (hK : 0 < K) (α : ℝ) (_ : 0 < α) (σ : ℝ) (_ : 0 ≤ σ)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (w : ℕ → Fin K → ℝ) (_ : ∀ t k, w t k ∈ Set.Icc 0 1) (_ : ∀ t, w t ⟨0, hK⟩ = 1)
      (_ : ∀ t (k : Fin K), t < k.1 → w t k = 0)
      (θ g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ∀ t ω, θ (t + 1) ω = θ t ω - α • ∑ k : Fin K, w t k • g (t - k.1) ω)
      (_ : ∀ k, Measurable (g k)) (_ : ∀ k, Measurable (θ k))
      (_ : ∀ k, Integrable (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖g k ω - gradient F (θ k ω)‖ ^ 2) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P)
      (_ : ∀ k, ∫ ω, (g k ω - gradient F (θ k ω)) ∂P = 0)
      (_ : ∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
      (_ : iIndepFun (fun k ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : qCompanionSpectralRate K α μ L < 1) (t : ℕ) (_ : 1 ≤ t),
      ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        qCompanionSpectralRate K α μ L ^ (2 * t) * ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P +
          (α ^ 2 * (K : ℝ) / (1 - qCompanionSpectralRate K α μ L ^ 2)) * σ ^ 2) := by
  intro hthm
  let P : Measure Unit := Measure.dirac ()
  let w : ℕ → Fin 2 → ℝ := fun t k ↦ if k = 0 then 1 else if t = 0 then 0 else 1
  let g : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ specCounterTheta k ω
  have hnoise_pt : ∀ k ω, g k ω - gradient (halfNormSq (d := 1)) (specCounterTheta k ω) = 0 :=
    fun k ω ↦ by simp [g, gradient_halfNormSq]
  have hstep : ∀ t ω, specCounterTheta (t + 1) ω =
      specCounterTheta t ω - (1 / 2 : ℝ) • ∑ k : Fin 2, w t k • g (t - k.1) ω := by
    intro t ω; cases t with
    | zero =>
      simp only [specCounterTheta, g, w, Fin.sum_univ_two, Fin.isValue, Nat.zero_sub,
        ↓reduceIte, one_ne_zero, one_smul, zero_smul, add_zero]
      ext i; fin_cases i; simp; norm_num
    | succ m => simp [specCounterTheta, g, w, Fin.sum_univ_two]
  have hiindep :
      iIndepFun (fun k ω ↦ g k ω - gradient (halfNormSq (d := 1)) (specCounterTheta k ω)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets; simp_rw [hnoise_pt]
    have hm : MeasurableSet (⋂ i ∈ S, (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1))) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage measurable_const
    by_cases h : ∀ i ∈ S, (0 : EuclideanSpace ℝ (Fin 1)) ∈ sets i
    · rw [Measure.dirac_apply' () hm, Set.indicator_of_mem (by simpa using h)]
      exact (Finset.prod_eq_one fun i hi ↦ by
        rw [Measure.dirac_apply' () ((hsets i hi).preimage measurable_const),
          Set.indicator_of_mem (by simpa using h i hi)]; rfl).symm
    · push Not at h; rcases h with ⟨i₀, hi₀, hnot⟩
      rw [Measure.dirac_apply' () hm, Set.indicator_of_notMem (by simpa using ⟨i₀, hi₀, hnot⟩)]
      exact (Finset.prod_eq_zero hi₀ (by
        rw [Measure.dirac_apply' () ((hsets i₀ hi₀).preimage measurable_const),
          Set.indicator_of_notMem (by simpa using hnot)])).symm
  have hbound := hthm 1 Nat.zero_lt_one 1 1 zero_lt_one le_rfl (halfNormSq (d := 1))
    (contDiff_halfNormSq 1) (strongConvexOn_halfNormSq 1) (hasLipschitzGrad_halfNormSq 1)
    0 (isMinOn_halfNormSq 1) (fun _ ↦ isMinOn_halfNormSq_unique) 2 (by decide)
    (1 / 2) (by norm_num) 0 le_rfl Unit P w
    (fun t k ↦ by fin_cases k <;> simp [w]; split_ifs <;> norm_num)
    (fun t ↦ by simp [w])
    (fun t ⟨k, hk⟩ hlt ↦ by
      rcases k with _ | _ | k
      · exact absurd hlt (Nat.not_lt_zero t)
      · obtain rfl : t = 0 := by omega
        simp [w]
      · omega)
    specCounterTheta g hstep
    (fun _ ↦ measurable_of_countable _) (fun _ ↦ measurable_of_countable _)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun k ↦ by simp_rw [hnoise_pt k]; simp)
    (fun k ↦ by simp_rw [hnoise_pt k]; exact indepFun_const_right (specCounterTheta k) 0)
    (fun k ↦ by simp_rw [hnoise_pt k]; simp)
    hiindep qCompanionSpectralRate_two_half_one_one_lt_one 2 (by decide)
  have he3 : specCounterTheta 3 () = -(3 / 8 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i; fin_cases i; simp [specCounterTheta]; norm_num
  have hlhs : ∫ ω, ‖specCounterTheta (2 + 1) ω - 0‖ ^ 2 ∂P = 9 / 64 := by
    rw [show P = Measure.dirac () from rfl, integral_dirac, sub_zero, he3, norm_smul,
      Real.norm_of_nonpos (by norm_num), PiLp.norm_single]; norm_num
  have hrhs_base : ∫ ω, ‖specCounterTheta 1 ω - 0‖ ^ 2 ∂P = 1 / 4 := by
    rw [show P = Measure.dirac () from rfl, integral_dirac, sub_zero]
    simp [specCounterTheta, PiLp.norm_single]; norm_num
  let q := qCompanionSpectralRate 2 (1 / 2) 1 1
  have hq_sq : q ^ 2 ≤ 1 / 2 := by
    dsimp only [q]
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      pow_le_pow_left₀ (qCompanionSpectralRate_nonneg 2 (1 / 2) 1 1)
        qCompanionSpectralRate_two_half_one_one_le 2
  have hq_pow4 : q ^ (2 * 2) ≤ 1 / 4 := by
    rw [show q ^ (2 * 2) = (q ^ 2) ^ 2 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg q) hq_sq 2).trans (by norm_num)
  rw [hlhs, hrhs_base] at hbound; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hbound; linarith

/-- The same `K = 2` transient-growth counterexample (`t = 2`, `9 / 64 > 1 / 16`, `σ = 0`) is
realized by an exact `CriticalBuffer` `aggrSum 1` rollout with capacity `C = K - 1 = 1` and
decay `d = 0 ∈ [0, 1)`, including the Section 3 bounded-staleness condition `t - k < K`. -/
theorem not_sgdc_convergence_expectation_spectralRadius_rollout :
    ¬ (∀ (d : ℕ) (_ : 0 < d) (μ L : ℝ) (_ : 0 < μ) (_ : μ ≤ L)
      (F : EuclideanSpace ℝ (Fin d) → ℝ) (_ : ContDiff ℝ 2 F)
      (_ : StrongConvexOn Set.univ μ F)
      (_ : TauCeti.HasLipschitzGrad L F (gradient F))
      (θStar : EuclideanSpace ℝ (Fin d)) (_ : IsMinOn F Set.univ θStar)
      (_ : ∀ y : EuclideanSpace ℝ (Fin d), IsMinOn F Set.univ y → y = θStar)
      (K : ℕ) (_ : 0 < K) (α : ℝ) (_ : 0 < α) (d_buf : ℝ) (_ : d_buf ∈ Set.Ico 0 1)
      (σ : ℝ) (_ : 0 ≤ σ)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (θ g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ∀ t ω, θ (t + 1) ω =
        θ t ω - α • aggrSum (K - 1) (g t ω) (bufferGrads (bufferRollout (K - 1) d_buf
          (fun k ↦ g k ω) t)))
      (_ : ∀ t ω, ∀ e ∈ bufferRollout (K - 1) d_buf (fun k ↦ g k ω) t,
        ∃ k < t, t - k < K ∧ e.grad = g k ω)
      (_ : ∀ k, Measurable (g k)) (_ : ∀ k, Measurable (θ k))
      (_ : ∀ k, Integrable (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖g k ω - gradient F (θ k ω)‖ ^ 2) P)
      (_ : ∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P)
      (_ : ∀ k, ∫ ω, (g k ω - gradient F (θ k ω)) ∂P = 0)
      (_ : ∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : ∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
      (_ : iIndepFun (fun k ω ↦ g k ω - gradient F (θ k ω)) P)
      (_ : qCompanionSpectralRate K α μ L < 1) (t : ℕ) (_ : 1 ≤ t),
      ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        qCompanionSpectralRate K α μ L ^ (2 * t) * ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P +
          (α ^ 2 * (K : ℝ) / (1 - qCompanionSpectralRate K α μ L ^ 2)) * σ ^ 2) := by
  intro hthm
  let P : Measure Unit := Measure.dirac ()
  let g : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ specCounterTheta k ω
  have hnoise_pt : ∀ k ω, g k ω - gradient (halfNormSq (d := 1)) (specCounterTheta k ω) = 0 :=
    fun k ω ↦ by simp [g, gradient_halfNormSq]
  have hstep : ∀ t ω, specCounterTheta (t + 1) ω = specCounterTheta t ω - (1 / 2 : ℝ) •
      aggrSum (2 - 1) (g t ω) (bufferGrads (bufferRollout (2 - 1) 0 (fun k ↦ g k ω) t)) := by
    intro t ω; cases t with
    | zero =>
      simp only [Nat.reduceSub, bufferRollout_zero, bufferGrads_apply, List.map_nil, aggrSum_nil,
        specCounterTheta, g]
      ext i; fin_cases i; simp; norm_num
    | succ m =>
      simp only [Nat.reduceSub]; rw [show (fun k ↦ g k ω) = fun k ↦ specCounterTheta k ω from rfl,
        specCounterTheta_rollout_eq ω m]
      simp [specCounterTheta, g, aggrSum_apply]
  have hstale : ∀ t ω, ∀ e ∈ bufferRollout (2 - 1) 0 (fun k ↦ g k ω) t,
      ∃ k < t, t - k < 2 ∧ e.grad = g k ω := by
    intro t ω e he
    cases t with
    | zero => simp [bufferRollout_zero] at he
    | succ m =>
      simp only [Nat.reduceSub] at he
      rw [show (fun k ↦ g k ω) = fun k ↦ specCounterTheta k ω from rfl,
        specCounterTheta_rollout_eq ω m, List.mem_singleton] at he
      exact ⟨m, Nat.lt_succ_self m, by omega, by simp [he, g]⟩
  have hiindep :
      iIndepFun (fun k ω ↦ g k ω - gradient (halfNormSq (d := 1)) (specCounterTheta k ω)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets; simp_rw [hnoise_pt]
    have hm : MeasurableSet (⋂ i ∈ S, (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin 1))) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage measurable_const
    by_cases h : ∀ i ∈ S, (0 : EuclideanSpace ℝ (Fin 1)) ∈ sets i
    · rw [Measure.dirac_apply' () hm, Set.indicator_of_mem (by simpa using h)]
      exact (Finset.prod_eq_one fun i hi ↦ by
        rw [Measure.dirac_apply' () ((hsets i hi).preimage measurable_const),
          Set.indicator_of_mem (by simpa using h i hi)]; rfl).symm
    · push Not at h; rcases h with ⟨i₀, hi₀, hnot⟩
      rw [Measure.dirac_apply' () hm, Set.indicator_of_notMem (by simpa using ⟨i₀, hi₀, hnot⟩)]
      exact (Finset.prod_eq_zero hi₀ (by
        rw [Measure.dirac_apply' () ((hsets i₀ hi₀).preimage measurable_const),
          Set.indicator_of_notMem (by simpa using hnot)])).symm
  have hbound := hthm 1 Nat.zero_lt_one 1 1 zero_lt_one le_rfl (halfNormSq (d := 1))
    (contDiff_halfNormSq 1) (strongConvexOn_halfNormSq 1) (hasLipschitzGrad_halfNormSq 1)
    0 (isMinOn_halfNormSq 1) (fun _ ↦ isMinOn_halfNormSq_unique) 2 (by decide)
    (1 / 2) (by norm_num) 0 ⟨le_rfl, zero_lt_one⟩ 0 le_rfl Unit P specCounterTheta g hstep hstale
    (fun _ ↦ measurable_of_countable _) (fun _ ↦ measurable_of_countable _)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun k ↦ by simp_rw [hnoise_pt k]; simp)
    (fun k ↦ by simp_rw [hnoise_pt k]; exact indepFun_const_right (specCounterTheta k) 0)
    (fun k ↦ by simp_rw [hnoise_pt k]; simp)
    hiindep qCompanionSpectralRate_two_half_one_one_lt_one 2 (by decide)
  have he3 : specCounterTheta 3 () = -(3 / 8 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i; fin_cases i; simp [specCounterTheta]; norm_num
  have hlhs : ∫ ω, ‖specCounterTheta (2 + 1) ω - 0‖ ^ 2 ∂P = 9 / 64 := by
    rw [show P = Measure.dirac () from rfl, integral_dirac, sub_zero, he3, norm_smul,
      Real.norm_of_nonpos (by norm_num), PiLp.norm_single]; norm_num
  have hrhs_base : ∫ ω, ‖specCounterTheta 1 ω - 0‖ ^ 2 ∂P = 1 / 4 := by
    rw [show P = Measure.dirac () from rfl, integral_dirac, sub_zero]
    simp [specCounterTheta, PiLp.norm_single]; norm_num
  let q := qCompanionSpectralRate 2 (1 / 2) 1 1
  have hq_sq : q ^ 2 ≤ 1 / 2 := by
    dsimp only [q]
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      pow_le_pow_left₀ (qCompanionSpectralRate_nonneg 2 (1 / 2) 1 1)
        qCompanionSpectralRate_two_half_one_one_le 2
  have hq_pow4 : q ^ (2 * 2) ≤ 1 / 4 := by
    rw [show q ^ (2 * 2) = (q ^ 2) ^ 2 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg q) hq_sq 2).trans (by norm_num)
  rw [hlhs, hrhs_base] at hbound; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hbound; linarith

end SpectralRadiusRefutation

/-! ### 4. Non-Vacuity of Standing Hypotheses -/

section NonVacuity

private lemma nonvac_aniso_props (θ : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2))
    (hdep : ∀ k, ∀ ω₁ ω₂ : ℕ → Bool, (∀ i < k, ω₁ i = ω₂ i) → θ k ω₁ = θ k ω₂) :
    let g : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ anisoGrad (θ k ω) + nonvacNoise k ω
    (∀ k, Measurable (g k)) ∧ (∀ k, Measurable (θ k)) ∧
    (∀ k, Integrable (fun ω ↦ g k ω - gradient anisoObj (θ k ω)) coinPi) ∧
    (∀ k, Integrable (fun ω ↦ ‖g k ω - gradient anisoObj (θ k ω)‖ ^ 2) coinPi) ∧
    (∀ k, Integrable (fun ω ↦ ‖θ k ω - 0‖ ^ 2) coinPi) ∧
    (∀ k, ∫ ω, (g k ω - gradient anisoObj (θ k ω)) ∂coinPi = 0) ∧
    (∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient anisoObj (θ k ω)) coinPi) ∧
    (∀ k, ∫ ω, ‖g k ω - gradient anisoObj (θ k ω)‖ ^ 2 ∂coinPi ≤ (1 : ℝ) ^ 2) ∧
    (∀ k, ∫ ω, ‖g k ω - gradient anisoObj (θ k ω)‖ ^ 2 ∂coinPi = (1 : ℝ) ^ 2) ∧
    iIndepFun (fun k ω ↦ g k ω - gradient anisoObj (θ k ω)) coinPi := by
  intro g
  have hnoise_pt : ∀ k ω, g k ω - gradient anisoObj (θ k ω) = nonvacNoise k ω :=
    fun k ω ↦ by simp [g, gradient_anisoObj]
  obtain ⟨hn_meas, hn_int, hn_sq, hn_mean, hn_var, hn_ind⟩ := infinitePi_noise_props
    coinPMF rademacherNoise 1 norm_rademacherNoise_le rademacherNoise_mean rademacherNoise_var
  have hθ_meas : ∀ k, Measurable (θ k) := fun k ↦ measurable_of_depends_lt false (hdep k)
  refine ⟨fun k ↦ (measurable_anisoGrad.comp (hθ_meas k)).add (hn_meas k), hθ_meas,
    fun k ↦ by simp_rw [hnoise_pt k]; exact hn_int k,
    fun k ↦ by simp_rw [hnoise_pt k]; exact hn_sq k,
    fun k ↦ by simpa only [sub_zero] using integrable_sq_of_depends_lt (P := coinPi) false (hdep k),
    fun k ↦ by simp_rw [hnoise_pt k]; exact hn_mean k,
    fun k ↦ by
      simp_rw [hnoise_pt k]
      exact indepFun_infinitePi_of_depends_lt false coinPMF.toMeasure (hdep k)
        (measurable_of_countable rademacherNoise),
    fun k ↦ by simp_rw [hnoise_pt k]; exact (hn_var k).le.trans (by norm_num),
    fun k ↦ by simp_rw [hnoise_pt k]; exact (hn_var k).trans (by norm_num), ?_⟩
  rw [show (fun k ω ↦ g k ω - gradient anisoObj (θ k ω)) = nonvacNoise from
    funext fun k ↦ funext (hnoise_pt k)]
  exact hn_ind

/-- Joint non-vacuity of all standing assumptions in Section 3 on the genuine anisotropic `Fin 2`
objective `F(x) = (x₀² + 4 x₁²) / 2` (`μ = 1 < L = 4`), `K = 2`, `α = 1 / 8` (with
`qCompanionSpectralRate 2 (1 / 8) 1 4 < 1`), nontrivial i.i.d. Rademacher noise (`σ = 1`), and exact
`CriticalBuffer` `aggrSum 1` rollout with bounded staleness `t - k < K`. -/
theorem nonvacuity_standing_hypotheses_two :
    ∃ (μ L : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (θStar : EuclideanSpace ℝ (Fin 2))
      (K : ℕ) (hK : 0 < K) (α σ : ℝ) (P : Measure (ℕ → Bool))
      (w : ℕ → Fin K → ℝ) (θ g : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)),
      0 < μ ∧ μ < L ∧ 0 < α ∧ 0 < σ ∧ K = 2 ∧
      IsProbabilityMeasure P ∧
      qCompanionSpectralRate K α μ L < 1 ∧
      ContDiff ℝ 2 F ∧ StrongConvexOn Set.univ μ F ∧
      TauCeti.HasLipschitzGrad L F (gradient F) ∧
      IsMinOn F Set.univ θStar ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), IsMinOn F Set.univ y → y = θStar) ∧
      (∀ t k, w t k ∈ Set.Icc 0 1) ∧ (∀ t, w t ⟨0, hK⟩ = 1) ∧
      (∀ t (k : Fin K), t < k.1 → w t k = 0) ∧
      (∀ t ω, θ (t + 1) ω =
        θ t ω - α • aggrSum 1 (g t ω) (bufferGrads (bufferRollout 1 0 (fun k ↦ g k ω) t))) ∧
      (∀ t ω, ∀ e ∈ bufferRollout (K - 1) 0 (fun k ↦ g k ω) t,
        ∃ k < t, t - k < K ∧ e.grad = g k ω) ∧
      (∀ t ω, θ (t + 1) ω = θ t ω - α • ∑ k : Fin K, w t k • g (t - k.1) ω) ∧
      (∀ k, Measurable (g k)) ∧ (∀ k, Measurable (θ k)) ∧
      (∀ k, Integrable (fun ω ↦ g k ω - gradient F (θ k ω)) P) ∧
      (∀ k, Integrable (fun ω ↦ ‖g k ω - gradient F (θ k ω)‖ ^ 2) P) ∧
      (∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P) ∧
      (∀ k, ∫ ω, (g k ω - gradient F (θ k ω)) ∂P = 0) ∧
      (∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient F (θ k ω)) P) ∧
      (∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2 ∂P = σ ^ 2) ∧
      iIndepFun (fun k ω ↦ g k ω - gradient F (θ k ω)) P := by
  let w : ℕ → Fin 2 → ℝ := fun t k ↦ if k = 0 then 1 else if t = 0 then 0 else 1
  let g : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ anisoGrad (nonvacThetaTwo k ω) + nonvacNoise k ω
  obtain ⟨hgm, htm, hgi, hgs, hts, hm, hind, hvle, hveq, hii⟩ :=
    nonvac_aniso_props nonvacThetaTwo nonvacThetaTwo_depends_lt
  have hstep_buf : ∀ t ω, nonvacThetaTwo (t + 1) ω = nonvacThetaTwo t ω - (1 / 8 : ℝ) •
      aggrSum 1 (g t ω) (bufferGrads (bufferRollout 1 0 (fun k ↦ g k ω) t)) := fun t ω ↦ by
    cases t with
    | zero => simp [nonvacThetaTwo, g, anisoGrad_zero, bufferRollout_zero]
    | succ m => rw [nonvacThetaTwo_rollout_eq ω m]; simp [nonvacThetaTwo, g, aggrSum_apply]
  have hstale : ∀ t ω, ∀ e ∈ bufferRollout (2 - 1) 0 (fun k ↦ g k ω) t,
      ∃ k < t, t - k < 2 ∧ e.grad = g k ω := fun t ω e he ↦ by
    cases t with
    | zero => simp [bufferRollout_zero] at he
    | succ m =>
      simp only [Nat.reduceSub] at he
      rw [show (fun k ↦ g k ω) = fun k ↦ anisoGrad (nonvacThetaTwo k ω) + nonvacNoise k ω
        from rfl, nonvacThetaTwo_rollout_eq ω m, List.mem_singleton] at he
      exact ⟨m, Nat.lt_succ_self m, by omega, by simp [he, g]⟩
  have hstep_lin : ∀ t ω, nonvacThetaTwo (t + 1) ω =
      nonvacThetaTwo t ω - (1 / 8 : ℝ) • ∑ k : Fin 2, w t k • g (t - k.1) ω := fun t ω ↦ by
    cases t with
    | zero => simp [nonvacThetaTwo, g, anisoGrad_zero, w]
    | succ m => simp [nonvacThetaTwo, g, w, Fin.sum_univ_two]
  exact ⟨1, 4, anisoObj, 0, 2, by decide, 1 / 8, 1, coinPi, w, nonvacThetaTwo, g,
    zero_lt_one, by norm_num, by norm_num, zero_lt_one, rfl, inferInstance,
    qCompanionSpectralRate_two_eighth_one_four_lt_one, contDiff_anisoObj,
    strongConvexOn_anisoObj, hasLipschitzGrad_anisoObj, isMinOn_anisoObj,
    (fun _ ↦ isMinOn_anisoObj_unique),
    (fun t k ↦ by fin_cases k <;> simp [w]; split_ifs <;> norm_num),
    (fun t ↦ by simp [w]),
    (fun t ⟨k, hk⟩ hlt ↦ by
      rcases k with _ | _ | k
      · exact absurd hlt (Nat.not_lt_zero t)
      · obtain rfl : t = 0 := by omega
        simp [w]
      · omega),
    hstep_buf, hstale, hstep_lin, hgm, htm, hgi, hgs, hts, hm, hind, hvle, hveq, hii⟩

/-- Joint non-vacuity of all standing assumptions in Section 3 with `K = 1` on the anisotropic
`Fin 2` objective `F(x) = (x₀² + 4 x₁²) / 2` (`μ = 1 < L = 4`), `α = 1 / 4 < 2 / L`, `σ = 1`,
`qRate 1 (1 / 4) 1 4 = 3 / 4 < 1`, instantiating `expected_sq_norm_sub_le_of_k_eq_one_of_indep`. -/
theorem nonvacuity_standing_hypotheses_one :
    ∃ (μ L : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (θStar : EuclideanSpace ℝ (Fin 2))
      (K : ℕ) (hK : 0 < K) (α σ : ℝ) (P : Measure (ℕ → Bool))
      (w : ℕ → Fin K → ℝ) (θ g : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)),
      0 < μ ∧ μ < L ∧ 0 < α ∧ α < 2 / L ∧ 0 < σ ∧ K = 1 ∧
      IsProbabilityMeasure P ∧
      qRate K α μ L = 3 / 4 ∧ qRate K α μ L < 1 ∧
      ContDiff ℝ 2 F ∧ StrongConvexOn Set.univ μ F ∧
      TauCeti.HasLipschitzGrad L F (gradient F) ∧
      IsMinOn F Set.univ θStar ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), IsMinOn F Set.univ y → y = θStar) ∧
      (∀ t k, w t k ∈ Set.Icc 0 1) ∧ (∀ t, w t ⟨0, hK⟩ = 1) ∧
      (∀ t (k : Fin K), t < k.1 → w t k = 0) ∧
      (∀ t ω, θ (t + 1) ω =
        θ t ω - α • aggrMean 0 (g t ω) (bufferGrads (bufferRollout 0 0 (fun k ↦ g k ω) t))) ∧
      (∀ t ω, ∀ e ∈ bufferRollout (K - 1) 0 (fun k ↦ g k ω) t,
        ∃ k < t, t - k < K ∧ e.grad = g k ω) ∧
      (∀ t ω, θ (t + 1) ω = θ t ω - α • ∑ k : Fin K, w t k • g (t - k.1) ω) ∧
      (∀ k, Measurable (g k)) ∧ (∀ k, Measurable (θ k)) ∧
      (∀ k, Integrable (fun ω ↦ g k ω - gradient F (θ k ω)) P) ∧
      (∀ k, Integrable (fun ω ↦ ‖g k ω - gradient F (θ k ω)‖ ^ 2) P) ∧
      (∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P) ∧
      (∀ k, ∫ ω, (g k ω - gradient F (θ k ω)) ∂P = 0) ∧
      (∀ k, IndepFun (θ k) (fun ω ↦ g k ω - gradient F (θ k ω)) P) ∧
      (∀ k, ∫ ω, ‖g k ω - gradient F (θ k ω)‖ ^ 2 ∂P ≤ σ ^ 2) ∧
      iIndepFun (fun k ω ↦ g k ω - gradient F (θ k ω)) P ∧
      (∀ t : ℕ, ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        qRate 1 α μ L ^ (2 * t) * ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P +
          (α ^ 2 / (1 - qRate 1 α μ L ^ 2)) * σ ^ 2) := by
  let w : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let g : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ anisoGrad (nonvacThetaOne k ω) + nonvacNoise k ω
  obtain ⟨hgm, htm, hgi, hgs, hts, hm, hind, hvle, _, hii⟩ :=
    nonvac_aniso_props nonvacThetaOne nonvacThetaOne_depends_lt
  obtain ⟨hn_meas, _, hn_sq, hn_mean, hn_var, _⟩ := infinitePi_noise_props
    coinPMF rademacherNoise 1 norm_rademacherNoise_le rademacherNoise_mean rademacherNoise_var
  have hq : qRate 1 (1 / 4) 1 4 = 3 / 4 := by rw [qRate_one_eq (by norm_num)]; norm_num
  have hconv_bound := expected_sq_norm_sub_le_of_k_eq_one_of_indep
    (P := coinPi) (μ := 1) (L := 4) (α := 1 / 4) zero_lt_one (by norm_num) contDiff_anisoObj
    strongConvexOn_anisoObj hasLipschitzGrad_anisoObj isMinOn_anisoObj
    (by norm_num) (by norm_num) nonvacThetaOne g nonvacNoise
    (fun k ω ↦ by simp [nonvacThetaOne, g]) (fun k ω ↦ by simp [g, gradient_anisoObj]) 1
    (fun k ↦ (htm k).aestronglyMeasurable) (fun k ↦ (hn_meas k).aestronglyMeasurable) hts hn_sq
    (fun k ↦ indepFun_infinitePi_of_depends_lt false coinPMF.toMeasure
      (nonvacThetaOne_depends_lt k) (measurable_of_countable rademacherNoise))
    hn_mean (fun k ↦ (hn_var k).le.trans (by norm_num))
  exact ⟨1, 4, anisoObj, 0, 1, Nat.zero_lt_one, 1 / 4, 1, coinPi, w, nonvacThetaOne, g,
    zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one, rfl, inferInstance, hq,
    (by rw [hq]; norm_num), contDiff_anisoObj, strongConvexOn_anisoObj, hasLipschitzGrad_anisoObj,
    isMinOn_anisoObj, (fun _ ↦ isMinOn_anisoObj_unique),
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩), (fun _ ↦ rfl), (fun _ k hk ↦ absurd k.2 (by omega)),
    (fun t ω ↦ by simp [bufferRollout_zero_eq_nil, nonvacThetaOne, g]),
    (fun t ω e he ↦ by simp [bufferRollout_zero_eq_nil] at he),
    (fun t ω ↦ by simp [nonvacThetaOne, g, w]),
    hgm, htm, hgi, hgs, hts, hm, hind, hvle, hii, hconv_bound⟩

end NonVacuity

end Papers.arxiv_2106_10708

end
