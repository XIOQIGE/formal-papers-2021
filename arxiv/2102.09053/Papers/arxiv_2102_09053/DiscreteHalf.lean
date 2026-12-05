module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.Defs
public import Papers.arxiv_2102_09053.GaussianVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Discretized Estimator Analysis in the Power-Tail Regime `θ ∈ [0, 1 / 2]`

Formalizes `Theorem 2` (`thm:discrete_0.5`) of X. Jessie Jeng, *Estimating The Proportion of
Signal Variables Under Arbitrary Covariance Dependence* (`arXiv:2102.09053v1`), covering
`discreteHalfConst`, `discreteHalfBound`, properties (a)–(b), `discreteHalf_lower_bound`,
`discreteHalf_lower_bound_jointNormal`, `discreteHalf_upper_bound`, and
`discreteHalf_upper_bound_jointNormal` (see `DiscreteHalfCorollaries.lean` for specializations).

## Source correspondence
* `Proportion.tex` (`arXiv:2102.09053v1`, lines 253–276, 701–765).

## Formalization Notes
* `Proportion.tex` lines 253–268: literal `thm:discrete_0.5` omits `0 < θ`, grid-reachability
  (`(Φ̄(⌊√(5 log p)⌋))^θ c* / π → 0` when `θ ≤ 2 / 5`; automatic for `θ > 2 / 5`), and the
  `π < √(ρ̄_S (log p)^{θ + 1/2})` split at line 271. See `README.md#formalization-notes` and
  `DiscreteErrata.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

/-! ### 1. Explicit Bounding Sequence and Big-O Bound -/

/-- Leading constant `√(31 / α)` for `discreteHalfBound`. -/
def discreteHalfConst (α : ℝ) : ℝ := Real.sqrt (31 / α)
/-- Defining formula for `discreteHalfConst`. -/
theorem discreteHalfConst_def (α : ℝ) : discreteHalfConst α = Real.sqrt (31 / α) := by rfl
/-- `discreteHalfConst α` is nonnegative. -/
@[simp] theorem discreteHalfConst_nonneg (α : ℝ) : 0 ≤ discreteHalfConst α := by
  rw [discreteHalfConst_def]; exact Real.sqrt_nonneg _
/-- `discreteHalfConst α` is strictly positive whenever `0 < α`. -/
theorem discreteHalfConst_pos {α : ℝ} (hα : 0 < α) : 0 < discreteHalfConst α := by
  rw [discreteHalfConst_def]; exact Real.sqrt_pos.mpr (div_pos (by norm_num) hα)
/-- Explicit bounding sequence `c*_{p, δ} = √(31 / α) * √(ρ̄_S * (log p)^{θ + 1/2})`. -/
def discreteHalfBound {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (θ α : ℝ) : ℝ :=
  discreteHalfConst α * Real.sqrt (meanAbsCorr S * (Real.log p) ^ (θ + 1 / 2))
/-- Defining formula for `discreteHalfBound`. -/
theorem discreteHalfBound_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (θ α : ℝ) :
    discreteHalfBound S θ α = discreteHalfConst α *
      Real.sqrt (meanAbsCorr S * (Real.log p) ^ (θ + 1 / 2)) := by rfl
/-- `discreteHalfBound S θ α` is nonnegative. -/
@[simp] theorem discreteHalfBound_nonneg {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (θ α : ℝ) :
    0 ≤ discreteHalfBound S θ α := by
  rw [discreteHalfBound_def]; exact mul_nonneg (discreteHalfConst_nonneg α) (Real.sqrt_nonneg _)
/-- Exact squared formula for `discreteHalfBound` when `2 ≤ p` and `0 < α`. -/
theorem discreteHalfBound_sq {p : ℕ} (hp : 2 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) : (discreteHalfBound S θ α) ^ 2 =
      (31 / α) * (meanAbsCorr S * (Real.log p) ^ (θ + 1 / 2)) := by
  have hlog := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p)
  rw [discreteHalfBound_def, discreteHalfConst_def, mul_pow, Real.sq_sqrt (div_nonneg
    (by norm_num) hα.le), Real.sq_sqrt (mul_nonneg (meanAbsCorr_nonneg S) (rpow_nonneg hlog _))]
/-- Uniform `O(√(ρ̄_S * (log p)^{θ + 1/2}))` bound with constant independent of `p, S, θ`. -/
theorem discreteHalfBound_eq_O {α : ℝ} (hα : 0 < α) : ∃ C > 0, ∀ (p : ℕ)
    (S : Matrix (Fin p) (Fin p) ℝ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) (1 / 2) →
      discreteHalfBound S θ α ≤ C * Real.sqrt (meanAbsCorr S * (Real.log p) ^ (θ + 1 / 2)) :=
  ⟨discreteHalfConst α, discreteHalfConst_pos hα, fun _ _ _ _ ↦ by rw [discreteHalfBound_def]⟩

/-! ### 2. Property (a): Submatrix Monotonicity -/

private lemma card_compl_mul_discreteHalfBound_lt {p : ℕ} (hp : 0 < p) {I₁ : Finset (Fin p)}
    (hI1 : I₁.Nonempty) (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {S : Matrix (Fin p) (Fin p) ℝ}
    (hdiag : ∀ i, S i i = 1) {θ α : ℝ} (hα : 0 < α) : (I₁ᶜ.card : ℝ) * (discreteHalfConst α *
      √(meanAbsCorr (S.submatrix (subsetEnum I₁ᶜ) (subsetEnum I₁ᶜ)) * log p ^ (θ + 1 / 2))) <
      (p : ℝ) * discreteHalfBound S θ α := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have := (Finset.card_compl_add_card I₁).trans (Fintype.card_fin p); have := hI1.card_pos
  have := hI0.card_pos; let S₀ := S.submatrix (subsetEnum I₁ᶜ) (subsetEnum I₁ᶜ)
  have hrpow := rpow_pos_of_pos (log_pos (by exact_mod_cast (by omega : 1 < p) : (1 : ℝ) < p))
    (θ + 1 / 2)
  have hmul : (I₁ᶜ.card : ℝ) ^ 2 * meanAbsCorr S₀ < (p : ℝ) ^ 2 * meanAbsCorr S := by
    have h := meanAbsCorr_submatrix_lt hp hI1 hI0 hdiag; rw [one_sub_signalProp hp I₁] at h
    simpa [div_pow, ← mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos hpR).ne'] using
      mul_lt_mul_of_pos_left h (sq_pos_of_pos hpR)
  have hsqrt := sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (mul_nonneg (meanAbsCorr_nonneg S₀)
    hrpow.le)) <| by simpa [mul_assoc] using mul_lt_mul_of_pos_right hmul hrpow
  rw [sqrt_mul (sq_nonneg _), sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _),
    sqrt_sq hpR.le] at hsqrt
  rw [discreteHalfBound_def]; linarith [mul_lt_mul_of_pos_left hsqrt (discreteHalfConst_pos hα)]

/-- Property (a): `p₀ * c*_{p₀, δ} < p * c*_{p, δ}` when `I₁, I₁ᶜ` are nonempty and `S` has unit
diagonal. -/
theorem discreteHalf_property_a {p : ℕ} (hp : 0 < p) {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {S : Matrix (Fin p) (Fin p) ℝ}
    (hdiag : ∀ i, S i i = 1) (_hS : S.PosSemidef) {θ α : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hα : 0 < α) : ((I₁ᶜ : Finset (Fin p)).card : ℝ) * discreteHalfBound (S.submatrix
      (subsetEnum (I₁ᶜ)) (subsetEnum (I₁ᶜ))) θ α < (p : ℝ) * discreteHalfBound S θ α := by
  have hlog_le : log (I₁ᶜ.card : ℝ) ^ (θ + 1 / 2) ≤ log p ^ (θ + 1 / 2) := by
    rcases Nat.lt_or_ge I₁ᶜ.card 2 with hp0 | hp0
    · rw [show I₁ᶜ.card = 1 from by have := hI0.card_pos; omega, Nat.cast_one, log_one,
        zero_rpow (by linarith [hθ.1])]; exact rpow_nonneg (log_nonneg (by exact_mod_cast hp)) _
    · exact rpow_le_rpow (log_nonneg (by exact_mod_cast (by omega : 1 ≤ _))) (log_le_log
        (Nat.cast_pos.mpr hI0.card_pos) (by exact_mod_cast ((Finset.card_le_univ _).trans_eq
          (Fintype.card_fin p)))) (by linarith [hθ.1])
  rw [discreteHalfBound_def]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (meanAbsCorr_nonneg _)))
    (discreteHalfConst_nonneg α)) (Nat.cast_nonneg _)).trans_lt
    (card_compl_mul_discreteHalfBound_lt hp hI1 hI0 hdiag hα)

/-! ### 3. Gaussian Marginals, Grid Bounds, and Property (b) -/

private lemma one_le_measReal_add_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : 1 ≤ P.real s + P.real sᶜ :=
  (by simp : (1 : ℝ) = P.real (s ∪ sᶜ)).trans_le (measureReal_union_le s sᶜ)

private lemma hasLaw_coord_gaussian {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    (i : Fin p) : HasLaw (fun ω ↦ W ω i) (gaussianReal 0 1) P := by
  simpa [hdiag i] using
    (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).fun_comp_hasLaw hW

private lemma aemeasurable_empTailProp {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin m → ℝ} (hX : ∀ i, AEMeasurable (fun ω ↦ X ω i) P) (t : ℝ) :
    AEMeasurable (fun ω ↦ empTailProp (X ω) t) P := by
  simp_rw [empTailProp_def]; exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ (Measurable.ite
    (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
    measurable_const).comp_aemeasurable (hX i)).const_mul _

private lemma integrable_empTailProp {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → Fin m → ℝ} (hX : ∀ i, AEMeasurable (fun ω ↦ X ω i) P)
    (t : ℝ) : Integrable (fun ω ↦ empTailProp (X ω) t) P := .of_bound
  (aemeasurable_empTailProp hX t).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
    rw [Real.norm_of_nonneg (empTailProp_nonneg _ _)]; exact empTailProp_le_one _ _)

private lemma integrable_empTail_sub_sq {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → Fin m → ℝ} (hX : ∀ i, AEMeasurable (fun ω ↦ X ω i) P)
    (t : ℝ) : Integrable (fun ω ↦ (empTailProp (X ω) t - 2 * stdGaussianSurv t) ^ 2) P :=
  .of_bound (((aemeasurable_empTailProp hX t).sub aemeasurable_const).pow_const
    2).aestronglyMeasurable 4 (ae_of_all P fun ω ↦ by
    rw [norm_of_nonneg (sq_nonneg _)]; nlinarith [empTailProp_nonneg (X ω) t,
      empTailProp_le_one (X ω) t, stdGaussianSurv_pos t, stdGaussianSurv_lt_one t])

private lemma integral_empTailProp_eq {m : ℕ} (hm : 0 < m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin m → ℝ} {μ : ℝ}
    (hX : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal μ 1) P) (t : ℝ) :
    ∫ ω, empTailProp (X ω) t ∂P = (gaussianReal μ 1).real {y : ℝ | t < |y|} := by
  let s : Set ℝ := {y : ℝ | t < |y|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hint (i : Fin m) : Integrable (fun ω ↦ s.indicator (1 : ℝ → ℝ) (X ω i)) P := .of_bound
    ((measurable_one.indicator hs).comp_aemeasurable (hX i).aemeasurable).aestronglyMeasurable 1
    (ae_of_all P fun ω ↦ by by_cases h : t < |X ω i| <;> simp [s, h])
  have hterm (i : Fin m) : ∫ ω, s.indicator (1 : ℝ → ℝ) (X ω i) ∂P = (gaussianReal μ 1).real s :=
    ((hX i).integral_comp (measurable_one.indicator hs).aestronglyMeasurable).trans
      (integral_indicator_one hs)
  rw [show (fun ω ↦ empTailProp (X ω) t) = fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      s.indicator (1 : ℝ → ℝ) (X ω i) from by ext ω; simp [empTailProp_def, s, Set.indicator],
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']

private lemma integral_empTailProp_gaussian {m : ℕ} (hm : 0 < m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin m → ℝ}
    (hX : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, empTailProp (X ω) t ∂P = 2 * stdGaussianSurv t := by
  rw [integral_empTailProp_eq hm hX t]; let s : Set ℝ := {y : ℝ | t < |y|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hcc : (gaussianReal 0 1).real (Icc (-t) t) =
      cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) (-t) := by
    simpa using measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (l := -t) (r := t)
      (by linarith) Ioo_subset_Icc_self Subset.rfl
  rw [show (gaussianReal 0 1).real s = 1 - (gaussianReal 0 1).real sᶜ by
      rw [measureReal_compl hs]; simp [measureReal_def],
    show sᶜ = Icc (-t) t from by ext x; simp [s, not_lt, abs_le], hcc,
    ← stdGaussianSurv_eq_cdf_neg, stdGaussianSurv_def]; ring

private lemma two_sqrt_two_pi_five_le : √5 * (2 * √(2 * π) * √5) ≤ 30 := by
  have h10 : 10 * √(2 * π) ≤ 30 := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2 * π), pi_lt_four, sqrt_nonneg (2 * π)]
  nlinarith [h10, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma exp_neg_half_sq_le_mul_surv_rpow {p k : ℕ} (hp : 2 ≤ p) (hk : k ∈ discreteGrid p)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    exp (-(k : ℝ) ^ 2 / 2) ≤ 2 * √(2 * π) * √5 * log p ^ θ * (stdGaussianSurv k) ^ (2 * θ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_discreteGrid_iff.mp hk).1
  have hlog : 0 < log p := log_pos (by exact_mod_cast (by omega : 1 < p))
  have hrpow := rpow_le_rpow (by positivity) (stdGaussianSurv_ge_exp_div hk1)
    (by linarith [hθ.1] : 0 ≤ 2 * θ)
  rw [div_rpow (exp_pos _).le (by positivity), ← exp_mul,
    show -(k : ℝ) ^ 2 / 2 * (2 * θ) = -θ * (k : ℝ) ^ 2 by ring] at hrpow
  have hge1 : 1 ≤ 2 * √(2 * π) * √5 := one_le_mul_of_one_le_of_one_le
    (by linarith [one_le_sqrt.mpr (by linarith [two_le_pi] : 1 ≤ 2 * π)])
    (one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 5))
  have hden : (2 * √(2 * π) * (k : ℝ)) ^ (2 * θ) ≤ 2 * √(2 * π) * √5 * log p ^ θ := by
    refine (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
      (le_sqrt_five_log_of_mem_discreteGrid hk) (by positivity)) (by linarith [hθ.1])).trans ?_
    rw [sqrt_mul (by norm_num) (log p), ← mul_assoc, mul_rpow (by positivity) (sqrt_nonneg _),
      sqrt_eq_rpow (log p), ← rpow_mul hlog.le, show (1 / 2 : ℝ) * (2 * θ) = θ by ring]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hge1
      (by linarith [hθ.2] : 2 * θ ≤ 1)).trans_eq (rpow_one _)) (rpow_nonneg hlog.le _)
  have hnum := exp_le_exp.mpr (by nlinarith [sq_nonneg (k : ℝ), hθ.2] :
    -(k : ℝ) ^ 2 / 2 ≤ -θ * (k : ℝ) ^ 2)
  linarith [(div_le_iff₀ (mul_pos (by positivity) (rpow_pos_of_pos hlog θ))).mp
    ((div_le_div₀ (exp_pos _).le hnum (by positivity) hden).trans hrpow)]

private lemma integral_empTail_sub_sq_le_surv {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    {S₀ : Matrix (Fin m) (Fin m) ℝ} (hS₀ : S₀.PosSemidef) (hdiag₀ : ∀ i, S₀ i i = 1) {k : ℕ}
    (hk : k ∈ discreteGrid p) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W₀ : Ω → EuclideanSpace ℝ (Fin m)} (hW₀ : HasLaw W₀ (multivariateGaussian 0 S₀) P) :
    ∫ ω, (empTailProp (fun i ↦ W₀ ω i) k - 2 * stdGaussianSurv k) ^ 2 ∂P ≤
      2 * √(2 * π) * √5 * (meanAbsCorr S₀ * log p ^ θ) * (stdGaussianSurv k) ^ (2 * θ) := by
  have hcoord := hasLaw_coord_gaussian hW₀ hS₀ hdiag₀
  rw [← integral_empTailProp_gaussian hm hcoord (Nat.cast_nonneg _), ← variance_eq_integral
    (aemeasurable_empTailProp (fun i ↦ (hcoord i).aemeasurable) _)]
  exact (variance_empTailProp_le hW₀ hS₀ hdiag₀ (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (exp_neg_half_sq_le_mul_surv_rpow hp hk hθ)
      (meanAbsCorr_nonneg S₀)).trans_eq (by ring))

private lemma discreteHalf_grid_tail_prob_lt {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    {S₀ : Matrix (Fin m) (Fin m) ℝ} (hS₀ : S₀.PosSemidef) (hdiag₀ : ∀ i, S₀ i i = 1) {θ α : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hα0 : 0 < α) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hW₀ : HasLaw W₀ (multivariateGaussian 0 S₀) P) : P.real {ω | discreteHalfConst α *
      √(meanAbsCorr S₀ * log p ^ (θ + 1 / 2)) < (discreteGrid p).sup' (discreteGrid_nonempty hp)
      (fun k ↦ |empTailProp (fun i ↦ W₀ ω i) k - 2 * stdGaussianSurv k| /
        thetaBoundingFun θ k)} < α := by
  have := hW₀.isProbabilityMeasure; have hne := discreteGrid_nonempty hp
  have hcoord := fun i ↦ hasLaw_coord_gaussian hW₀ hS₀ hdiag₀ i
  let Y (k : ℕ) (ω : Ω) :=
    |empTailProp (fun i ↦ W₀ ω i) k - 2 * stdGaussianSurv k| / thetaBoundingFun θ k
  let V (ω : Ω) := (discreteGrid p).sup' hne (fun k ↦ Y k ω)
  have hY_ae (k) : AEMeasurable (Y k) P := (continuous_abs.measurable.comp_aemeasurable
    ((aemeasurable_empTailProp (fun i ↦ (hcoord i).aemeasurable) k).sub aemeasurable_const)
    ).div_const _
  have hYsq (k) : (fun ω ↦ (Y k ω) ^ 2) = fun ω ↦ ((thetaBoundingFun θ k) ^ 2)⁻¹ *
      (empTailProp (fun i ↦ W₀ ω i) k - 2 * stdGaussianSurv k) ^ 2 :=
    funext fun ω ↦ by simp [Y, div_pow, sq_abs, inv_mul_eq_div]
  have hY_int (k) : Integrable (fun ω ↦ (Y k ω) ^ 2) P :=
    hYsq k ▸ (integrable_empTail_sub_sq (fun i ↦ (hcoord i).aemeasurable) k).const_mul _
  have hV_ae : AEMeasurable V P := by
    convert (Finset.measurable_sup' hne fun k _ ↦ measurable_pi_apply k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr hY_ae) using 1; ext ω; simp [V, Y]
  have hV_le (ω) : (V ω) ^ 2 ≤ ∑ k ∈ discreteGrid p, (Y k ω) ^ 2 := by
    obtain ⟨k₀, hk₀, heq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ Y k ω)
    rw [show V ω = Y k₀ ω from heq]
    exact Finset.single_le_sum (f := fun k ↦ (Y k ω) ^ 2) (fun _ _ ↦ sq_nonneg _) hk₀
  have hV2_int : Integrable (fun ω ↦ (V ω) ^ 2) P := (integrable_finsetSum _ fun k _ ↦
    hY_int k).mono' (hV_ae.pow_const 2).aestronglyMeasurable (ae_of_all P fun ω ↦ by
      simpa only [norm_of_nonneg (sq_nonneg _), Finset.sum_apply] using hV_le ω)
  have hterm : ∀ k ∈ discreteGrid p, ∫ ω, (Y k ω) ^ 2 ∂P ≤
      2 * √(2 * π) * √5 * (meanAbsCorr S₀ * log p ^ θ) := fun k hk ↦ by
    rw [hYsq k, integral_const_mul, show (thetaBoundingFun θ k) ^ 2 = (stdGaussianSurv k) ^
      (2 * θ) from by rw [thetaBoundingFun_def, ← rpow_two, ← rpow_mul
        (stdGaussianSurv_nonneg _), mul_comm], inv_mul_le_iff₀ (rpow_pos_of_pos
          (stdGaussianSurv_pos _) _)]
    exact (integral_empTail_sub_sq_le_surv hp hm hS₀ hdiag₀ hk hθ hW₀).trans_eq (mul_comm _ _)
  have hlog : 0 < log p := log_pos (by exact_mod_cast (by omega : 1 < p))
  have hsum : ∫ ω, (V ω) ^ 2 ∂P ≤ 30 * (meanAbsCorr S₀ * log p ^ (θ + 1 / 2)) := by
    have hm0 := mul_nonneg (meanAbsCorr_nonneg S₀) (rpow_nonneg hlog.le θ)
    refine ((((integral_mono hV2_int (integrable_finsetSum _ fun k _ ↦ hY_int k) hV_le).trans_eq
      (integral_finsetSum _ fun k _ ↦ hY_int k)).trans (((Finset.sum_le_card_nsmul _ _ _ hterm
      ).trans_eq (nsmul_eq_mul _ _)).trans (mul_le_mul_of_nonneg_right ((card_discreteGrid_le p
      ).trans_eq (by rw [sqrt_mul (by norm_num), sqrt_eq_rpow (log p)]))
        (mul_nonneg (by positivity) hm0)))).trans_eq (by rw [rpow_add hlog]; ring)).trans
      (mul_le_mul_of_nonneg_right two_sqrt_two_pi_five_le
        (mul_nonneg (meanAbsCorr_nonneg S₀) (rpow_nonneg hlog.le _)))
  let B := discreteHalfConst α * √(meanAbsCorr S₀ * log p ^ (θ + 1 / 2))
  have hρ := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hm)) (inv_le_meanAbsCorr hm hdiag₀)
  have hB : 0 < B :=
    mul_pos (discreteHalfConst_pos hα0) (sqrt_pos.mpr (mul_pos hρ (rpow_pos_of_pos hlog _)))
  have hle : B ^ 2 * P.real {ω | B < V ω} ≤ B ^ 2 * (30 / 31 * α) := by
    refine ((mul_le_mul_of_nonneg_left (measureReal_mono (show {ω | B < V ω} ⊆
      {ω | B ^ 2 ≤ (V ω) ^ 2} from fun ω hω ↦ pow_le_pow_left₀ hB.le (le_of_lt hω) 2))
      (sq_nonneg B)).trans ((mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦
      sq_nonneg (V ω)) hV2_int (B ^ 2)).trans hsum)).trans_eq ?_
    dsimp [B]; rw [discreteHalfConst_def, mul_pow, sq_sqrt (div_nonneg (by norm_num) hα0.le),
      sq_sqrt (mul_nonneg hρ.le (rpow_nonneg hlog.le _))]; field_simp [hα0.ne']
  linarith [le_of_mul_le_mul_left hle (sq_pos_of_pos hB)]

/-- Property (b) for `p ≥ 1` and `θ ∈ [0, 1 / 2]`: `P(V*_{p, δ} > c*_{p, δ}) < α`. -/
theorem discreteHalf_property_b {p : ℕ} (hp : 1 ≤ p) {θ α : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hα0 : 0 < α) (_hα1 : α ≤ 1) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) P) :
    P.real {ω | discreteHalfBound S θ α <
      discreteNullStat (fun i ↦ W ω i) (thetaBoundingFun θ)} < α := by
  rcases Nat.lt_or_ge p 2 with hp1 | hp2
  · have hp_eq : p = 1 := by omega
    subst hp_eq; simpa [discreteNullStat_def, discreteGrid_one, not_lt.mpr
      (discreteHalfBound_nonneg _ _ _)] using hα0
  · rw [show {ω | discreteHalfBound S θ α < discreteNullStat (fun i ↦ W ω i) (thetaBoundingFun θ)}
        = {ω | discreteHalfConst α * √(meanAbsCorr S * log p ^ (θ + 1 / 2)) <
        (discreteGrid p).sup' (discreteGrid_nonempty hp2) fun k ↦
          |empTailProp (fun i ↦ W ω i) k - 2 * stdGaussianSurv k| / thetaBoundingFun θ k} from by
      ext ω; simp [discreteHalfBound_def, discreteNullStat_def, discreteGrid_nonempty hp2]]
    exact discreteHalf_grid_tail_prob_lt hp2 hp hS hdiag hθ hα0 hW

/-! ### 4. Lower-Bound Property of `discretePiHat` -/

private lemma null_submatrix_measureReal_eq {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : Ω → EuclideanSpace ℝ (Fin p)}
    {I₁ : Finset (Fin p)} (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) (hW : HasLaw W (multivariateGaussian 0 S) P)
    (hmatch : P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ Z ω j.1) =
      P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ W ω j.1))
    (E : Set (Fin I₁ᶜ.card → ℝ)) (hE : MeasurableSet E) : P.real ((fun ω i ↦
      Z ω (subsetEnum I₁ᶜ i)) ⁻¹' E) = P.real ((fun ω i ↦ W ω (subsetEnum I₁ᶜ i)) ⁻¹' E) := by
  let Zsub : Ω → ↥(I₁ᶜ) → ℝ := fun ω j ↦ Z ω j.1; let Wsub : Ω → ↥(I₁ᶜ) → ℝ := fun ω j ↦ W ω j.1
  let φ : (↥(I₁ᶜ) → ℝ) → (Fin I₁ᶜ.card → ℝ) :=
    fun v i ↦ v ⟨subsetEnum I₁ᶜ i, subsetEnum_mem I₁ᶜ i⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hWsub : AEMeasurable Wsub P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hasLaw_coord_gaussian hW hS hdiag j.1).aemeasurable
  have hZsub : AEMeasurable Zsub P := by
    by_contra hnot; rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot
      (IsProbabilityMeasure.ne_zero P)] at hmatch
    let x₀ : ↥(I₁ᶜ) → ℝ := Classical.ofNonempty; rcases hI0 with ⟨j₀, hj₀⟩
    let j₀' : ↥(I₁ᶜ) := ⟨j₀, hj₀⟩
    have hgauss : (P.map Wsub).map (fun v ↦ v j₀') = gaussianReal 0 1 :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j₀').aemeasurable
        hWsub).trans (hasLaw_coord_gaussian hW hS hdiag j₀).map_eq
    have hdirac : (gaussianReal 0 1) {x₀ j₀'} = 1 := by
      rw [← hgauss, ← hmatch, Measure.map_dirac' (measurable_pi_apply j₀'),
        Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [x₀, j₀']
    simpa [measureReal_def, hdirac] using measureReal_gaussianReal_eq_cdf_zero_one (m := 0)
      one_ne_zero (l := x₀ j₀') (r := x₀ j₀') le_rfl (by simp) Subset.rfl
  have hmap : P.map (φ ∘ Zsub) = P.map (φ ∘ Wsub) :=
    (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hZsub).symm.trans
      (hmatch ▸ AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hWsub)
  change P.real ((φ ∘ Zsub) ⁻¹' E) = P.real ((φ ∘ Wsub) ⁻¹' E)
  rw [← map_measureReal_apply_of_aemeasurable (hφ.comp_aemeasurable hZsub) hE, hmap,
    map_measureReal_apply_of_aemeasurable (hφ.comp_aemeasurable hWsub) hE]

private lemma hasLaw_nullSubmatrix {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (I₁ : Finset (Fin p))
    (hW : HasLaw W (multivariateGaussian 0 S) P) (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ W ω (subsetEnum I₁ᶜ i))
      (multivariateGaussian 0 (S.submatrix (subsetEnum I₁ᶜ) (subsetEnum I₁ᶜ))) P := by
  have h := hasLaw_submatrix_of_hasLaw_multivariateGaussian hW hS (subsetEnum I₁ᶜ)
  rwa [show (WithLp.toLp 2 fun k : Fin I₁ᶜ.card ↦ (0 : EuclideanSpace ℝ (Fin p))
      (subsetEnum I₁ᶜ k)) = 0 from by ext k; rfl] at h

/-- Lower-bound coverage `1 - α ≤ P(π̂*_δ < π)` for `δ(t) = [Φ̄(t)]^θ`, `θ ∈ [0, 1 / 2]`. -/
theorem discreteHalf_lower_bound {p : ℕ} {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {θ α : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hα0 : 0 < α) (_hα1 : α ≤ 1) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : Ω → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) P)
    (hmatch : P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ Z ω j.1) = P.map (fun ω
      (j : (I₁ᶜ : Finset (Fin p))) ↦ W ω j.1)) : 1 - α ≤ P.real {ω |
      discretePiHat (fun i ↦ Z ω i) (thetaBoundingFun θ) (discreteHalfBound S θ α) <
        signalProp p I₁} := by
  have := hW.isProbabilityMeasure; have hp2 : 2 ≤ p := by
    have := (Finset.card_compl_add_card I₁).trans (Fintype.card_fin p)
    have := hI1.card_pos; have := hI0.card_pos; omega
  have hp := Nat.zero_lt_two.trans_le hp2; have hne := discreteGrid_nonempty hp2
  let S₀ := S.submatrix (subsetEnum I₁ᶜ) (subsetEnum I₁ᶜ)
  have hW₀ := hasLaw_nullSubmatrix I₁ hW hS
  let c₀ := discreteHalfConst α * √(meanAbsCorr S₀ * log p ^ (θ + 1 / 2))
  let Z₀ : Ω → Fin I₁ᶜ.card → ℝ := fun ω i ↦ Z ω (subsetEnum I₁ᶜ i)
  let f (k : ℕ) (v : Fin I₁ᶜ.card → ℝ) :=
    |empTailProp v k - 2 * stdGaussianSurv k| / thetaBoundingFun θ k
  let E := {v : Fin I₁ᶜ.card → ℝ | c₀ < (discreteGrid p).sup' hne (f · v)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const <| by
    convert Finset.measurable_sup' hne (f := f) fun k _ ↦ (continuous_abs.measurable.comp
      ((measurable_empTailProp measurable_pi_apply k).sub measurable_const)).div_const _ using 1
    ext v; simp [f]
  have hpi_lt : (1 - signalProp p I₁) * c₀ < discreteHalfBound S θ α := by
    have ha := card_compl_mul_discreteHalfBound_lt hp hI1 hI0 hdiag (θ := θ) hα0
    rw [one_sub_signalProp hp I₁, div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hp)]; linarith
  have hsub : (Z₀ ⁻¹' E)ᶜ ⊆ {ω | discretePiHat (fun i ↦ Z ω i) (thetaBoundingFun θ)
      (discreteHalfBound S θ α) < signalProp p I₁} := fun ω hω ↦ by
    change discretePiHat (fun i ↦ Z ω i) (thetaBoundingFun θ) (discreteHalfBound S θ α) < _
    rw [discretePiHat_lt_iff hp2]; intro k hk; rw [div_lt_iff₀
      (one_sub_two_mul_stdGaussianSurv_pos (Nat.cast_pos.mpr (mem_discreteGrid_iff.mp hk).1))]
    simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, E, not_lt] at hω
    have := (le_abs_self _).trans ((div_le_iff₀ (thetaBoundingFun_pos θ k)).mp
      ((Finset.le_sup' (f · (Z₀ ω)) hk).trans hω))
    have := empTailProp_le_null_add_signalProp hp (fun i ↦ Z ω i) I₁ k
    have := mul_le_mul_of_nonneg_left (by linarith : empTailProp (Z₀ ω) k ≤ 2 *
      stdGaussianSurv k + c₀ * thetaBoundingFun θ k) (sub_nonneg.mpr (signalProp_le_one p I₁))
    linarith [mul_lt_mul_of_pos_right hpi_lt (thetaBoundingFun_pos θ k)]
  have hE_lt : P.real ((fun ω i ↦ W ω (subsetEnum I₁ᶜ i)) ⁻¹' E) < α := by
    dsimp [E, f]; convert discreteHalf_grid_tail_prob_lt hp2 hI0.card_pos
      (hS.submatrix (subsetEnum I₁ᶜ)) (fun i ↦ hdiag (subsetEnum I₁ᶜ i)) hθ hα0 hW₀ using 2
  linarith [hE_lt, null_submatrix_measureReal_eq hI0 hS hdiag hW hmatch E hE,
    one_le_measReal_add_compl P (Z₀ ⁻¹' E), measureReal_mono (μ := P) hsub]

/-- Lower-bound coverage `1 - α ≤ P(π̂*_δ < π)` directly under `model:joint_normal`
`Z ~ N_p(signalMean I₁ A, S)` for `δ(t) = [Φ̄(t)]^θ`, `θ ∈ [0, 1 / 2]`. -/
theorem discreteHalf_lower_bound_jointNormal {p : ℕ} {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {θ α A : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian (signalMean I₁ A) S) P) : 1 - α ≤ P.real {ω |
      discretePiHat (fun i ↦ Z ω i) (thetaBoundingFun θ) (discreteHalfBound S θ α) <
        signalProp p I₁} :=
  discreteHalf_lower_bound hI1 hI0 hθ hα0 hα1 hS hdiag (hasLaw_sub_signalMean hS hZ)
    (congrArg P.map (funext fun ω ↦ funext fun ⟨j, hj⟩ ↦ by
      simp [signalMean_apply, Finset.mem_compl.mp hj]))

/-! ### 5. Sharp Upper-Bound Consistency for `θ ∈ (0, 1 / 2]` -/

private lemma signalProp_pos_parts {p : ℕ} {I₁ : Finset (Fin p)} (h0 : 0 < signalProp p I₁)
    (h1 : signalProp p I₁ < 1) : 2 ≤ p ∧ 0 < p ∧ 0 < I₁.card ∧ 0 < I₁ᶜ.card := by
  rw [signalProp_def] at h0 h1
  have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by simp [hp0] at h0
  have hI1 : 0 < I₁.card := Nat.pos_of_ne_zero fun hc0 ↦ by simp [hc0] at h0
  have : I₁.card < p := by exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hp)).mp h1
  have := (Finset.card_compl_add_card I₁).trans (Fintype.card_fin p)
  exact ⟨by omega, hp, hI1, by omega⟩

private lemma grid_min_props {p : ℕ → ℕ} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hN : Tendsto (fun n ↦ (Nat.floor √(5 * log (p n)) : ℝ)) atTop atTop) :
    let k : ℕ → ℕ := fun n ↦ min (Nat.floor (t n)) (Nat.floor √(5 * log (p n)))
    Tendsto (fun n ↦ (k n : ℝ)) atTop atTop ∧ ∀ᶠ n in atTop, k n ∈ discreteGrid (p n) := by
  intro k; have hk : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop := by
    simp_rw [show ∀ n, (k n : ℝ) = min (Nat.floor (t n) : ℝ) (Nat.floor √(5 * log (p n)) : ℝ)
      from fun n ↦ by simp [k, Nat.cast_min]]
    exact tendsto_atTop.mpr fun M ↦ (((tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp ht)).eventually (eventually_ge_atTop M)).and
      (hN.eventually (eventually_ge_atTop M))).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2
  exact ⟨hk, (hk.eventually (eventually_ge_atTop (1 : ℝ))).mono fun n hn1 ↦
    mem_discreteGrid_iff.mpr ⟨by exact_mod_cast hn1, min_le_right _ _⟩⟩

private lemma tendsto_min_seq_zero {f : ℕ → ℕ → ℝ} {a b : ℕ → ℕ} {g : ℕ → ℝ}
    (hf0 : ∀ n m, 0 ≤ f n m) (hfa : ∀ᶠ n in atTop, f n (a n) ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) (hfb : Tendsto (fun n ↦ f n (b n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ f n (min (a n) (b n))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ hf0 n _) ?_ (by simpa using hg.add hfb)
  filter_upwards [hfa] with n hn; rcases le_total (a n) (b n) with h | h
  · rw [min_eq_left h]; exact hn.trans (le_add_of_nonneg_right (hf0 n (b n)))
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (hn.trans' (hf0 n (a n)))

private lemma discreteHalf_upper_bound_of_gridSeq {θ α : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2))
    (hα0 : 0 < α) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {p : ℕ → ℕ} {I₁ : ∀ n, Finset (Fin (p n))} {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ℕ → ℝ} {Z W : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))} (hS : ∀ n, (S n).PosSemidef)
    (hdiag : ∀ n i, S n i i = 1) (hW : ∀ n, HasLaw (W n) (multivariateGaussian 0 (S n)) (P n))
    (hmatch : ∀ n, (P n).map (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ Z n ω j.1) =
      (P n).map (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ W n ω j.1))
    (hsig : ∀ n, ∀ j ∈ I₁ n, HasLaw (fun ω ↦ Z n ω j) (gaussianReal (A n) 1) (P n))
    (hπ_pos : ∀ n, 0 < signalProp (p n) (I₁ n)) (hπ_lt : ∀ n, signalProp (p n) (I₁ n) < 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0)) {k : ℕ → ℕ}
    (hk_mem : ∀ᶠ n in atTop, k n ∈ discreteGrid (p n)) (hk_tend : Tendsto (fun n ↦ (k n : ℝ))
    atTop atTop) (hA_diff : Tendsto (fun n ↦ A n - (k n : ℝ)) atTop atTop) (hgrid_k : Tendsto
    (fun n ↦ discreteHalfBound (S n) θ α * (stdGaussianSurv (k n)) ^ θ / signalProp (p n) (I₁ n))
    atTop (𝓝 0)) : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) <
      discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun θ) (discreteHalfBound (S n) θ α)})
      atTop (𝓝 1) := by
  intro ε hε; have : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ (hW n).isProbabilityMeasure
  have hp_tend := tendsto_p_atTop_of_signalProp_tendsto
    (Eventually.of_forall fun n ↦ ⟨hπ_pos n, hπ_lt n⟩) hπ_tend
  have hparts := fun n ↦ signalProp_pos_parts (hπ_pos n) (hπ_lt n)
  let E₁ (n) : Set (Ω n) := {ω | ε / 8 < |empTailProp (fun i ↦
    Z n ω (subsetEnum (I₁ n)ᶜ i)) (k n) - 2 * stdGaussianSurv (k n)| / signalProp (p n) (I₁ n)}
  let E₂ (n) : Set (Ω n) :=
    {ω | ε / 8 < 1 - empTailProp (fun i ↦ Z n ω (subsetEnum (I₁ n) i)) (k n)}
  have hnull : Tendsto (fun n ↦ (P n).real (E₁ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using Tendsto.const_mul (120 * (α / 31) / (ε / 8) ^ 2) (hgrid_k.pow 2))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hk_mem, hp_tend.eventually (eventually_ge_atTop 3), hπ_tend.eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hnk hn3 hnpi
    have hn2 := (hparts n).1; have hW₀ := hasLaw_nullSubmatrix (I₁ n) (hW n) (hS n)
    let pi₀ := signalProp (p n) (I₁ n)
    let S₀ := (S n).submatrix (subsetEnum (I₁ n)ᶜ) (subsetEnum (I₁ n)ᶜ)
    let W₀ := fun ω ↦ WithLp.toLp 2 fun i ↦ W n ω (subsetEnum (I₁ n)ᶜ i)
    let E : Set (Fin (I₁ n)ᶜ.card → ℝ) :=
      {w | ε / 8 < |empTailProp w (k n) - 2 * stdGaussianSurv (k n)| / pi₀}
    change (P n).real ((fun ω i ↦ Z n ω (subsetEnum (I₁ n)ᶜ i)) ⁻¹' E) ≤ _
    rw [null_submatrix_measureReal_eq (Finset.card_pos.mp (hparts n).2.2.2) (hS n) (hdiag n)
      (hW n) (hmatch n) E (measurableSet_lt measurable_const ((continuous_abs.measurable.comp
        ((measurable_empTailProp measurable_pi_apply _).sub measurable_const)).div_const _))]
    have hlog1 : 1 ≤ log (p n) := (le_log_iff_exp_le (by positivity)).mpr
      ((exp_one_lt_d9.trans (by norm_num : _ < (3 : ℝ))).le.trans (by exact_mod_cast hn3))
    have hρ_sub : meanAbsCorr S₀ ≤ 4 * meanAbsCorr (S n) := by
      have : (1 / 4 : ℝ) ≤ (1 - pi₀) ^ 2 := by nlinarith
      have := meanAbsCorr_submatrix_le (I₁ n) (S n); nlinarith [meanAbsCorr_nonneg S₀]
    have h5 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.mpr (by norm_num)
    have h2π5 : 2 * √(2 * π) * √5 ≤ 30 := by
      nlinarith [two_sqrt_two_pi_five_le, h5, sqrt_nonneg (2 * π)]
    have hvar_final : ∫ ω, (empTailProp (fun i ↦ W₀ ω i) (k n) - 2 * stdGaussianSurv (k n)) ^ 2
        ∂(P n) ≤ 120 * (α / 31) *
        (discreteHalfBound (S n) θ α * (stdGaussianSurv (k n)) ^ θ) ^ 2 := by
      refine (integral_empTail_sub_sq_le_surv hn2 (hparts n).2.2.2 ((hS n).submatrix _)
        (fun i ↦ hdiag n _) hnk ⟨hθ.1.le, hθ.2⟩ hW₀).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul h2π5 (mul_le_mul hρ_sub (rpow_le_rpow_of_exponent_le hlog1 (by linarith :
          θ ≤ θ + 1 / 2)) (rpow_nonneg (by linarith) _) (mul_nonneg (by norm_num)
          (meanAbsCorr_nonneg (S n)))) (mul_nonneg (meanAbsCorr_nonneg S₀)
          (rpow_nonneg (by linarith) _)) (by norm_num))
        (rpow_nonneg (stdGaussianSurv_nonneg _) _)).trans_eq (by
          rw [mul_pow, discreteHalfBound_sq hn2 (S n) θ hα0, ← rpow_two,
            ← rpow_mul (stdGaussianSurv_nonneg _), mul_comm θ 2]; field_simp [hα0.ne']; ring))
    have hε8 : 0 < ε / 8 := by linarith
    let thresh := (ε / 8 * pi₀) ^ 2
    have htp : 0 < thresh := sq_pos_of_pos (mul_pos hε8 (hπ_pos n))
    have hE_sub : (fun ω i ↦ W n ω (subsetEnum (I₁ n)ᶜ i)) ⁻¹' E ⊆ {ω | thresh ≤
        (empTailProp (fun i ↦ W₀ ω i) (k n) - 2 * stdGaussianSurv (k n)) ^ 2} := fun ω hω ↦ by
      have hlt : ε / 8 * pi₀ <
          |empTailProp (fun i ↦ W₀ ω i) (k n) - 2 * stdGaussianSurv (k n)| :=
        (lt_div_iff₀ (hπ_pos n)).mp hω
      simpa [thresh, sq_abs] using pow_le_pow_left₀ (mul_pos hε8 (hπ_pos n)).le hlt.le 2
    refine ((le_div_iff₀' htp).mpr (((mul_le_mul_of_nonneg_left (measureReal_mono hE_sub)
      htp.le).trans (mul_meas_ge_le_integral_of_nonneg (ae_of_all (P n) fun _ ↦ sq_nonneg _)
        (integrable_empTail_sub_sq (fun i ↦ (hasLaw_coord_gaussian hW₀ ((hS n).submatrix _)
          (fun i ↦ hdiag n _) i).aemeasurable) (k n)) thresh)).trans hvar_final)).trans_eq ?_
    dsimp [thresh, pi₀]; field_simp [(hπ_pos n).ne', hε.ne']
  have hsig_t : Tendsto (fun n ↦ (P n).real (E₂ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_stdGaussianSurv_atTop.comp hA_diff).div_const (ε / 8))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    let Z₁ : Ω n → Fin (I₁ n).card → ℝ := fun ω i ↦ Z n ω (subsetEnum (I₁ n) i)
    have hZ1 (i) : HasLaw (fun ω ↦ Z₁ ω i) (gaussianReal (A n) 1) (P n) :=
      hsig n _ (subsetEnum_mem (I₁ n) i)
    have hf_ae (i) : AEMeasurable (fun ω ↦ Z₁ ω i) (P n) := (hZ1 i).aemeasurable
    have hint_le : ∫ ω, (1 - empTailProp (Z₁ ω) (k n)) ∂(P n) ≤ stdGaussianSurv (A n - k n) := by
      rw [integral_sub (integrable_const _) (integrable_empTailProp hf_ae _), integral_const,
        smul_eq_mul, probReal_univ, one_mul, integral_empTailProp_eq (hparts n).2.2.1 hZ1]
      have hIoi : 1 - stdGaussianSurv (A n - k n) =
          (gaussianReal (A n) 1).real (Set.Ioi (k n : ℝ)) := by
        rw [measureReal_Ioi_gaussianReal_eq_cdf (A n) one_ne_zero (k n), stdGaussianSurv_def]
        simp
      linarith [measureReal_mono (μ := gaussianReal (A n) 1) (s₁ := Set.Ioi (k n : ℝ))
        (s₂ := {y : ℝ | (k n : ℝ) < |y|}) fun y hy ↦ (mem_Ioi.mp hy).trans_le (le_abs_self y)]
    exact (measureReal_mono (μ := P n) (show E₂ n ⊆ {ω | ε / 8 ≤ 1 - empTailProp (Z₁ ω) (k n)}
      from fun ω (h : ε / 8 < _) ↦ h.le)).trans ((le_div_iff₀' (by linarith : 0 < ε / 8)).mpr
        ((mul_meas_ge_le_integral_of_nonneg (ae_of_all (P n) fun ω ↦ sub_nonneg.mpr
          (empTailProp_le_one (Z₁ ω) (k n))) ((integrable_const _).sub
            (integrable_empTailProp hf_ae _)) (ε / 8)).trans hint_le))
  have hd_tend : Tendsto (fun n ↦ 1 - 2 * stdGaussianSurv (k n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_stdGaussianSurv_atTop.comp hk_tend).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hnull.add hsig_t)) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hk_mem, hk_tend.eventually (eventually_gt_atTop 0), hd_tend.eventually
    (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hgrid_k.eventually (eventually_le_nhds
      (by linarith : (0 : ℝ) < ε / 8))] with n hnk hnk_pos hnhalf hncδ
  let pi₀ := signalProp (p n) (I₁ n); let c := discreteHalfBound (S n) θ α
  let d := stdGaussianSurv (k n)
  let Aset : Set (Ω n) :=
    {ω | (1 - ε) * pi₀ < discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun θ) c}
  have hsub : Asetᶜ ⊆ E₁ n ∪ E₂ n := fun ω hω ↦ by
    by_contra hnot; simp only [mem_union, not_or, mem_ofPred_eq, not_lt, E₁, E₂] at hnot
    have hπ := hπ_pos n; have hd := one_sub_two_mul_stdGaussianSurv_pos hnk_pos
    have hsp := empTailProp_split (hparts n).2.1 (fun i ↦ Z n ω i) (I₁ n) (k n)
    have ht1 : -(ε / 8) * pi₀ ≤ (1 - pi₀) * (empTailProp (fun i ↦
        Z n ω (subsetEnum (I₁ n)ᶜ i)) (k n) - 2 * d) := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le ((div_le_iff₀ hπ).mp hnot.1))
        (sub_nonneg.mpr (signalProp_le_one (p n) (I₁ n))), mul_nonneg hε.le (sq_nonneg pi₀)]
    have ht2 : -(ε / 8) * pi₀ ≤ pi₀ * (empTailProp (fun i ↦
        Z n ω (subsetEnum (I₁ n) i)) (k n) - 1) := by nlinarith [hnot.2, hπ.le]
    have ht3 : -(ε / 8) * pi₀ ≤ -(c * thetaBoundingFun θ (k n)) := by
      rw [thetaBoundingFun_def]; linarith [(div_le_iff₀ hπ).mp hncδ]
    have hlt : (1 - ε) * pi₀ < (empTailProp (fun i ↦ Z n ω i) (k n) - 2 * d -
        c * thetaBoundingFun θ (k n)) / (1 - 2 * d) := (lt_div_iff₀ hd).mpr (by
      nlinarith [mul_lt_mul_of_pos_right (by nlinarith : 3 / 8 * ε < ε * (1 - 2 * d)) hπ])
    exact hω (hlt.trans_le (le_discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun θ) c hnk))
  linarith [measureReal_mono (μ := P n) hsub, measureReal_union_le (μ := P n) (E₁ n) (E₂ n),
    one_le_measReal_add_compl (P n) Aset]

/-- Sharp asymptotic upper bound `P((1 - ε) * π_n < π̂*_δ) → 1` for `δ(t) = [Φ̄(t)]^θ` with
`θ ∈ (0, 1 / 2]` under grid-reachability and the two-branch signal-intensity condition. -/
theorem discreteHalf_upper_bound {θ α : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hα0 : 0 < α)
    (_hα1 : α ≤ 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {p : ℕ → ℕ} {I₁ : ∀ n, Finset (Fin (p n))} {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ℕ → ℝ} {Z W : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))} (hS : ∀ n, (S n).PosSemidef)
    (hdiag : ∀ n i, S n i i = 1) (hW : ∀ n, HasLaw (W n) (multivariateGaussian 0 (S n)) (P n))
    (hmatch : ∀ n, (P n).map (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ Z n ω j.1) = (P n).map
      (fun ω (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ W n ω j.1))
    (hsig : ∀ n, ∀ j ∈ I₁ n, HasLaw (fun ω ↦ Z n ω j) (gaussianReal (A n) 1) (P n))
    (hπ_pos : ∀ n, 0 < signalProp (p n) (I₁ n)) (hπ_lt : ∀ n, signalProp (p n) (I₁ n) < 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0)) (hA : Tendsto A atTop atTop)
    (hgrid : Tendsto (fun n ↦ discreteHalfBound (S n) θ α * (stdGaussianSurv (Nat.floor
      (Real.sqrt (5 * Real.log (p n))))) ^ θ / signalProp (p n) (I₁ n)) atTop (𝓝 0)) (hcond :
    ((∀ᶠ n in atTop, signalProp (p n) (I₁ n) < Real.sqrt (meanAbsCorr (S n) * (Real.log (p n)) ^
      (θ + 1 / 2))) ∧ Tendsto (fun n ↦ A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n) ^
      (1 / θ)) / ((meanAbsCorr (S n)) ^ (1 / (2 * θ)) * (Real.log (p n)) ^
      ((θ + 1 / 2) / (2 * θ))))) atTop atTop) ∨ (∀ᶠ n in atTop, Real.sqrt (meanAbsCorr (S n) *
      (Real.log (p n)) ^ (θ + 1 / 2)) ≤ signalProp (p n) (I₁ n))) : ∀ ε > 0, Tendsto (fun n ↦
    (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) < discretePiHat (fun i ↦ Z n ω i)
      (thetaBoundingFun θ) (discreteHalfBound (S n) θ α)}) atTop (𝓝 1) := by
  have hparts := fun n ↦ signalProp_pos_parts (hπ_pos n) (hπ_lt n)
  have hρ_pos (n) : 0 < meanAbsCorr (S n) := lt_of_lt_of_le (inv_pos.mpr
    (Nat.cast_pos.mpr (hparts n).2.1)) (inv_le_meanAbsCorr (hparts n).2.1 (hdiag n))
  have hlog_pos (n) : 0 < log (p n) := log_pos (by exact_mod_cast (hparts n).1)
  let N (n) := Nat.floor √(5 * log (p n))
  have hN_tend : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp ((tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_p_atTop_of_signalProp_tendsto
        (Eventually.of_forall fun n ↦ ⟨hπ_pos n, hπ_lt n⟩) hπ_tend))).const_mul_atTop
      (by norm_num))))
  let F (n m : ℕ) :=
    discreteHalfBound (S n) θ α * (stdGaussianSurv m) ^ θ / signalProp (p n) (I₁ n)
  have hF0 (n m) : 0 ≤ F n m := div_nonneg (mul_nonneg (discreteHalfBound_nonneg _ _ _)
    (rpow_nonneg (stdGaussianSurv_nonneg _) _)) (hπ_pos n).le
  rcases hcond with ⟨hbranch1, hdiff1⟩ | hbranch2
  · let D (n) := meanAbsCorr (S n) ^ (1 / (2 * θ)) * log (p n) ^ ((θ + 1 / 2) / (2 * θ))
    have hD_pos (n) : 0 < D n :=
      mul_pos (rpow_pos_of_pos (hρ_pos n) _) (rpow_pos_of_pos (hlog_pos n) _)
    have hD_pow (n) : (D n) ^ θ = √(meanAbsCorr (S n) * log (p n) ^ (θ + 1 / 2)) := by
      have hρ := (hρ_pos n).le; have hlog := (hlog_pos n).le
      rw [mul_rpow (rpow_nonneg hρ _) (rpow_nonneg hlog _), ← rpow_mul hρ, ← rpow_mul hlog,
        sqrt_eq_rpow, mul_rpow hρ (rpow_nonneg hlog _), ← rpow_mul hlog,
        show 1 / (2 * θ) * θ = 1 / 2 by field_simp [hθ.1.ne'],
        show (θ + 1 / 2) / (2 * θ) * θ = (θ + 1 / 2) * (1 / 2) by field_simp [hθ.1.ne']]
    let q (n) := signalProp (p n) (I₁ n) ^ (1 / θ) / D n; let B (n) := stdGaussianSurvInv (q n)
    let t (n) := max (A n / 2) ((A n + B n) / 2); let k (n) := min (Nat.floor (t n)) (N n)
    have ht_tend : Tendsto t atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_max_left (A n / 2) _) (hA.atTop_div_const zero_lt_two)
    obtain ⟨hk_tend, hk_mem⟩ := grid_min_props ht_tend hN_tend
    have hmin_diff : Tendsto (fun n ↦ min (A n / 2) ((A n - B n) / 2)) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ (((hA.atTop_div_const zero_lt_two).eventually
        (eventually_ge_atTop M)).and ((hdiff1.atTop_div_const zero_lt_two).eventually
        (eventually_ge_atTop M))).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2
    have hA_diff_k : Tendsto (fun n ↦ A n - (k n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop ((hA.eventually (eventually_ge_atTop (0 : ℝ))).mono fun n hnA ↦ by
        have h1 : t n ≤ A n - min (A n / 2) ((A n - B n) / 2) := max_le
          (by linarith [min_le_left (A n / 2) ((A n - B n) / 2)])
          (by linarith [min_le_right (A n / 2) ((A n - B n) / 2)])
        linarith [(by exact_mod_cast min_le_left _ _ : (k n : ℝ) ≤ Nat.floor (t n)).trans
          (Nat.floor_le ((by linarith : 0 ≤ A n / 2).trans (le_max_left _ _)))]) hmin_diff
    have hq_mem : ∀ᶠ n in atTop, q n ∈ Ioo (0 : ℝ) 1 := hbranch1.mono fun n hn ↦
      ⟨div_pos (rpow_pos_of_pos (hπ_pos n) _) (hD_pos n), (div_lt_one (hD_pos n)).mpr
        ((rpow_lt_rpow (hπ_pos n).le (hn.trans_eq (hD_pow n).symm) (div_pos one_pos hθ.1)
          ).trans_eq (by rw [← rpow_mul (hD_pos n).le, mul_one_div_cancel hθ.1.ne', rpow_one]))⟩
    have ht_sub_B : Tendsto (fun n ↦ (Nat.floor (t n) : ℝ) - B n) atTop atTop :=
      tendsto_atTop_mono' atTop (Eventually.of_forall fun n ↦ by
        have hfl := Nat.sub_one_lt_floor (t n); have hm1 := min_le_right (A n / 2) ((A n - B n) / 2)
        have hm2 := le_max_right (A n / 2) ((A n + B n) / 2); linarith)
        (hmin_diff.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have hdiv_tend : Tendsto (fun n ↦ F n (Nat.floor (t n))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n ↦ discreteHalfConst α * (stdGaussianSurv (Nat.floor (t n) : ℝ) /
          stdGaussianSurv (B n)) ^ θ) atTop (𝓝 0) := by
        simpa [zero_rpow hθ.1.ne'] using (((tendsto_stdGaussianSurv_div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp ht_tend))
          ht_sub_B).rpow_const (Or.inr hθ.1.le)).const_mul (discreteHalfConst α))
      refine hbase.congr' ?_; filter_upwards [hq_mem] with n hqn
      dsimp [F]; rw [stdGaussianSurv_stdGaussianSurvInv hqn, div_rpow (stdGaussianSurv_nonneg _)
        hqn.1.le, show (q n) ^ θ = signalProp (p n) (I₁ n) / (D n) ^ θ by
        dsimp [q]; rw [div_rpow (rpow_nonneg (hπ_pos n).le _) (hD_pos n).le,
          ← rpow_mul (hπ_pos n).le, one_div_mul_cancel hθ.1.ne', rpow_one],
        hD_pow n, discreteHalfBound_def]
      have hs_pos := sqrt_pos.mpr (mul_pos (hρ_pos n) (rpow_pos_of_pos (hlog_pos n) (θ + 1 / 2)))
      field_simp [(hπ_pos n).ne', hs_pos.ne']
    exact discreteHalf_upper_bound_of_gridSeq hθ hα0 hS hdiag hW hmatch hsig hπ_pos hπ_lt hπ_tend
      hk_mem hk_tend hA_diff_k (tendsto_min_seq_zero hF0 (Eventually.of_forall fun _ ↦ le_rfl)
        hdiv_tend hgrid)
  · let k (n) := min (Nat.floor (A n / 2)) (N n)
    obtain ⟨hk_tend, hk_mem⟩ := grid_min_props (hA.atTop_div_const zero_lt_two) hN_tend
    have hA_diff_k : Tendsto (fun n ↦ A n - (k n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop ((hA.eventually (eventually_ge_atTop (0 : ℝ))).mono fun n hnA ↦ by
        linarith [(by exact_mod_cast min_le_left _ _ : (k n : ℝ) ≤ Nat.floor (A n / 2)).trans
          (Nat.floor_le (by linarith))]) (hA.atTop_div_const zero_lt_two)
    have hfa : ∀ᶠ n in atTop, F n (Nat.floor (A n / 2)) ≤
        discreteHalfConst α * (stdGaussianSurv (Nat.floor (A n / 2) : ℝ)) ^ θ :=
      hbranch2.mono fun n hbn ↦ by
        have hc_le : discreteHalfBound (S n) θ α / signalProp (p n) (I₁ n) ≤
            discreteHalfConst α := by
          rw [div_le_iff₀ (hπ_pos n), discreteHalfBound_def]
          exact mul_le_mul_of_nonneg_left hbn (discreteHalfConst_nonneg α)
        simpa [F, mul_div_right_comm] using
          mul_le_mul_of_nonneg_right hc_le (rpow_nonneg (stdGaussianSurv_nonneg _) _)
    exact discreteHalf_upper_bound_of_gridSeq hθ hα0 hS hdiag hW hmatch hsig hπ_pos hπ_lt hπ_tend
      hk_mem hk_tend hA_diff_k (tendsto_min_seq_zero hF0 hfa (by simpa [zero_rpow hθ.1.ne'] using
      (((tendsto_stdGaussianSurv_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_nat_floor_atTop.comp (hA.atTop_div_const zero_lt_two)))).rpow_const
        (Or.inr hθ.1.le)).const_mul (discreteHalfConst α))) hgrid)

/-- Joint-normal (`model:joint_normal`) upper-bound consistency for `θ ∈ (0, 1 / 2]`. -/
theorem discreteHalf_upper_bound_jointNormal {θ α : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hα0 : 0 < α) (hα1 : α ≤ 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {I₁ : ∀ n, Finset (Fin (p n))}
    {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ℕ → ℝ}
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))} (hS : ∀ n, (S n).PosSemidef)
    (hdiag : ∀ n i, S n i i = 1)
    (hZ : ∀ n, HasLaw (Z n) (multivariateGaussian (signalMean (I₁ n) (A n)) (S n)) (P n))
    (hπ_pos : ∀ n, 0 < signalProp (p n) (I₁ n)) (hπ_lt : ∀ n, signalProp (p n) (I₁ n) < 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0)) (hA : Tendsto A atTop atTop)
    (hgrid : Tendsto (fun n ↦ discreteHalfBound (S n) θ α * (stdGaussianSurv (Nat.floor
      (Real.sqrt (5 * Real.log (p n))))) ^ θ / signalProp (p n) (I₁ n)) atTop (𝓝 0)) (hcond :
    ((∀ᶠ n in atTop, signalProp (p n) (I₁ n) < Real.sqrt (meanAbsCorr (S n) * (Real.log (p n)) ^
      (θ + 1 / 2))) ∧ Tendsto (fun n ↦ A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n) ^
      (1 / θ)) / ((meanAbsCorr (S n)) ^ (1 / (2 * θ)) * (Real.log (p n)) ^
      ((θ + 1 / 2) / (2 * θ))))) atTop atTop) ∨ (∀ᶠ n in atTop, Real.sqrt (meanAbsCorr (S n) *
      (Real.log (p n)) ^ (θ + 1 / 2)) ≤ signalProp (p n) (I₁ n))) : ∀ ε > 0, Tendsto (fun n ↦
    (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) < discretePiHat (fun i ↦ Z n ω i)
      (thetaBoundingFun θ) (discreteHalfBound (S n) θ α)}) atTop (𝓝 1) :=
  discreteHalf_upper_bound hθ hα0 hα1 hS hdiag
    (fun n ↦ hasLaw_sub_signalMean (hS n) (hZ n))
    (fun n ↦ congrArg (P n).map (funext fun ω ↦ funext fun ⟨j, hj⟩ ↦ by
      simp [signalMean_apply, Finset.mem_compl.mp hj]))
    (fun n j hj ↦ by
      have hm := (measurePreserving_eval_multivariateGaussian (μ := signalMean (I₁ n) (A n))
        (hS n) (i := j)).fun_comp_hasLaw (hZ n)
      simpa [signalMean_apply, hj, hdiag n j] using hm)
    hπ_pos hπ_lt hπ_tend hA hgrid hcond

end Papers.arxiv_2102_09053
