module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit N. Kumar, "Bounds on Negative Binomial
   Approximation to Call Function", arXiv:2105.07191, https://arxiv.org/abs/2105.07191. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07191.LocalDependenceDefs
public import Papers.arxiv_2105_07191.SteinNonuniformBounds

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Mean-Matching Locally Dependent Bounds and Bernoulli Corollary

This module formalizes the first-order telescoping identity (`10:m2`), the mean-matching branch of
Theorem 3.1 (`10:th1`), the covariance-matching cancellation (`10:m3`), Corollary 3.1 (`10:cor2`,
`10:ak15`) for locally dependent Bernoulli indicators, and Remark 3.1(i) from Amit N. Kumar,
*Bounds on Negative Binomial Approximation to Call Function*.

## Main results

* `Papers.arxiv_2105_07191.integral_nbSteinOp_eq_first_telescope`: first-order telescoping
  expansion (`10:m2`) of `𝔼[𝒜 g_z(V)]`.
* `Papers.arxiv_2105_07191.uniform_bound_locallyDependent_mean` and
  `Papers.arxiv_2105_07191.nonuniform_bound_locallyDependent_mean`: uniform and non-uniform
  bounds under mean matching (Theorem 3.1, first branch).
* `Papers.arxiv_2105_07191.sum_localDepCovCoeff_eq_zero`: covariance-matching cancellation
  (`10:m3`) under `𝔼[N_{r,p}] = 𝔼[V]` and `Var(N_{r,p}) = Var(V)`.
* `Papers.arxiv_2105_07191.uniform_bound_locallyDependent_bernoulli`: specialized uniform bound
  for locally dependent Bernoulli indicators (Corollary 3.1).
* `Papers.arxiv_2105_07191.mean_lt_variance_of_nb_match`: Remark 3.1(i) (`𝔼[V] < Var(V)`
  whenever `𝔼[N_{r,p}] = 𝔼[V]` and `Var(N_{r,p}) = Var(V)`).

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

/-! ### Shared measurability, integrability, and algebraic helper lemmas -/

/-- Almost everywhere strong measurability of a real-valued function composed with a measurable map
into a discrete measurable space. -/
theorem aestronglyMeasurable_of_discrete {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {f : Ω → α} (hf : Measurable f) (φ : α → ℝ) :
    AEStronglyMeasurable (fun ω ↦ φ (f ω)) P :=
  (Measurable.of_discrete.comp hf).aestronglyMeasurable

/-- Measurability of `totalSum J ζ`. -/
theorem measurable_totalSum {ι Ω : Type*} [MeasurableSpace Ω] {J : Finset ι}
    {ζ : ι → Ω → ℕ} (hζm : ∀ i ∈ J, Measurable (ζ i)) : Measurable (totalSum J ζ) := by
  rw [totalSum_def]; exact measurable_subsetSum hζm

/-- Measurability of `leaveASum J A ζ i`. -/
theorem measurable_leaveASum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {J : Finset ι} (A : ι → Finset ι) {ζ : ι → Ω → ℕ}
    (hζm : ∀ i ∈ J, Measurable (ζ i)) (i : ι) : Measurable (leaveASum J A ζ i) := by
  rw [leaveASum_def]; exact measurable_subsetSum fun j hj ↦ hζm j (Finset.mem_sdiff.mp hj).1

/-- Measurability of `leaveBSum J B ζ i`. -/
theorem measurable_leaveBSum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {J : Finset ι} (B : ι → Finset ι) {ζ : ι → Ω → ℕ}
    (hζm : ∀ i ∈ J, Measurable (ζ i)) (i : ι) : Measurable (leaveBSum J B ζ i) := by
  rw [leaveBSum_def]; exact measurable_subsetSum fun j hj ↦ hζm j (Finset.mem_sdiff.mp hj).1

/-- First-moment integrability of a `ℕ`-valued random variable from finite third moment. -/
theorem integrable_natCast_of_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) : Integrable (fun ω ↦ (X ω : ℝ)) P := by
  refine (hX3.add (integrable_const (1 : ℝ))).mono'
    (aestronglyMeasurable_of_discrete hXm fun n ↦ (n : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; dsimp only [Pi.add_apply]
  rcases Nat.eq_zero_or_pos (X ω) with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ (X ω : ℝ) := by exact_mod_cast hpos
    have h2 : (X ω : ℝ) ≤ (X ω : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Second-moment integrability of a `ℕ`-valued random variable from finite third moment. -/
theorem integrable_natCast_sq_of_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) : Integrable (fun ω ↦ (X ω : ℝ) ^ 2) P := by
  refine (hX3.add (integrable_const (1 : ℝ))).mono'
    (aestronglyMeasurable_of_discrete hXm fun n ↦ (n : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  rcases Nat.eq_zero_or_pos (X ω) with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ (X ω : ℝ) := by exact_mod_cast hpos
    nlinarith

/-- Triple product integrability from finite third moments. -/
theorem integrable_triple_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℕ} (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (hY3 : Integrable (fun ω ↦ (Y ω : ℝ) ^ 3) P)
    (hZ3 : Integrable (fun ω ↦ (Z ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (X ω : ℝ) * (Y ω : ℝ) * (Z ω : ℝ)) P := by
  refine (((hX3.add hY3).add hZ3).div_const 3).mono'
    (aestronglyMeasurable_of_discrete (hXm.prodMk (hYm.prodMk hZm))
      fun t ↦ (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.div_apply, Pi.add_apply]
  have h1 : 3 * ((X ω : ℝ) * (Y ω : ℝ) * (Z ω : ℝ)) ≤
      (X ω : ℝ) ^ 3 + (Y ω : ℝ) ^ 3 + (Z ω : ℝ) ^ 3 :=
    by nlinarith [sq_nonneg ((X ω : ℝ) - (Y ω : ℝ)), sq_nonneg ((Y ω : ℝ) - (Z ω : ℝ)),
      sq_nonneg ((Z ω : ℝ) - (X ω : ℝ)), Nat.cast_nonneg (α := ℝ) (X ω),
      Nat.cast_nonneg (α := ℝ) (Y ω), Nat.cast_nonneg (α := ℝ) (Z ω)]
  linarith

/-- Pairwise product integrability from finite third moments. -/
theorem integrable_pair_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hXm : Measurable X) (hYm : Measurable Y)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (hY3 : Integrable (fun ω ↦ (Y ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (X ω : ℝ) * (Y ω : ℝ)) P := by
  have h := integrable_triple_natCast hXm hYm (measurable_const (a := (1 : ℕ))) hX3 hY3
    (integrable_const (((1 : ℕ) : ℝ) ^ 3))
  simpa using h

/-- Integrability of `subsetSum s ζ` from finite third moments on `J`. -/
theorem integrable_subsetSum_natCast {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J s : Finset ι} (hsJ : s ⊆ J) {ζ : ι → Ω → ℕ}
    (hζm : ∀ i ∈ J, Measurable (ζ i)) (hζ3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (subsetSum s ζ ω : ℝ)) P := by
  rw [show (fun ω ↦ (subsetSum s ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ s, (ζ i ω : ℝ) from
    funext fun ω ↦ by simp [subsetSum_apply]]
  exact MeasureTheory.integrable_finsetSum s fun i hi ↦
    integrable_natCast_of_cube (hζm i (hsJ hi)) (hζ3 i (hsJ hi))

/-- Third-moment integrability of `subsetSum s ζ` from finite third moments on `J`. -/
theorem integrable_subsetSum_cube {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J s : Finset ι} (hsJ : s ⊆ J) {ζ : ι → Ω → ℕ}
    (hζm : ∀ i ∈ J, Measurable (ζ i)) (hζ3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (subsetSum s ζ ω : ℝ) ^ 3) P := by
  have hexp : (fun ω ↦ (subsetSum s ζ ω : ℝ) ^ 3) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, (ζ i ω : ℝ) * (ζ j ω : ℝ) * (ζ k ω : ℝ) := by
    funext ω; simp only [subsetSum_apply, Nat.cast_sum, pow_succ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  exact MeasureTheory.integrable_finsetSum s fun i hi ↦
    MeasureTheory.integrable_finsetSum s fun j hj ↦
      MeasureTheory.integrable_finsetSum s fun k hk ↦ integrable_triple_natCast
        (hζm i (hsJ hi)) (hζm j (hsJ hj)) (hζm k (hsJ hk))
        (hζ3 i (hsJ hi)) (hζ3 j (hsJ hj)) (hζ3 k (hsJ hk))

/-- Linear combination grouping across a `Finset`. -/
theorem finset_sum_linear_comb {ι : Type*} (J : Finset ι) (p : ℝ) (a b c d : ι → ℝ) :
    p * ∑ i ∈ J, a i * b i + (1 - p) * ∑ i ∈ J, c i - ∑ i ∈ J, d i =
      ∑ i ∈ J, (p * a i * b i + (1 - p) * c i - d i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma memLp_two_totalSum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ}
    (hζm : ∀ i ∈ J, Measurable (ζ i)) (hζ3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P) :
    MemLp (fun ω ↦ (totalSum J ζ ω : ℝ)) 2 P := by
  have hm : Measurable (fun ω ↦ (totalSum J ζ ω : ℝ)) :=
    Measurable.of_discrete.comp (measurable_totalSum hζm)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    show (fun ω ↦ (totalSum J ζ ω : ℝ) ^ 2) = fun ω ↦ (subsetSum J ζ ω : ℝ) ^ 2 from
      funext fun ω ↦ by rw [totalSum_def]]
  exact integrable_natCast_sq_of_cube (measurable_subsetSum hζm)
    (integrable_subsetSum_cube (Finset.Subset.refl J) hζm hζ3)

private lemma indep_integral_mul_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} (hXY : ProbabilityTheory.IndepFun X Y P) (hXm : Measurable X)
    (hYm : Measurable Y) (f g : ℕ → ℝ) :
    ∫ ω, f (X ω) * g (Y ω) ∂P = (∫ ω, f (X ω) ∂P) * (∫ ω, g (Y ω) ∂P) :=
  (hXY.comp Measurable.of_discrete Measurable.of_discrete).integral_fun_mul_eq_mul_integral
    (aestronglyMeasurable_of_discrete hXm f) (aestronglyMeasurable_of_discrete hYm g)

private lemma abs_integral_mul_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w f b : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hf_m : AEStronglyMeasurable (fun ω ↦ w ω * f ω) P)
    (hb_int : Integrable (fun ω ↦ w ω * b ω) P) (hbound : ∀ ω, |f ω| ≤ b ω) :
    |∫ ω, w ω * f ω ∂P| ≤ ∫ ω, w ω * b ω ∂P := by
  have hf_int : Integrable (fun ω ↦ w ω * f ω) P := hb_int.mono' hf_m
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw ω)]
      exact mul_le_mul_of_nonneg_left (hbound ω) (hw ω))
  refine abs_integral_le_integral_abs.trans (integral_mono hf_int.abs hb_int fun ω ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw ω)]; exact mul_le_mul_of_nonneg_left (hbound ω) (hw ω)

/-! ### Theorem 3.1 (mean-matching branch) -/

/-- **First-order Stein operator telescoping identity (`10:m2`)**: Under mean matching
`𝔼[N_{r,p}] = 𝔼[V]`, expresses `𝔼[𝒜 g_z(V)]` as a telescoping sum over `i ∈ J` of forward
differences `Δ g_z` shifted by `V_i = leaveASum J A ζ i`. -/
theorem integral_nbSteinOp_eq_first_telescope {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {A B : ι → Finset ι} {ζ : ι → Ω → ℕ} {r p z : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z)
    (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P) :
    ∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P =
      p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
        (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff (nbSteinSol r p z) (leaveASum J A ζ i ω + j + 1) ∂P) +
      (1 - p) * ∑ i ∈ J,
        (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff (nbSteinSol r p z) (leaveASum J A ζ i ω + j + 1) ∂P) -
      ∑ i ∈ J,
        (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          fwdDiff (nbSteinSol r p z) (leaveASum J A ζ i ω + j + 1) ∂P) := by
  let g := nbSteinSol r p z
  let C : ℝ := Real.rpow p (-(r + 1))
  have hg_bound : ∀ k, |g k| ≤ C := abs_nbSteinSol_le hr hp0 hp1 hz
  have hAJ : ∀ i ∈ J, A i ⊆ J := fun i hi ↦ (hld.A_subset_B i hi).trans (hld.B_subset_J i hi)
  have hV_meas := measurable_totalSum hld.measurable
  have hg_V1_int : Integrable (fun ω ↦ g (totalSum J ζ ω + 1)) P :=
    Integrable.of_bound (aestronglyMeasurable_of_discrete hV_meas fun n ↦ g (n + 1)) C
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bound _)
  have hζ_int (i : ι) (hi : i ∈ J) := integrable_natCast_of_cube (hld.measurable i hi) (h_int3 i hi)
  have hζ_gV_int (s : ℕ) (i : ι) (hi : i ∈ J) :
      Integrable (fun ω ↦ (ζ i ω : ℝ) * g (totalSum J ζ ω + s)) P := by
    refine ((hζ_int i hi).mul_const C).mono'
      (aestronglyMeasurable_of_discrete ((hld.measurable i hi).prodMk hV_meas)
        fun t ↦ (t.1 : ℝ) * g (t.2 + s)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hg_bound _) (Nat.cast_nonneg _)
  have hζ_gV0_int (i : ι) (hi : i ∈ J) : Integrable (fun ω ↦ (ζ i ω : ℝ) * g (totalSum J ζ ω)) P :=
    by simpa using hζ_gV_int 0 i hi
  have h_op_split :
      (fun ω ↦ nbSteinOp r p g (totalSum J ζ ω)) =
        (fun ω ↦ (r * (1 - p)) * g (totalSum J ζ ω + 1) +
          (1 - p) * ∑ i ∈ J, (ζ i ω : ℝ) * g (totalSum J ζ ω + 1) -
          ∑ i ∈ J, (ζ i ω : ℝ) * g (totalSum J ζ ω)) := by
    funext ω
    have hV_sum : (totalSum J ζ ω : ℝ) = ∑ i ∈ J, (ζ i ω : ℝ) := by simp [totalSum_apply]
    simp only [nbSteinOp_def, hV_sum, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (by ring)
      (Finset.sum_congr rfl fun i _ ↦ by ring)) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hrq_eq : r * (1 - p) = p * ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P := by
    have hp_ne : p ≠ 0 := hp0.ne'
    have hmean_sum : (∫ ω, (totalSum J ζ ω : ℝ) ∂P) = ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P := by
      rw [show (fun ω ↦ (totalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) from
        funext fun ω ↦ by simp [totalSum_apply], MeasureTheory.integral_finsetSum J hζ_int]
    calc r * (1 - p) = p * (r * (1 - p) / p) := by field_simp
      _ = p * ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P := by rw [h_mean, hmean_sum]
  have hm0 :
      ∫ ω, nbSteinOp r p g (totalSum J ζ ω) ∂P =
        p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, g (totalSum J ζ ω + 1) ∂P) +
        (1 - p) * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (totalSum J ζ ω + 1) ∂P) -
        ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (totalSum J ζ ω) ∂P) := by
    have h_sum1_int : Integrable (fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) * g (totalSum J ζ ω + 1)) P :=
      MeasureTheory.integrable_finsetSum J (hζ_gV_int 1)
    have h_sum0_int : Integrable (fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) * g (totalSum J ζ ω)) P :=
      MeasureTheory.integrable_finsetSum J hζ_gV0_int
    have h_add_int : Integrable (fun ω ↦ (r * (1 - p)) * g (totalSum J ζ ω + 1) +
        (1 - p) * ∑ i ∈ J, (ζ i ω : ℝ) * g (totalSum J ζ ω + 1)) P :=
      (hg_V1_int.const_mul (r * (1 - p))).add (h_sum1_int.const_mul (1 - p))
    rw [h_op_split, integral_sub h_add_int h_sum0_int,
      integral_add (hg_V1_int.const_mul (r * (1 - p))) (h_sum1_int.const_mul (1 - p)),
      integral_const_mul, integral_const_mul,
      MeasureTheory.integral_finsetSum J (hζ_gV_int 1),
      MeasureTheory.integral_finsetSum J hζ_gV0_int, hrq_eq, mul_assoc p, Finset.sum_mul]
  have hm1 (i : ι) (hi : i ∈ J) :
      p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, g (leaveASum J A ζ i ω + 1) ∂P) +
      (1 - p) * (∫ ω, (ζ i ω : ℝ) * g (leaveASum J A ζ i ω + 1) ∂P) -
      (∫ ω, (ζ i ω : ℝ) * g (leaveASum J A ζ i ω + 1) ∂P) = 0 := by
    rw [indep_integral_mul_natCast (indep_ζ_leaveASum hld hi) (hld.measurable i hi)
      (measurable_leaveASum A hld.measurable i) (fun k ↦ (k : ℝ)) (fun k ↦ g (k + 1))]; ring
  rw [hm0]
  have hsub_zero :
      (p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, g (totalSum J ζ ω + 1) ∂P) +
        (1 - p) * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (totalSum J ζ ω + 1) ∂P) -
        ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (totalSum J ζ ω) ∂P)) =
      ∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) *
            ((∫ ω, g (totalSum J ζ ω + 1) ∂P) - (∫ ω, g (leaveASum J A ζ i ω + 1) ∂P)) +
          (1 - p) * ((∫ ω, (ζ i ω : ℝ) * g (totalSum J ζ ω + 1) ∂P) -
            (∫ ω, (ζ i ω : ℝ) * g (leaveASum J A ζ i ω + 1) ∂P)) -
          ((∫ ω, (ζ i ω : ℝ) * g (totalSum J ζ ω) ∂P) -
            (∫ ω, (ζ i ω : ℝ) * g (leaveASum J A ζ i ω + 1) ∂P))) := by
    rw [← sub_zero (_ + _ - _), ← Finset.sum_eq_zero hm1, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub_zero, finset_sum_linear_comb]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hVi_meas := measurable_leaveASum A hld.measurable i
  have hg_Vi1_int : Integrable (fun ω ↦ g (leaveASum J A ζ i ω + 1)) P :=
    Integrable.of_bound (aestronglyMeasurable_of_discrete hVi_meas fun n ↦ g (n + 1)) C
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bound _)
  have hζ_gVi1_int : Integrable (fun ω ↦ (ζ i ω : ℝ) * g (leaveASum J A ζ i ω + 1)) P := by
    refine ((hζ_int i hi).mul_const C).mono'
      (aestronglyMeasurable_of_discrete ((hld.measurable i hi).prodMk hVi_meas)
        fun t ↦ (t.1 : ℝ) * g (t.2 + 1)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hg_bound _) (Nat.cast_nonneg _)
  have htel1 :
      (fun ω ↦ g (totalSum J ζ ω + 1) - g (leaveASum J A ζ i ω + 1)) =
        fun ω ↦ ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) := by
    funext ω; rw [totalSum_eq_leaveASum_add hAJ ζ hi ω]
    have hsum := Finset.sum_range_sub (fun j ↦ g (leaveASum J A ζ i ω + j + 1))
      (subsetSum (A i) ζ ω)
    simp only [Nat.add_zero, ← add_assoc] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fwdDiff_def]
  have htel2 :
      (fun ω ↦ (ζ i ω : ℝ) * g (totalSum J ζ ω) - (ζ i ω : ℝ) * g (leaveASum J A ζ i ω + 1)) =
        fun ω ↦ (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) := by
    funext ω; rw [totalSum_eq_leaveASum_add hAJ ζ hi ω]
    rcases eq_or_lt_of_le (Nat.zero_le (subsetSum (A i) ζ ω)) with ha0 | ha_pos
    · have hx0 : ζ i ω = 0 := Nat.le_zero.mp (ha0 ▸ le_subsetSum_of_mem (hld.mem_A i hi) ζ ω)
      rw [← ha0]; simp [hx0]
    · rw [← mul_sub]; congr 1
      have hsum := Finset.sum_range_sub (fun j ↦ g (leaveASum J A ζ i ω + j + 1))
        (subsetSum (A i) ζ ω - 1)
      simp only [Nat.add_zero, ← add_assoc] at hsum
      rw [show leaveASum J A ζ i ω + subsetSum (A i) ζ ω =
        leaveASum J A ζ i ω + (subsetSum (A i) ζ ω - 1) + 1 by omega, ← hsum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [fwdDiff_def]
  have hmul_sub :
      (fun ω ↦ (ζ i ω : ℝ) * g (totalSum J ζ ω + 1) - (ζ i ω : ℝ) * g (leaveASum J A ζ i ω + 1)) =
        fun ω ↦ (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) :=
    funext fun ω ↦ by rw [← mul_sub, congrFun htel1 ω]
  rw [← integral_sub hg_V1_int hg_Vi1_int, htel1,
    ← integral_sub (hζ_gV_int 1 i hi) hζ_gVi1_int, hmul_sub,
    ← integral_sub (hζ_gV0_int i hi) hζ_gVi1_int, htel2]

private lemma abs_integral_nbSteinOp_le_of_fwdDiff_bound {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {A B : ι → Finset ι} {ζ : ι → Ω → ℕ} {r p z M : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z)
    (hfwd : ∀ k ≥ 1, |fwdDiff (nbSteinSol r p z) k| ≤ M)
    (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
      M * localDepMeanFactor P J A ζ p := by
  let g := nbSteinSol r p z
  have hAJ : ∀ i ∈ J, A i ⊆ J := fun i hi ↦ (hld.A_subset_B i hi).trans (hld.B_subset_J i hi)
  have hζ_int (i : ι) (hi : i ∈ J) := integrable_natCast_of_cube (hld.measurable i hi) (h_int3 i hi)
  have hA_int (i : ι) (hi : i ∈ J) := integrable_subsetSum_natCast (hAJ i hi) hld.measurable h_int3
  have hζA_int (i : ι) (hi : i ∈ J) :
      Integrable (fun ω ↦ (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ)) P :=
    integrable_pair_natCast (hld.measurable i hi)
      (measurable_subsetSum fun j hj ↦ hld.measurable j (hAJ i hi hj))
      (h_int3 i hi) (integrable_subsetSum_cube (hAJ i hi) hld.measurable h_int3)
  rw [integral_nbSteinOp_eq_first_telescope hr hp0 hp1 hz hld h_int3 h_mean,
    localDepMeanFactor_def, finset_sum_linear_comb, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hAm : Measurable (subsetSum (A i) ζ) :=
    measurable_subsetSum fun j hj ↦ hld.measurable j (hAJ i hi hj)
  have hVim := measurable_leaveASum A hld.measurable i
  have hsum_le (n v : ℕ) : |∑ j ∈ Finset.range n, fwdDiff g (v + j + 1)| ≤ M * (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range n, |fwdDiff g (v + j + 1)| ≤ ∑ _j ∈ Finset.range n, M :=
          Finset.sum_le_sum fun j _ ↦ hfwd _ (by omega)
      _ = M * (n : ℝ) := by simp [mul_comm]
  have hb1 :
      |∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P| ≤
        M * ∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P := by
    rw [← integral_const_mul]
    simpa using abs_integral_mul_le_of_bound (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (aestronglyMeasurable_of_discrete (hAm.prodMk hVim)
        fun t ↦ 1 * ∑ j ∈ Finset.range t.1, fwdDiff g (t.2 + j + 1))
      (by simpa using (hA_int i hi).const_mul M) fun ω ↦ hsum_le _ _
  have hb2 :
      |∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P| ≤
        M * ∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P := by
    rw [← integral_const_mul]
    refine (abs_integral_mul_le_of_bound (fun _ ↦ Nat.cast_nonneg _)
      (aestronglyMeasurable_of_discrete ((hld.measurable i hi).prodMk (hAm.prodMk hVim))
        fun t ↦ (t.1 : ℝ) * ∑ j ∈ Finset.range t.2.1, fwdDiff g (t.2.2 + j + 1))
      (((hζA_int i hi).const_mul M).congr (Filter.Eventually.of_forall fun ω ↦ by ring))
      fun ω ↦ hsum_le _ _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring))
  have hb3 :
      |∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P| ≤
        M * ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P := by
    rw [← integral_const_mul]
    have heq_rhs :
        (fun ω ↦ (ζ i ω : ℝ) * (M * ((subsetSum (A i) ζ ω - 1 : ℕ) : ℝ))) =
          fun ω ↦ M * ((ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1)) := by
      funext ω
      rcases eq_or_lt_of_le (Nat.zero_le (subsetSum (A i) ζ ω)) with ha0 | ha_pos
      · have hx0 : ζ i ω = 0 := Nat.le_zero.mp (ha0 ▸ le_subsetSum_of_mem (hld.mem_A i hi) ζ ω)
        simp [hx0]
      · rw [Nat.cast_sub ha_pos]; push_cast; ring
    have hrhs_int :
        Integrable (fun ω ↦ (ζ i ω : ℝ) * (M * ((subsetSum (A i) ζ ω - 1 : ℕ) : ℝ))) P := by
      rw [heq_rhs, show (fun ω ↦ M * ((ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1))) =
          fun ω ↦ M * ((ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ)) - M * (ζ i ω : ℝ) from
          funext fun ω ↦ by ring]
      exact ((hζA_int i hi).const_mul M).sub ((hζ_int i hi).const_mul M)
    refine (abs_integral_mul_le_of_bound (fun _ ↦ Nat.cast_nonneg _)
      (aestronglyMeasurable_of_discrete ((hld.measurable i hi).prodMk (hAm.prodMk hVim))
        fun t ↦ (t.1 : ℝ) * ∑ j ∈ Finset.range (t.2.1 - 1), fwdDiff g (t.2.2 + j + 1))
      hrhs_int fun ω ↦ hsum_le _ _).trans_eq ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun heq_rhs ω)
  have hEζ_nn : 0 ≤ ∫ ω, (ζ i ω : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have h1 :
      |p * (∫ ω, (ζ i ω : ℝ) ∂P) *
          ∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P| ≤
        M * (p * (∫ ω, (ζ i ω : ℝ) ∂P) * ∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp0.le hEζ_nn)]
    exact (mul_le_mul_of_nonneg_left hb1 (mul_nonneg hp0.le hEζ_nn)).trans_eq (by ring)
  have h2 :
      |(1 - p) *
          ∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P| ≤
        M * ((1 - p) * ∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1.le)]
    exact (mul_le_mul_of_nonneg_left hb2 (sub_nonneg.mpr hp1.le)).trans_eq (by ring)
  calc |p * (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P) -
        (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P)|
      ≤ |p * (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P)| +
        |∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P| := abs_sub _ _
    _ ≤ |p * (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P)| +
        |(1 - p) * (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P)| +
        |∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ M * (p * (∫ ω, (ζ i ω : ℝ) ∂P) * ∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
        M * ((1 - p) * ∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) +
        M * ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P :=
        add_le_add (add_le_add h1 h2) hb3
    _ = M * (p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
          (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) +
          ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P) := by ring

/-- **Theorem 3.1 (1), mean-matching case**: Uniform upper bound on `|𝔼[𝒜 g_z(V)]|` for all
`z ≥ 0` when `𝔼[N_{r,p}] = 𝔼[V]`. -/
theorem uniform_bound_locallyDependent_mean {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {A B : ι → Finset ι}
    {ζ : ι → Ω → ℕ} {r p : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P) (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
      (2 * Real.rpow p (-(r + 1)) - p⁻¹) * localDepMeanFactor P J A ζ p :=
  abs_integral_nbSteinOp_le_of_fwdDiff_bound hr hp0 hp1 hz
    (fun k _ ↦ abs_fwdDiff_nbSteinSol_le hr hp0 hp1 hz k) hld h_int3 h_mean

/-- **Theorem 3.1 (2), mean-matching case**: Non-uniform upper bound on `|𝔼[𝒜 g_z(V)]|` for all
`z > 1` when `𝔼[N_{r,p}] = 𝔼[V]`. -/
theorem nonuniform_bound_locallyDependent_mean {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {A B : ι → Finset ι}
    {ζ : ι → Ω → ℕ} {r p : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P) (z : ℝ) (hz : 1 < z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
      nbNonuniformFactor r p z * localDepMeanFactor P J A ζ p :=
  abs_integral_nbSteinOp_le_of_fwdDiff_bound hr hp0 hp1 (by linarith)
    (fun k hk ↦ abs_fwdDiff_nbSteinSol_le_nonuniformFactor hr hp0 hp1 hz hk) hld h_int3 h_mean

/-! ### Covariance cancellation (`10:m3`), Corollary 3.1, and Remark 3.1(i) -/

/-- **Covariance-matching cancellation (`10:m3`)**: Under mean and variance matching
`𝔼[N_{r,p}] = 𝔼[V]` and `Var(N_{r,p}) = Var(V)`, the sum of first-order local dependence
coefficients vanishes. -/
theorem sum_localDepCovCoeff_eq_zero {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {A B : ι → Finset ι}
    {ζ : ι → Ω → ℕ} {r p : ℝ} (hp0 : 0 < p) (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P) :
    ∑ i ∈ J,
      (p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) -
        ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P) = 0 := by
  have hAJ : ∀ i ∈ J, A i ⊆ J := fun i hi ↦ (hld.A_subset_B i hi).trans (hld.B_subset_J i hi)
  have hζ_int (i : ι) (hi : i ∈ J) := integrable_natCast_of_cube (hld.measurable i hi) (h_int3 i hi)
  have hA_int (i : ι) (hi : i ∈ J) := integrable_subsetSum_natCast (hAJ i hi) hld.measurable h_int3
  have hVi_int (i : ι) (hi : i ∈ J) : Integrable (fun ω ↦ (leaveASum J A ζ i ω : ℝ)) P := by
    rw [show (fun ω ↦ (leaveASum J A ζ i ω : ℝ)) = fun ω ↦ (subsetSum (J \ A i) ζ ω : ℝ) from
      funext fun ω ↦ by rw [leaveASum_def]]
    exact integrable_subsetSum_natCast Finset.sdiff_subset hld.measurable h_int3
  have hζA_int (i : ι) (hi : i ∈ J) :
      Integrable (fun ω ↦ (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ)) P :=
    integrable_pair_natCast (hld.measurable i hi)
      (measurable_subsetSum fun j hj ↦ hld.measurable j (hAJ i hi hj))
      (h_int3 i hi) (integrable_subsetSum_cube (hAJ i hi) hld.measurable h_int3)
  have hζVi_int (i : ι) (hi : i ∈ J) :
      Integrable (fun ω ↦ (ζ i ω : ℝ) * (leaveASum J A ζ i ω : ℝ)) P :=
    integrable_pair_natCast (hld.measurable i hi) (measurable_leaveASum A hld.measurable i)
      (h_int3 i hi) (by
        rw [show (fun ω ↦ (leaveASum J A ζ i ω : ℝ) ^ 3) =
          fun ω ↦ (subsetSum (J \ A i) ζ ω : ℝ) ^ 3 from funext fun ω ↦ by rw [leaveASum_def]]
        exact integrable_subsetSum_cube Finset.sdiff_subset hld.measurable h_int3)
  have hζV_int (i : ι) (hi : i ∈ J) :
      Integrable (fun ω ↦ (ζ i ω : ℝ) * (totalSum J ζ ω : ℝ)) P :=
    integrable_pair_natCast (hld.measurable i hi) (measurable_totalSum hld.measurable)
      (h_int3 i hi) (by
        rw [show (fun ω ↦ (totalSum J ζ ω : ℝ) ^ 3) = fun ω ↦ (subsetSum J ζ ω : ℝ) ^ 3 from
          funext fun ω ↦ by rw [totalSum_def]]
        exact integrable_subsetSum_cube (Finset.Subset.refl J) hld.measurable h_int3)
  have hterm (i : ι) (hi : i ∈ J) :
      (p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) -
        ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P) =
      (∫ ω, (ζ i ω : ℝ) ∂P) -
        p * ((∫ ω, (ζ i ω : ℝ) * (totalSum J ζ ω : ℝ) ∂P) -
          (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (totalSum J ζ ω : ℝ) ∂P)) := by
    have hsub_int :
        (∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P) =
          (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) - (∫ ω, (ζ i ω : ℝ) ∂P) := by
      rw [show (fun ω ↦ (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1)) =
          fun ω ↦ (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) - (ζ i ω : ℝ) from
          funext fun ω ↦ by ring, integral_sub (hζA_int i hi) (hζ_int i hi)]
    have hV_split1 :
        (∫ ω, (totalSum J ζ ω : ℝ) ∂P) =
          (∫ ω, (leaveASum J A ζ i ω : ℝ) ∂P) + (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) := by
      rw [show (fun ω ↦ (totalSum J ζ ω : ℝ)) =
          fun ω ↦ (leaveASum J A ζ i ω : ℝ) + (subsetSum (A i) ζ ω : ℝ) from
          funext fun ω ↦ by exact_mod_cast totalSum_eq_leaveASum_add hAJ ζ hi ω,
        integral_add (hVi_int i hi) (hA_int i hi)]
    have hV_split2 :
        (∫ ω, (ζ i ω : ℝ) * (totalSum J ζ ω : ℝ) ∂P) =
          (∫ ω, (ζ i ω : ℝ) * (leaveASum J A ζ i ω : ℝ) ∂P) +
            (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) := by
      rw [show (fun ω ↦ (ζ i ω : ℝ) * (totalSum J ζ ω : ℝ)) =
          fun ω ↦ (ζ i ω : ℝ) * (leaveASum J A ζ i ω : ℝ) +
            (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) from funext fun ω ↦ by
          have h : (totalSum J ζ ω : ℝ) =
              (leaveASum J A ζ i ω : ℝ) + (subsetSum (A i) ζ ω : ℝ) := by
            exact_mod_cast totalSum_eq_leaveASum_add hAJ ζ hi ω
          rw [h]; ring, integral_add (hζVi_int i hi) (hζA_int i hi)]
    rw [hsub_int, hV_split1, hV_split2,
      indep_integral_mul_natCast (indep_ζ_leaveASum hld hi) (hld.measurable i hi)
        (measurable_leaveASum A hld.measurable i) (fun k ↦ (k : ℝ)) (fun k ↦ (k : ℝ))]; ring
  have hsum_V : (∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P) = ∫ ω, (totalSum J ζ ω : ℝ) ∂P := by
    rw [show (fun ω ↦ (totalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) from
      funext fun ω ↦ by simp [totalSum_apply], MeasureTheory.integral_finsetSum J hζ_int]
  have hsum_V2 :
      (∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) * (totalSum J ζ ω : ℝ) ∂P) =
        ∫ ω, (totalSum J ζ ω : ℝ) ^ 2 ∂P := by
    rw [show (fun ω ↦ (totalSum J ζ ω : ℝ) ^ 2) =
        fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) * (totalSum J ζ ω : ℝ) from funext fun ω ↦ by
        have hV : (totalSum J ζ ω : ℝ) = ∑ i ∈ J, (ζ i ω : ℝ) := by simp [totalSum_apply]
        rw [sq, hV, Finset.sum_mul], MeasureTheory.integral_finsetSum J hζV_int]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_V, hsum_V2]
  have hvar_eq :
      ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P =
        (∫ ω, (totalSum J ζ ω : ℝ) ^ 2 ∂P) -
          (∫ ω, (totalSum J ζ ω : ℝ) ∂P) * (∫ ω, (totalSum J ζ ω : ℝ) ∂P) := by
    rw [ProbabilityTheory.variance_eq_sub (memLp_two_totalSum hld.measurable h_int3), sq]
    simp only [Pi.mul_apply, ← sq]
  have hp_ne : p ≠ 0 := hp0.ne'
  rw [← hvar_eq, ← h_var, ← h_mean]; field_simp; ring

/-- **Corollary 3.1 (`10:cor2`, `10:ak15`)**: Uniform negative binomial approximation bound for
a sum of locally dependent Bernoulli random variables `ζ_i ∈ {0, 1}` under mean matching. -/
theorem uniform_bound_locallyDependent_bernoulli {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {A B : ι → Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hld : IsLocallyDependentFamily P J A B ζ)
    (hbern : ∀ i ∈ J, ∀ ω, ζ i ω = 0 ∨ ζ i ω = 1)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P) (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
      (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
        ∑ i ∈ J,
          ((1 + (1 - p)) * ∑ j ∈ A i, P.real {ω | ζ i ω = 1 ∧ ζ j ω = 1} +
            P.real {ω | ζ i ω = 1} * (p * ∑ j ∈ A i, P.real {ω | ζ j ω = 1} - 1)) := by
  have hAJ : ∀ i ∈ J, A i ⊆ J := fun i hi ↦ (hld.A_subset_B i hi).trans (hld.B_subset_J i hi)
  have h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P := fun i hi ↦ by
    refine (integrable_const (1 : ℝ)).mono'
      (aestronglyMeasurable_of_discrete (hld.measurable i hi) fun n ↦ (n : ℝ) ^ 3)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]; rcases hbern i hi ω with hζ | hζ <;> simp [hζ]
  have h_single (i : ι) (hi : i ∈ J) : (∫ ω, (ζ i ω : ℝ) ∂P) = P.real {ω | ζ i ω = 1} := by
    have hfun : (fun ω ↦ (ζ i ω : ℝ)) = fun ω ↦ (ζ i ⁻¹' {1}).indicator 1 ω := by
      funext ω; rcases hbern i hi ω with hζ | hζ <;> simp [hζ]
    rw [hfun, integral_indicator_one (hld.measurable i hi (measurableSet_singleton 1))]; rfl
  have h_pair (i j : ι) (hi : i ∈ J) (hj : j ∈ J) :
      (∫ ω, (ζ i ω : ℝ) * (ζ j ω : ℝ) ∂P) = P.real {ω | ζ i ω = 1 ∧ ζ j ω = 1} := by
    have hfun : (fun ω ↦ (ζ i ω : ℝ) * (ζ j ω : ℝ)) =
        fun ω ↦ (ζ i ⁻¹' {1} ∩ ζ j ⁻¹' {1}).indicator 1 ω := by
      funext ω; rcases hbern i hi ω with hi0 | hi0 <;> rcases hbern j hj ω with hj0 | hj0 <;>
        simp [hi0, hj0]
    rw [hfun, integral_indicator_one ((hld.measurable i hi (measurableSet_singleton 1)).inter
      (hld.measurable j hj (measurableSet_singleton 1)))]; rfl
  have h_fac_eq :
      localDepMeanFactor P J A ζ p =
        ∑ i ∈ J,
          ((1 + (1 - p)) * ∑ j ∈ A i, P.real {ω | ζ i ω = 1 ∧ ζ j ω = 1} +
            P.real {ω | ζ i ω = 1} * (p * ∑ j ∈ A i, P.real {ω | ζ j ω = 1} - 1)) := by
    rw [localDepMeanFactor_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hζ_int (k : ι) (hk : k ∈ J) :=
      integrable_natCast_of_cube (hld.measurable k hk) (h_int3 k hk)
    have hζζ_int (j : ι) (hj : j ∈ A i) := integrable_pair_natCast (hld.measurable i hi)
      (hld.measurable j (hAJ i hi hj)) (h_int3 i hi) (h_int3 j (hAJ i hi hj))
    have hA_expect : (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) = ∑ j ∈ A i, P.real {ω | ζ j ω = 1} := by
      rw [show (fun ω ↦ (subsetSum (A i) ζ ω : ℝ)) = fun ω ↦ ∑ j ∈ A i, (ζ j ω : ℝ) from
          funext fun ω ↦ by simp [subsetSum_apply],
        MeasureTheory.integral_finsetSum (A i) fun j hj ↦ hζ_int j (hAJ i hi hj)]
      exact Finset.sum_congr rfl fun j hj ↦ h_single j (hAJ i hi hj)
    have hζA_expect :
        (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) =
          ∑ j ∈ A i, P.real {ω | ζ i ω = 1 ∧ ζ j ω = 1} := by
      rw [show (fun ω ↦ (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ)) =
          fun ω ↦ ∑ j ∈ A i, (ζ i ω : ℝ) * (ζ j ω : ℝ) from
          funext fun ω ↦ by simp only [subsetSum_apply, Nat.cast_sum, Finset.mul_sum],
        MeasureTheory.integral_finsetSum (A i) hζζ_int]
      exact Finset.sum_congr rfl fun j hj ↦ h_pair i j hi (hAJ i hi hj)
    have hζA1_expect :
        (∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P) =
          (∑ j ∈ A i, P.real {ω | ζ i ω = 1 ∧ ζ j ω = 1}) - P.real {ω | ζ i ω = 1} := by
      have hζA_int := integrable_pair_natCast (hld.measurable i hi)
        (measurable_subsetSum fun j hj ↦ hld.measurable j (hAJ i hi hj))
        (h_int3 i hi) (integrable_subsetSum_cube (hAJ i hi) hld.measurable h_int3)
      rw [show (fun ω ↦ (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1)) =
          fun ω ↦ (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) - (ζ i ω : ℝ) from
          funext fun ω ↦ by ring,
        integral_sub hζA_int (hζ_int i hi), hζA_expect, h_single i hi]
    rw [h_single i hi, hA_expect, hζA_expect, hζA1_expect]; ring
  rw [← h_fac_eq]; exact uniform_bound_locallyDependent_mean hr hp0 hp1 hld h_int3 h_mean z hz

/-- **Remark 3.1(i)**: Whenever `N_{r,p}` (`r > 0`, `0 < p < 1`) matches a random variable `V`
in both mean (`𝔼[N_{r,p}] = μV`) and variance (`Var(N_{r,p}) = varV`), necessarily
`μV < varV`. -/
theorem mean_lt_variance_of_nb_match {r p μV varV : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (h_mean : r * (1 - p) / p = μV) (h_var : r * (1 - p) / p ^ 2 = varV) :
    μV < varV := by
  rw [← h_mean, ← h_var]
  have hnum : 0 < r * (1 - p) := mul_pos hr (sub_pos.mpr hp1)
  have hp2 : p ^ 2 < p := by nlinarith
  exact div_lt_div_of_pos_left hnum (sq_pos_of_pos hp0) hp2

end Papers.arxiv_2105_07191
end
