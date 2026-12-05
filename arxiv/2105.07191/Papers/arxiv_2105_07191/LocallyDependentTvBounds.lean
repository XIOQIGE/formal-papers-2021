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

public import Papers.arxiv_2105_07191.LocallyDependentMeanBounds

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration

/-!
# Second-Order Telescoping and Conditional Total Variation Bounds

This module formalizes the second-order telescoping decomposition (`10:m4`) and the fiberwise
conditional unit-shift total variation bounds used in the mean-and-variance-matching branch of
Theorem 3.1 (`10:th1`) of Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call
Function*.

## Main results

* `Papers.arxiv_2105_07191.second_telescope_decomp`: second-order telescoping identity (`10:m4`)
  with leave-`B_i`-out baseline `V_i^* = leaveBSum J B ζ i`.
* `Papers.arxiv_2105_07191.abs_integral_fwdDiff_add_sub_le`: bound on shifted forward-difference
  expectations by `n * (M / 2) * unitShiftTvDist (μ.map U)`.
* `Papers.arxiv_2105_07191.abs_integral_mul_sum_fwdDiff_diff_le_condTV`: fiberwise conditional
  total variation bound for summed forward differences.

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 3
  (Theorem 3.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

/-! ### Second-order telescoping decomposition (`10:m4`) -/

private lemma natCast_mul_sub_one_eq {x a : ℕ} (hxa : x ≤ a) :
    (x : ℝ) * ((a - 1 : ℕ) : ℝ) = (x : ℝ) * ((a : ℝ) - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
  · have hx0 : x = 0 := Nat.le_zero.mp hxa
    subst hx0; simp
  · rw [Nat.cast_sub ha_pos]; push_cast; ring

private lemma integral_mul_sum_fwdDiff_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X N V₁ V₂ : Ω → ℕ}
    (hXm : Measurable X) (hNm : Measurable N) (hV₁m : Measurable V₁) (hV₂m : Measurable V₂)
    (hXN_int : Integrable (fun ω ↦ (X ω : ℝ) * (N ω : ℝ)) P)
    {g : ℕ → ℝ} {M : ℝ} (hfwd : ∀ k ≥ 1, |fwdDiff g k| ≤ M)
    (hInd : ProbabilityTheory.IndepFun (fun ω ↦ (X ω : ℝ) * (N ω : ℝ)) V₂ P) :
    (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (N ω), fwdDiff g (V₁ ω + j + 1) ∂P) =
      (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (N ω),
        (fwdDiff g (V₁ ω + j + 1) - fwdDiff g (V₂ ω + 1)) ∂P) +
      (∫ ω, (X ω : ℝ) * (N ω : ℝ) ∂P) * (∫ ω, fwdDiff g (V₂ ω + 1) ∂P) := by
  have hdiff_le (n v1 v2 : ℕ) :
      |∑ j ∈ Finset.range n, (fwdDiff g (v1 + j + 1) - fwdDiff g (v2 + 1))| ≤ 2 * M * (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range n, |fwdDiff g (v1 + j + 1) - fwdDiff g (v2 + 1)| ≤
          ∑ _j ∈ Finset.range n, (2 * M) := Finset.sum_le_sum fun j _ ↦ by
            have h1 := hfwd (v1 + j + 1) (by omega)
            have h2 := hfwd (v2 + 1) (by omega)
            exact (abs_sub _ _).trans (by linarith)
      _ = 2 * M * (n : ℝ) := by simp [mul_comm]
  have hint1 : Integrable (fun ω ↦ (X ω : ℝ) * ∑ j ∈ Finset.range (N ω),
      (fwdDiff g (V₁ ω + j + 1) - fwdDiff g (V₂ ω + 1))) P := by
    refine (hXN_int.const_mul (2 * M)).mono'
      (aestronglyMeasurable_of_discrete (hXm.prodMk (hNm.prodMk (hV₁m.prodMk hV₂m)))
        fun t ↦ (t.1 : ℝ) * ∑ j ∈ Finset.range t.2.1,
          (fwdDiff g (t.2.2.1 + j + 1) - fwdDiff g (t.2.2.2 + 1)))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hdiff_le _ _ _) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hint2 : Integrable (fun ω ↦ (X ω : ℝ) * (N ω : ℝ) * fwdDiff g (V₂ ω + 1)) P := by
    refine (hXN_int.const_mul M).mono'
      (aestronglyMeasurable_of_discrete (hXm.prodMk (hNm.prodMk hV₂m))
        fun t ↦ (t.1 : ℝ) * (t.2.1 : ℝ) * fwdDiff g (t.2.2 + 1))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ (X ω : ℝ) * (N ω : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfwd (V₂ ω + 1) (Nat.succ_pos _)) hnn
  have hrem :
      (∫ ω, (X ω : ℝ) * (N ω : ℝ) * fwdDiff g (V₂ ω + 1) ∂P) =
        (∫ ω, (X ω : ℝ) * (N ω : ℝ) ∂P) * (∫ ω, fwdDiff g (V₂ ω + 1) ∂P) :=
    (hInd.comp measurable_id (Measurable.of_discrete (f := fun k : ℕ ↦ fwdDiff g (k + 1))))
      |>.integral_fun_mul_eq_mul_integral
        (aestronglyMeasurable_of_discrete (hXm.prodMk hNm) fun t ↦ (t.1 : ℝ) * (t.2 : ℝ))
        (aestronglyMeasurable_of_discrete hV₂m fun k ↦ fwdDiff g (k + 1))
  rw [← hrem, ← integral_add hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Second-order Stein operator telescoping decomposition (`10:m4`)**: Under mean and variance
matching, subtracts the leave-`B_i`-out difference `Δ g_z(V_i^* + 1)` inside each term of
`10:m2` using `sum_localDepCovCoeff_eq_zero`. -/
theorem second_telescope_decomp {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {A B : ι → Finset ι}
    {ζ : ι → Ω → ℕ} {r p z M : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z)
    (hfwd : ∀ k ≥ 1, |fwdDiff (nbSteinSol r p z) k| ≤ M)
    (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P) :
    let g := nbSteinSol r p z
    let c : ι → ℝ := fun i ↦
      p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) -
        ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P
    ∫ ω, nbSteinOp r p g (totalSum J ζ ω) ∂P =
      (p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
              fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P) +
        (1 - p) * ∑ i ∈ J,
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
              fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P) -
        ∑ i ∈ J,
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
            (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
              fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P)) +
      ∑ i ∈ J, c i *
        (∫ ω, (fwdDiff g (leaveBSum J B ζ i ω + 1) - fwdDiff g (totalSum J ζ ω + 1)) ∂P) := by
  intro g c
  have hAJ : ∀ k ∈ J, A k ⊆ J := fun k hk ↦ (hld.A_subset_B k hk).trans (hld.B_subset_J k hk)
  have hsum_c : ∑ i ∈ J, c i = 0 := sum_localDepCovCoeff_eq_zero hp0 hld h_int3 h_mean h_var
  have hV_meas := measurable_totalSum hld.measurable
  have h_zero_sub :
      (∑ i ∈ J, c i * (∫ ω, fwdDiff g (leaveBSum J B ζ i ω + 1) ∂P)) =
        ∑ i ∈ J, c i *
          (∫ ω, (fwdDiff g (leaveBSum J B ζ i ω + 1) - fwdDiff g (totalSum J ζ ω + 1)) ∂P) := by
    have hconst : (∑ i ∈ J, c i * (∫ ω, fwdDiff g (totalSum J ζ ω + 1) ∂P)) = 0 := by
      rw [← Finset.sum_mul, hsum_c, zero_mul]
    rw [← sub_zero (∑ i ∈ J, c i * _), ← hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : Integrable (fun ω ↦ fwdDiff g (leaveBSum J B ζ i ω + 1)) P :=
      Integrable.of_bound
        (aestronglyMeasurable_of_discrete (measurable_leaveBSum B hld.measurable i)
          fun n ↦ fwdDiff g (n + 1)) M
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hfwd _ (by omega))
    have hi2 : Integrable (fun ω ↦ fwdDiff g (totalSum J ζ ω + 1)) P :=
      Integrable.of_bound (aestronglyMeasurable_of_discrete hV_meas fun n ↦ fwdDiff g (n + 1)) M
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hfwd _ (by omega))
    rw [← mul_sub, integral_sub hi1 hi2]
  have hstep (i : ι) (hi : i ∈ J) :
      p * (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P) -
        (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          fwdDiff g (leaveASum J A ζ i ω + j + 1) ∂P) =
      (p * (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
              fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
          (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
            fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P) -
        (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
          (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
            fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P)) +
        c i * (∫ ω, fwdDiff g (leaveBSum J B ζ i ω + 1) ∂P) := by
    have hAm : Measurable (subsetSum (A i) ζ) :=
      measurable_subsetSum fun j hj ↦ hld.measurable j (hAJ i hi hj)
    have hVim := measurable_leaveASum A hld.measurable i
    have hVism := measurable_leaveBSum B hld.measurable i
    have hζ_int := integrable_natCast_of_cube (hld.measurable i hi) (h_int3 i hi)
    have hA_int := integrable_subsetSum_natCast (hAJ i hi) hld.measurable h_int3
    have hζA_int := integrable_pair_natCast (hld.measurable i hi) hAm (h_int3 i hi)
      (integrable_subsetSum_cube (hAJ i hi) hld.measurable h_int3)
    have hf1 := integral_mul_sum_fwdDiff_split (X := fun _ ↦ 1) (N := subsetSum (A i) ζ)
      measurable_const hAm hVim hVism (by simpa using hA_int) hfwd
      ((indep_subsetSumA_leaveBSum hld hi).comp (Measurable.of_discrete (f := fun n : ℕ ↦
        ((1 : ℕ) : ℝ) * (n : ℝ))) measurable_id)
    have hf2 := integral_mul_sum_fwdDiff_split (X := ζ i) (N := subsetSum (A i) ζ)
      (hld.measurable i hi) hAm hVim hVism hζA_int hfwd
      ((indep_prod_ζ_A_leaveBSum hld hi).comp
        (Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (q.2 : ℝ))) measurable_id)
    have hζA1_int : Integrable (fun ω ↦ (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω - 1 : ℕ) : ℝ)) P := by
      have hcongr : (fun ω ↦ (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω - 1 : ℕ) : ℝ)) =
          fun ω ↦ (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) - (ζ i ω : ℝ) := by
        funext ω; rw [natCast_mul_sub_one_eq (le_subsetSum_of_mem (hld.mem_A i hi) ζ ω)]; ring
      rw [hcongr]; exact hζA_int.sub hζ_int
    have hf3 := integral_mul_sum_fwdDiff_split (X := ζ i) (N := fun ω ↦ subsetSum (A i) ζ ω - 1)
      (hld.measurable i hi) (hAm.sub measurable_const) hVim hVism hζA1_int hfwd
      ((indep_prod_ζ_A_leaveBSum hld hi).comp
        (Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ (q.1 : ℝ) * ((q.2 - 1 : ℕ) : ℝ)))
        measurable_id)
    simp only [Nat.cast_one, one_mul] at hf1
    have h1_sub :
        (∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω - 1 : ℕ) : ℝ) ∂P) =
          ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        natCast_mul_sub_one_eq (le_subsetSum_of_mem (hld.mem_A i hi) ζ ω))
    rw [hf1, hf2, hf3, h1_sub]; dsimp only [c]; ring
  rw [integral_nbSteinOp_eq_first_telescope hr hp0 hp1 hz hld h_int3 h_mean,
    finset_sum_linear_comb, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, h_zero_sub,
    finset_sum_linear_comb]

/-! ### Fiber conditioning and unit-shift total variation telescoping -/

private lemma restrict_eq_measure_smul_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s : Set Ω} (hms : MeasurableSet s) (hs : P s ≠ 0) :
    P.restrict s = P s • ProbabilityTheory.cond P s := by
  refine Measure.ext fun t ht ↦ ?_
  rw [Measure.restrict_apply ht, smul_apply, smul_eq_mul,
    ProbabilityTheory.cond_apply hms P t, Set.inter_comm s t, ← mul_assoc,
    ENNReal.mul_inv_cancel hs (measure_ne_top P s), one_mul]

/-- Fiberwise integration bound by `condUnitShiftTvDist`. -/
theorem abs_integral_le_condUnitShiftTvDist {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {Y : Ω → α} (hYm : Measurable Y) (V : Ω → ℕ)
    {f : Ω → ℝ} (hf_int : Integrable f P) (ψ : α → ℝ)
    (hψ_int : Integrable (fun ω ↦ ψ (Y ω)) P)
    (hfiber : ∀ y : α, P {ω | Y ω = y} ≠ 0 →
      |∫ ω, f ω ∂(ProbabilityTheory.cond P {ω | Y ω = y})| ≤
        ψ y * condUnitShiftTvDistAt P V Y y) :
    |∫ ω, f ω ∂P| ≤ ∫ ω, ψ (Y ω) * condUnitShiftTvDist P V Y ω ∂P := by
  have hcdm : Measurable (condUnitShiftTvDist P V Y) := by
    rw [condUnitShiftTvDist_def]; exact Measurable.of_discrete.comp hYm
  have hg_int : Integrable (fun ω ↦ ψ (Y ω) * condUnitShiftTvDist P V Y ω) P := by
    refine (hψ_int.abs.const_mul 2).mono'
      ((Measurable.of_discrete.comp hYm).mul hcdm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (condUnitShiftTvDist_nonneg P V Y ω)]
    exact (mul_le_mul_of_nonneg_left (condUnitShiftTvDist_le_two P V Y ω) (abs_nonneg _)).trans_eq
      (by ring)
  let s : α → Set Ω := fun y ↦ {ω | Y ω = y}
  have hs_meas : ∀ y, MeasurableSet (s y) := fun y ↦ hYm (measurableSet_singleton y)
  have hs_disj : Pairwise (Function.onFun Disjoint s) := fun y₁ y₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hs_univ : (⋃ y, s y) = Set.univ :=
    Set.ext fun ω ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_iUnion.mpr ⟨Y ω, rfl⟩⟩
  have hsum_f : HasSum (fun y ↦ ∫ ω in s y, f ω ∂P) (∫ ω, f ω ∂P) := by
    have hf_on : IntegrableOn f (⋃ y, s y) P := by rw [hs_univ]; exact hf_int.integrableOn
    have h := MeasureTheory.hasSum_integral_iUnion hs_meas hs_disj hf_on
    rwa [hs_univ, setIntegral_univ] at h
  have hsum_g :
      HasSum (fun y ↦ ∫ ω in s y, ψ (Y ω) * condUnitShiftTvDist P V Y ω ∂P)
        (∫ ω, ψ (Y ω) * condUnitShiftTvDist P V Y ω ∂P) := by
    have hg_on : IntegrableOn (fun ω ↦ ψ (Y ω) * condUnitShiftTvDist P V Y ω) (⋃ y, s y) P := by
      rw [hs_univ]; exact hg_int.integrableOn
    have h := MeasureTheory.hasSum_integral_iUnion hs_meas hs_disj hg_on
    rwa [hs_univ, setIntegral_univ] at h
  have hpt_le (y : α) :
      |∫ ω in s y, f ω ∂P| ≤ ∫ ω in s y, ψ (Y ω) * condUnitShiftTvDist P V Y ω ∂P := by
    by_cases hy : P (s y) = 0
    · rw [setIntegral_measure_zero f hy, setIntegral_measure_zero _ hy, abs_zero]
    · have hcond_prob : IsProbabilityMeasure (ProbabilityTheory.cond P (s y)) :=
        ProbabilityTheory.cond_isProbabilityMeasure hy
      have hres : P.restrict (s y) = P (s y) • ProbabilityTheory.cond P (s y) :=
        restrict_eq_measure_smul_cond (hs_meas y) hy
      have hf_res :
          (∫ ω in s y, f ω ∂P) = P.real (s y) * ∫ ω, f ω ∂(ProbabilityTheory.cond P (s y)) := by
        rw [hres, integral_smul_measure, smul_eq_mul]; rfl
      have hg_res :
          (∫ ω in s y, ψ (Y ω) * condUnitShiftTvDist P V Y ω ∂P) =
            P.real (s y) * (ψ y * condUnitShiftTvDistAt P V Y y) := by
        rw [hres, integral_smul_measure, smul_eq_mul]
        have hae :
            (fun ω ↦ ψ (Y ω) * condUnitShiftTvDist P V Y ω) =ᵐ[ProbabilityTheory.cond P (s y)]
              fun _ ↦ ψ y * condUnitShiftTvDistAt P V Y y :=
          (ProbabilityTheory.ae_cond_mem (hs_meas y)).mono fun ω hω ↦ by
            have hω' : Y ω = y := hω; simp only [condUnitShiftTvDist_apply, hω']
        rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
      rw [hf_res, hg_res, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hfiber y hy) measureReal_nonneg
  have hs_abs : Summable (fun y ↦ ‖∫ ω in s y, f ω ∂P‖) :=
    hsum_g.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun y ↦ by
      rw [Real.norm_eq_abs]; exact hpt_le y
  calc |∫ ω, f ω ∂P| = ‖∑' y, ∫ ω in s y, f ω ∂P‖ := by rw [← Real.norm_eq_abs, hsum_f.tsum_eq]
    _ ≤ ∑' y, ‖∫ ω in s y, f ω ∂P‖ := norm_tsum_le_tsum_norm hs_abs
    _ ≤ ∑' y, ∫ ω in s y, ψ (Y ω) * condUnitShiftTvDist P V Y ω ∂P :=
      hs_abs.tsum_le_tsum (fun y ↦ by rw [Real.norm_eq_abs]; exact hpt_le y) hsum_g.summable
    _ = ∫ ω, ψ (Y ω) * condUnitShiftTvDist P V Y ω ∂P := hsum_g.tsum_eq

private lemma abs_integral_fwdDiff_succ_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → ℕ} (hUm : Measurable U)
    {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_nonpos : ∀ k, fwdDiff g k ≤ 0) (hg_abs : ∀ k ≥ 1, |fwdDiff g k| ≤ M) (m : ℕ) :
    |∫ ω, (fwdDiff g (U ω + m + 2) - fwdDiff g (U ω + m + 1)) ∂μ| ≤
      (M / 2) * ProbabilityTheory.unitShiftTvDist (μ.map U) := by
  let h : ℕ → ℝ := fun k ↦ fwdDiff g (k + m + 1)
  have htv := ProbabilityTheory.abs_integral_sub_succ_le_half_unitShiftTvDist (μ.map U)
    (a := -M) (b := 0) (neg_nonpos.mpr hM)
    fun k ↦ ⟨(abs_le.mp (hg_abs (k + m + 1) (by omega))).1, hg_nonpos _⟩
  have hm1 : (∫ k, h (k + 1) ∂(μ.map U)) = ∫ ω, fwdDiff g (U ω + m + 2) ∂μ := by
    rw [integral_map hUm.aemeasurable (Measurable.aestronglyMeasurable measurable_from_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only [h]; congr 1; omega)
  have hm0 : (∫ k, h k ∂(μ.map U)) = ∫ ω, fwdDiff g (U ω + m + 1) ∂μ :=
    integral_map hUm.aemeasurable (Measurable.aestronglyMeasurable measurable_from_top)
  have hi (s : ℕ) (hs : 1 ≤ s) : Integrable (fun ω ↦ fwdDiff g (U ω + m + s)) μ :=
    Integrable.of_bound (aestronglyMeasurable_of_discrete hUm fun k ↦ fwdDiff g (k + m + s)) M
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hg_abs (U ω + m + s) (by omega))
  rw [show (0 - (-M)) / 2 = M / 2 by ring, hm1, hm0,
    ← integral_sub (hi 2 (by omega)) (hi 1 (by omega))] at htv
  exact htv

/-- Shift-difference bound by `n * (M / 2) * unitShiftTvDist (μ.map U)`. -/
theorem abs_integral_fwdDiff_add_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → ℕ} (hUm : Measurable U)
    {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_nonpos : ∀ k, fwdDiff g k ≤ 0) (hg_abs : ∀ k ≥ 1, |fwdDiff g k| ≤ M) (n : ℕ) :
    |∫ ω, (fwdDiff g (U ω + n + 1) - fwdDiff g (U ω + 1)) ∂μ| ≤
      (n : ℝ) * ((M / 2) * ProbabilityTheory.unitShiftTvDist (μ.map U)) := by
  have hi (l : ℕ) :
      Integrable (fun ω ↦ fwdDiff g (U ω + l + 2) - fwdDiff g (U ω + l + 1)) μ :=
    Integrable.of_bound
      (aestronglyMeasurable_of_discrete hUm fun k ↦ fwdDiff g (k + l + 2) - fwdDiff g (k + l + 1))
      (2 * M) (Filter.Eventually.of_forall fun ω ↦ by
        have h1 := hg_abs (U ω + l + 2) (by omega)
        have h2 := hg_abs (U ω + l + 1) (by omega)
        rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith))
  have hfun :
      (fun ω ↦ fwdDiff g (U ω + n + 1) - fwdDiff g (U ω + 1)) =
        fun ω ↦ ∑ l ∈ Finset.range n, (fwdDiff g (U ω + l + 2) - fwdDiff g (U ω + l + 1)) := by
    funext ω; rw [← Finset.sum_range_sub (fun l ↦ fwdDiff g (U ω + l + 1)) n]
    exact Finset.sum_congr rfl fun l _ ↦ by congr 2
  rw [hfun, MeasureTheory.integral_finsetSum (Finset.range n) fun l _ ↦ hi l]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l ∈ Finset.range n, |∫ ω, (fwdDiff g (U ω + l + 2) - fwdDiff g (U ω + l + 1)) ∂μ| ≤
        ∑ _l ∈ Finset.range n, ((M / 2) * ProbabilityTheory.unitShiftTvDist (μ.map U)) :=
          Finset.sum_le_sum fun l _ ↦ abs_integral_fwdDiff_succ_sub_le μ hUm hM hg_nonpos hg_abs l
    _ = (n : ℝ) * ((M / 2) * ProbabilityTheory.unitShiftTvDist (μ.map U)) := by simp

private lemma two_mul_sum_range_add (d a : ℕ) :
    2 * (∑ j ∈ Finset.range a, ((d + j : ℕ) : ℝ)) = (a : ℝ) * (2 * (d : ℝ) + (a : ℝ) - 1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma abs_integral_sum_fwdDiff_diff_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → ℕ} (hUm : Measurable U)
    {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_nonpos : ∀ k, fwdDiff g k ≤ 0) (hg_abs : ∀ k ≥ 1, |fwdDiff g k| ≤ M)
    {a b : ℕ} (hab : a ≤ b) :
    |∫ ω, ∑ j ∈ Finset.range a,
        (fwdDiff g (U ω + (b - a) + j + 1) - fwdDiff g (U ω + 1)) ∂μ| ≤
      M * ((a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1)) *
        ProbabilityTheory.unitShiftTvDist (μ.map U) := by
  have hi (j : ℕ) :
      Integrable (fun ω ↦ fwdDiff g (U ω + (b - a) + j + 1) - fwdDiff g (U ω + 1)) μ :=
    Integrable.of_bound
      (aestronglyMeasurable_of_discrete hUm fun k ↦
        fwdDiff g (k + (b - a) + j + 1) - fwdDiff g (k + 1)) (2 * M)
      (Filter.Eventually.of_forall fun ω ↦ by
        have h1 := hg_abs (U ω + (b - a) + j + 1) (by omega)
        have h2 := hg_abs (U ω + 1) (by omega)
        rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith))
  rw [MeasureTheory.integral_finsetSum (Finset.range a) fun j _ ↦ hi j]
  have hsum_eq : (∑ j ∈ Finset.range a, ((b - a + j : ℕ) : ℝ)) =
      ((a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1)) / 2 := by
    have h := two_mul_sum_range_add (b - a) a; rw [Nat.cast_sub hab] at h; linarith
  have hquad_nn : 0 ≤ (a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1) := by
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
    · simp
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      nlinarith
  have htv_nn : 0 ≤ ProbabilityTheory.unitShiftTvDist (μ.map U) :=
    ProbabilityTheory.unitShiftTvDist_nonneg _
  calc |∑ j ∈ Finset.range a, ∫ ω, (fwdDiff g (U ω + (b - a) + j + 1) - fwdDiff g (U ω + 1)) ∂μ| ≤
      ∑ j ∈ Finset.range a, |∫ ω, (fwdDiff g (U ω + (b - a) + j + 1) - fwdDiff g (U ω + 1)) ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range a,
          ((b - a + j : ℕ) : ℝ) * ((M / 2) * ProbabilityTheory.unitShiftTvDist (μ.map U)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcongr : (fun ω ↦ fwdDiff g (U ω + (b - a) + j + 1) - fwdDiff g (U ω + 1)) =
            fun ω ↦ fwdDiff g (U ω + (b - a + j) + 1) - fwdDiff g (U ω + 1) :=
          funext fun ω ↦ by rw [Nat.add_assoc (U ω) (b - a) j]
        rw [hcongr]; exact abs_integral_fwdDiff_add_sub_le μ hUm hM hg_nonpos hg_abs (b - a + j)
    _ = ((a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1) / 4) *
          (M * ProbabilityTheory.unitShiftTvDist (μ.map U)) := by
        rw [← Finset.sum_mul, hsum_eq]; ring
    _ ≤ M * ((a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1)) *
          ProbabilityTheory.unitShiftTvDist (μ.map U) := by
        have hle := mul_le_mul_of_nonneg_right
          (by linarith : ((a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1)) / 4 ≤
            (a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1)) (mul_nonneg hM htv_nn)
        linarith

private lemma nonempty_of_measure_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} (hs : P s ≠ 0) : s.Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  exact hs (by rw [hempty, measure_empty])

/-- Fiberwise conditional total variation bound for summed second-order forward differences. -/
theorem abs_integral_mul_sum_fwdDiff_diff_le_condTV {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {Y : Ω → α} (hYm : Measurable Y) {U V V' : Ω → ℕ}
    (hUm : Measurable U) (hV'm : Measurable V') (w a b : α → ℕ) (k : ℕ) (hk : k = 0 ∨ k = 1)
    (hw_le : ∀ ω, k = 1 → w (Y ω) ≤ a (Y ω)) (hab : ∀ ω, a (Y ω) ≤ b (Y ω))
    (hV_add : ∀ ω, V ω = U ω + b (Y ω)) (hV'_add : ∀ ω, V' ω = U ω + (b (Y ω) - a (Y ω)))
    (hWA_int : Integrable (fun ω ↦ (w (Y ω) : ℝ) * (a (Y ω) : ℝ)) P)
    (hψ_int : Integrable (fun ω ↦ (w (Y ω) : ℝ) * ((a (Y ω) : ℝ) - k) *
      (2 * (b (Y ω) : ℝ) - (a (Y ω) : ℝ) - 1 - k)) P)
    {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_nonpos : ∀ m, fwdDiff g m ≤ 0) (hg_abs : ∀ m ≥ 1, |fwdDiff g m| ≤ M) :
    |∫ ω, (w (Y ω) : ℝ) * ∑ j ∈ Finset.range (a (Y ω) - k),
        (fwdDiff g (V' ω + j + 1) - fwdDiff g (U ω + 1)) ∂P| ≤
      M * ∫ ω, (w (Y ω) : ℝ) * ((a (Y ω) : ℝ) - k) *
        (2 * (b (Y ω) : ℝ) - (a (Y ω) : ℝ) - 1 - k) * condUnitShiftTvDist P V Y ω ∂P := by
  have hdiff_le (n v1 v2 : ℕ) :
      |∑ j ∈ Finset.range n, (fwdDiff g (v1 + j + 1) - fwdDiff g (v2 + 1))| ≤ 2 * M * (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range n, |fwdDiff g (v1 + j + 1) - fwdDiff g (v2 + 1)| ≤
          ∑ _j ∈ Finset.range n, (2 * M) := Finset.sum_le_sum fun j _ ↦ by
            have h1 := hg_abs (v1 + j + 1) (by omega)
            have h2 := hg_abs (v2 + 1) (by omega)
            exact (abs_sub _ _).trans (by linarith)
      _ = 2 * M * (n : ℝ) := by simp [mul_comm]
  have hf_int : Integrable (fun ω ↦ (w (Y ω) : ℝ) * ∑ j ∈ Finset.range (a (Y ω) - k),
      (fwdDiff g (V' ω + j + 1) - fwdDiff g (U ω + 1))) P := by
    refine (hWA_int.const_mul (2 * M)).mono'
      (aestronglyMeasurable_of_discrete (hYm.prodMk (hV'm.prodMk hUm))
        fun t ↦ (w t.1 : ℝ) * ∑ j ∈ Finset.range (a t.1 - k),
          (fwdDiff g (t.2.1 + j + 1) - fwdDiff g (t.2.2 + 1)))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle_sub : ((a (Y ω) - k : ℕ) : ℝ) ≤ (a (Y ω) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    calc (w (Y ω) : ℝ) * |∑ j ∈ Finset.range (a (Y ω) - k), _| ≤
          (w (Y ω) : ℝ) * (2 * M * ((a (Y ω) - k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdiff_le _ _ _) (Nat.cast_nonneg _)
      _ ≤ (w (Y ω) : ℝ) * (2 * M * (a (Y ω) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_sub (by positivity))
            (Nat.cast_nonneg _)
      _ = 2 * M * ((w (Y ω) : ℝ) * (a (Y ω) : ℝ)) := by ring
  let ψ : α → ℝ :=
    fun y ↦ M * ((w y : ℝ) * ((a y : ℝ) - k) * (2 * (b y : ℝ) - (a y : ℝ) - 1 - k))
  have hfib := abs_integral_le_condUnitShiftTvDist hYm V hf_int ψ (hψ_int.const_mul M) fun y hy ↦ by
    obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hy
    have hYy₀ : Y ω₀ = y := hω₀
    have hy_ab : a y ≤ b y := by simpa [hYy₀] using hab ω₀
    let μy := ProbabilityTheory.cond P {ω | Y ω = y}
    have hμy_prob : IsProbabilityMeasure μy := ProbabilityTheory.cond_isProbabilityMeasure hy
    have hae :
        (fun ω ↦ (w (Y ω) : ℝ) * ∑ j ∈ Finset.range (a (Y ω) - k),
            (fwdDiff g (V' ω + j + 1) - fwdDiff g (U ω + 1))) =ᵐ[μy]
          fun ω ↦ (w y : ℝ) * ∑ j ∈ Finset.range (a y - k),
            (fwdDiff g (U ω + (b y - a y) + j + 1) - fwdDiff g (U ω + 1)) :=
      (ProbabilityTheory.ae_cond_mem (hYm (measurableSet_singleton y))).mono fun ω hω ↦ by
        have hYω : Y ω = y := hω; dsimp only; rw [hV'_add ω, hYω]
    rw [integral_congr_ae hae, integral_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have htv_eq := condUnitShiftTvDistAt_eq_of_fiber_add P hUm hYm (V := V) (x := y) (c := b y)
      fun ω' hω' ↦ by rw [hV_add ω', hω']
    rcases hk with rfl | rfl
    · have hbound := abs_integral_sum_fwdDiff_diff_le μy hUm hM hg_nonpos hg_abs hy_ab
      rw [htv_eq] at hbound; simp only [Nat.sub_zero]
      exact (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans_eq
        (by dsimp only [ψ]; simp; ring)
    · have hy_wa : w y ≤ a y := by simpa [hYy₀] using hw_le ω₀ rfl
      by_cases ha1 : a y ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with ha0 | ha1'
        · have hx0 : w y = 0 := Nat.le_zero.mp (ha0 ▸ hy_wa); simp [hx0, ha0, ψ]
        · simp [ha1', ψ]
      · have hsub_le : a y - 1 ≤ b y - 1 := by omega
        have hsub_eq : b y - 1 - (a y - 1) = b y - a y := by omega
        have hbound := abs_integral_sum_fwdDiff_diff_le μy hUm hM hg_nonpos hg_abs hsub_le
        have hcast_a : ((a y - 1 : ℕ) : ℝ) = (a y : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcast_b : ((b y - 1 : ℕ) : ℝ) = (b y : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub_eq, htv_eq, hcast_a, hcast_b] at hbound
        exact (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans_eq
          (by dsimp only [ψ]; push_cast; ring)
  rw [← integral_const_mul]
  refine hfib.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only [ψ]; ring

end Papers.arxiv_2105_07191
end
