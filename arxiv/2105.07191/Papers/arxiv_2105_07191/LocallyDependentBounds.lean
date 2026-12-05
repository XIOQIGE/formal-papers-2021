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

public import Papers.arxiv_2105_07191.LocallyDependentTvBounds

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Mean-and-Variance-Matching Locally Dependent Bounds and Witnesses

This module completes Theorem 3.1 (`10:th1`) of Amit N. Kumar, *Bounds on Negative Binomial
Approximation to Call Function*, establishing the unconditional second-order uniform and
non-uniform bounds under mean and variance matching together with concrete joint non-vacuity
witnesses for Theorem 3.1 and Corollary 3.1.

## Main results

* `Papers.arxiv_2105_07191.uniform_bound_locallyDependent_mean_var` and
  `Papers.arxiv_2105_07191.nonuniform_bound_locallyDependent_mean_var`: unconditional uniform
  and non-uniform bounds under mean and variance matching (Theorem 3.1, second branch).
* `Papers.arxiv_2105_07191.uniform_bound_locallyDependent_mean_var_nonvacuous` and
  `Papers.arxiv_2105_07191.uniform_bound_locallyDependent_bernoulli_nonvacuous`: concrete
  non-vacuity witnesses on product spaces of fair Bernoulli coordinates.

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

/-! ### Integrability helpers for quadratic neighborhood factors -/

private lemma integrable_AB_quad {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J s t : Finset ι} (hsJ : s ⊆ J) (htJ : t ⊆ J)
    {ζ : ι → Ω → ℕ} (hζm : ∀ i ∈ J, Measurable (ζ i))
    (hζ3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (subsetSum s ζ ω : ℝ) *
      (2 * (subsetSum t ζ ω : ℝ) - (subsetSum s ζ ω : ℝ) - 1)) P := by
  have hA := integrable_subsetSum_natCast hsJ hζm hζ3
  have hA2 := integrable_natCast_sq_of_cube (measurable_subsetSum fun j hj ↦ hζm j (hsJ hj))
    (integrable_subsetSum_cube hsJ hζm hζ3)
  have hAB := integrable_pair_natCast (measurable_subsetSum fun j hj ↦ hζm j (hsJ hj))
    (measurable_subsetSum fun j hj ↦ hζm j (htJ hj))
    (integrable_subsetSum_cube hsJ hζm hζ3) (integrable_subsetSum_cube htJ hζm hζ3)
  rw [show (fun ω ↦ (subsetSum s ζ ω : ℝ) *
      (2 * (subsetSum t ζ ω : ℝ) - (subsetSum s ζ ω : ℝ) - 1)) =
      fun ω ↦ 2 * ((subsetSum s ζ ω : ℝ) * (subsetSum t ζ ω : ℝ)) -
        (subsetSum s ζ ω : ℝ) ^ 2 - (subsetSum s ζ ω : ℝ) from funext fun ω ↦ by ring]
  exact ((hAB.const_mul 2).sub hA2).sub hA

private lemma integrable_ζAB_quad_and_cube {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J s t : Finset ι} (hsJ : s ⊆ J) (htJ : t ⊆ J)
    {ζ : ι → Ω → ℕ} (hζm : ∀ i ∈ J, Measurable (ζ i))
    (hζ3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P) {i : ι} (hi : i ∈ J) (k : ℕ) :
    Integrable (fun ω ↦ (ζ i ω : ℝ) * ((subsetSum s ζ ω : ℝ) - k) *
      (2 * (subsetSum t ζ ω : ℝ) - (subsetSum s ζ ω : ℝ) - 1 - k)) P := by
  have hsm : Measurable (subsetSum s ζ) := measurable_subsetSum fun j hj ↦ hζm j (hsJ hj)
  have htm : Measurable (subsetSum t ζ) := measurable_subsetSum fun j hj ↦ hζm j (htJ hj)
  have hs3 := integrable_subsetSum_cube hsJ hζm hζ3
  have ht3 := integrable_subsetSum_cube htJ hζm hζ3
  have hζ := integrable_natCast_of_cube (hζm i hi) (hζ3 i hi)
  have hζA := integrable_pair_natCast (hζm i hi) hsm (hζ3 i hi) hs3
  have hζB := integrable_pair_natCast (hζm i hi) htm (hζ3 i hi) ht3
  have hζA2 := integrable_triple_natCast (hζm i hi) hsm hsm (hζ3 i hi) hs3 hs3
  have hζAB := integrable_triple_natCast (hζm i hi) hsm htm (hζ3 i hi) hs3 ht3
  rw [show (fun ω ↦ (ζ i ω : ℝ) * ((subsetSum s ζ ω : ℝ) - k) *
      (2 * (subsetSum t ζ ω : ℝ) - (subsetSum s ζ ω : ℝ) - 1 - k)) =
      fun ω ↦ 2 * ((ζ i ω : ℝ) * (subsetSum s ζ ω : ℝ) * (subsetSum t ζ ω : ℝ)) -
        (ζ i ω : ℝ) * (subsetSum s ζ ω : ℝ) * (subsetSum s ζ ω : ℝ) -
        (2 * (k : ℝ)) * ((ζ i ω : ℝ) * (subsetSum t ζ ω : ℝ)) -
        (1 : ℝ) * ((ζ i ω : ℝ) * (subsetSum s ζ ω : ℝ)) +
        ((k : ℝ) * ((k : ℝ) + 1)) * (ζ i ω : ℝ) from funext fun ω ↦ by ring]
  exact ((((hζAB.const_mul 2).sub hζA2).sub (hζB.const_mul (2 * (k : ℝ)))).sub
    (hζA.const_mul 1)).add (hζ.const_mul ((k : ℝ) * ((k : ℝ) + 1)))

/-! ### Unconditional second-order bounds (Theorem 3.1, mean and variance matching) -/

private lemma abs_integral_nbSteinOp_le_meanVar_of_fwdDiff_bound {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {A B : ι → Finset ι} {ζ : ι → Ω → ℕ} {r p z M : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z) (hM : 0 ≤ M)
    (hfwd : ∀ k ≥ 1, |fwdDiff (nbSteinSol r p z) k| ≤ M)
    (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
      M * localDepMeanVarFactor P J A B ζ p := by
  let g := nbSteinSol r p z
  have hg_nonpos : ∀ k, fwdDiff g k ≤ 0 := fwdDiff_nbSteinSol_nonpos hr hp0 hp1 hz
  have hAJ : ∀ i ∈ J, A i ⊆ J := fun i hi ↦ (hld.A_subset_B i hi).trans (hld.B_subset_J i hi)
  have hV_meas := measurable_totalSum hld.measurable
  have h_decomp := second_telescope_decomp hr hp0 hp1 hz hfwd hld h_int3 h_mean h_var
  dsimp only at h_decomp
  have hV_rel (i : ι) (hi : i ∈ J) (ω : Ω) :
      leaveASum J A ζ i ω = leaveBSum J B ζ i ω + (subsetSum (B i) ζ ω - subsetSum (A i) ζ ω) := by
    have h1 := totalSum_eq_leaveASum_add hAJ ζ hi ω
    have h2 := totalSum_eq_leaveBSum_add hld.B_subset_J ζ hi ω
    have hab := subsetSum_le_subsetSum (hld.A_subset_B i hi) ζ ω; omega
  have hAm (i : ι) (hi : i ∈ J) : Measurable (subsetSum (A i) ζ) :=
    measurable_subsetSum fun j hj ↦ hld.measurable j (hAJ i hi hj)
  have hBm (i : ι) (hi : i ∈ J) : Measurable (subsetSum (B i) ζ) :=
    measurable_subsetSum fun j hj ↦ hld.measurable j (hld.B_subset_J i hi hj)
  have hVim (i : ι) := measurable_leaveASum A hld.measurable i
  have hVism (i : ι) := measurable_leaveBSum B hld.measurable i
  have hS1 :
      |p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
              fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P)| ≤
        M * (p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
          (∫ ω, (subsetSum (A i) ζ ω : ℝ) *
            (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
            condUnitShiftTvDist P (totalSum J ζ)
              (fun ω' ↦ (subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P)) := by
    rw [abs_mul, abs_of_nonneg hp0.le, ← mul_assoc, mul_comm M p, mul_assoc p M, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)) hp0.le
    have hEζ_nn : 0 ≤ ∫ ω, (ζ i ω : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hEζ_nn, ← mul_assoc, mul_comm M, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hEζ_nn
    simpa using abs_integral_mul_sum_fwdDiff_diff_le_condTV
      ((hAm i hi).prodMk (hBm i hi)) (hVism i) (hVim i)
      (fun _ ↦ 1) Prod.fst Prod.snd 0 (Or.inl rfl) (fun _ h ↦ by contradiction)
      (fun ω ↦ subsetSum_le_subsetSum (hld.A_subset_B i hi) ζ ω)
      (fun ω ↦ totalSum_eq_leaveBSum_add hld.B_subset_J ζ hi ω) (hV_rel i hi)
      (by simpa using integrable_subsetSum_natCast (hAJ i hi) hld.measurable h_int3)
      (by simpa using integrable_AB_quad (hAJ i hi) (hld.B_subset_J i hi) hld.measurable h_int3)
      hM hg_nonpos hfwd
  have hS2 :
      |(1 - p) * ∑ i ∈ J,
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω),
            (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
              fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P)| ≤
        M * ((1 - p) * ∑ i ∈ J,
          (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) *
            (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
            condUnitShiftTvDist P (totalSum J ζ)
              (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P)) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1.le),
      ← mul_assoc, mul_comm M (1 - p), mul_assoc (1 - p) M, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)) (sub_nonneg.mpr hp1.le)
    have hζA_int := integrable_pair_natCast (hld.measurable i hi) (hAm i hi) (h_int3 i hi)
      (integrable_subsetSum_cube (hAJ i hi) hld.measurable h_int3)
    simpa using abs_integral_mul_sum_fwdDiff_diff_le_condTV
      ((hld.measurable i hi).prodMk ((hAm i hi).prodMk (hBm i hi))) (hVism i) (hVim i)
      Prod.fst (fun q ↦ q.2.1) (fun q ↦ q.2.2) 0 (Or.inl rfl) (fun _ h ↦ by contradiction)
      (fun ω ↦ subsetSum_le_subsetSum (hld.A_subset_B i hi) ζ ω)
      (fun ω ↦ totalSum_eq_leaveBSum_add hld.B_subset_J ζ hi ω) (hV_rel i hi) hζA_int
      (by simpa using
            (integrable_ζAB_quad_and_cube (hAJ i hi) (hld.B_subset_J i hi)
              hld.measurable h_int3 hi 0))
      hM hg_nonpos hfwd
  have hS3 :
      |∑ i ∈ J,
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (subsetSum (A i) ζ ω - 1),
            (fwdDiff g (leaveASum J A ζ i ω + j + 1) -
              fwdDiff g (leaveBSum J B ζ i ω + 1)) ∂P)| ≤
        M * ∑ i ∈ J,
          (∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) *
            (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 2) *
            condUnitShiftTvDist P (totalSum J ζ)
              (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hζA_int := integrable_pair_natCast (hld.measurable i hi) (hAm i hi) (h_int3 i hi)
      (integrable_subsetSum_cube (hAJ i hi) hld.measurable h_int3)
    simpa [sub_sub, add_assoc, one_add_one_eq_two] using
      abs_integral_mul_sum_fwdDiff_diff_le_condTV
      ((hld.measurable i hi).prodMk ((hAm i hi).prodMk (hBm i hi))) (hVism i) (hVim i)
      Prod.fst (fun q ↦ q.2.1) (fun q ↦ q.2.2) 1 (Or.inr rfl)
      (fun ω _ ↦ le_subsetSum_of_mem (hld.mem_A i hi) ζ ω)
      (fun ω ↦ subsetSum_le_subsetSum (hld.A_subset_B i hi) ζ ω)
      (fun ω ↦ totalSum_eq_leaveBSum_add hld.B_subset_J ζ hi ω) (hV_rel i hi) hζA_int
      (by simpa [sub_sub, one_add_one_eq_two] using
            (integrable_ζAB_quad_and_cube (hAJ i hi) (hld.B_subset_J i hi)
              hld.measurable h_int3 hi 1))
      hM hg_nonpos hfwd
  let c : ι → ℝ := fun i ↦
    p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
      (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) -
      ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P
  have hS4 :
      |∑ i ∈ J, c i *
          (∫ ω, (fwdDiff g (leaveBSum J B ζ i ω + 1) - fwdDiff g (totalSum J ζ ω + 1)) ∂P)| ≤
        M * ∑ i ∈ J, |c i| *
          (∫ ω, (subsetSum (B i) ζ ω : ℝ) *
            condUnitShiftTvDist P (totalSum J ζ) (subsetSum (B i) ζ) ω ∂P) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, ← mul_assoc, mul_comm M (|c i|), mul_assoc (|c i|) M]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hf_int : Integrable (fun ω ↦
        fwdDiff g (leaveBSum J B ζ i ω + 1) - fwdDiff g (totalSum J ζ ω + 1)) P :=
      Integrable.of_bound
        (aestronglyMeasurable_of_discrete ((hVism i).prodMk hV_meas)
          fun t ↦ fwdDiff g (t.1 + 1) - fwdDiff g (t.2 + 1)) (2 * M)
        (Filter.Eventually.of_forall fun ω ↦ by
          have h1 := hfwd (leaveBSum J B ζ i ω + 1) (by omega)
          have h2 := hfwd (totalSum J ζ ω + 1) (by omega)
          rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith))
    let ψ : ℕ → ℝ := fun b ↦ M * (b : ℝ)
    have hψ_int : Integrable (fun ω ↦ ψ (subsetSum (B i) ζ ω)) P :=
      (integrable_subsetSum_natCast (hld.B_subset_J i hi) hld.measurable h_int3).const_mul M
    have hfib := abs_integral_le_condUnitShiftTvDist (hBm i hi) (totalSum J ζ) hf_int ψ hψ_int
      fun b hb ↦ by
        let μb := ProbabilityTheory.cond P {ω | subsetSum (B i) ζ ω = b}
        have hμb_prob : IsProbabilityMeasure μb := ProbabilityTheory.cond_isProbabilityMeasure hb
        have hae :
            (fun ω ↦ fwdDiff g (leaveBSum J B ζ i ω + 1) - fwdDiff g (totalSum J ζ ω + 1)) =ᵐ[μb]
              fun ω ↦ -(fwdDiff g (leaveBSum J B ζ i ω + b + 1) -
                fwdDiff g (leaveBSum J B ζ i ω + 1)) :=
          (ProbabilityTheory.ae_cond_mem ((hBm i hi) (measurableSet_singleton b))).mono
            fun ω hω ↦ by
              have hω' : subsetSum (B i) ζ ω = b := hω; dsimp only
              rw [totalSum_eq_leaveBSum_add hld.B_subset_J ζ hi ω, hω']; ring
        rw [integral_congr_ae hae, integral_neg, abs_neg]
        have hbound := abs_integral_fwdDiff_add_sub_le μb (hVism i) hM hg_nonpos hfwd b
        have htv_eq := condUnitShiftTvDistAt_eq_of_fiber_add P (hVism i) (hBm i hi)
          (V := totalSum J ζ) (x := b) (c := b) fun ω' hω' ↦ by
            have h' : subsetSum (B i) ζ ω' = b := hω'
            rw [totalSum_eq_leaveBSum_add hld.B_subset_J ζ hi ω', h']
        rw [htv_eq] at hbound
        have h1 : ((M / 2) * (b : ℝ)) * condUnitShiftTvDistAt P (totalSum J ζ)
            (subsetSum (B i) ζ) b ≤
            M * (b : ℝ) * condUnitShiftTvDistAt P (totalSum J ζ) (subsetSum (B i) ζ) b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (Nat.cast_nonneg b)) (condUnitShiftTvDistAt_nonneg _ _ _ _)
        linarith
    rw [← integral_const_mul]
    exact hfib.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [ψ]; ring))
  rw [h_decomp, localDepMeanVarFactor_def]
  dsimp only
  dsimp only [g] at hS1 hS2 hS3
  dsimp only [g, c] at hS4
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  exact (add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4).trans_eq (by ring)

/-- **Theorem 3.1 (1), mean and variance matching**: Unconditional uniform upper bound on
`|𝔼[𝒜 g_z(V)]|` with `localDepMeanVarFactor` for all `z ≥ 0`. -/
theorem uniform_bound_locallyDependent_mean_var {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {A B : ι → Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P)
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
      (2 * Real.rpow p (-(r + 1)) - p⁻¹) * localDepMeanVarFactor P J A B ζ p := by
  have hM : 0 ≤ 2 * Real.rpow p (-(r + 1)) - p⁻¹ := by
    have hpinv_le : p⁻¹ ≤ Real.rpow p (-(r + 1)) := by
      rw [← Real.rpow_neg_one p]; exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
    linarith [inv_pos.mpr hp0]
  exact abs_integral_nbSteinOp_le_meanVar_of_fwdDiff_bound hr hp0 hp1 hz hM
    (fun k _ ↦ abs_fwdDiff_nbSteinSol_le hr hp0 hp1 hz k) hld h_int3 h_mean h_var

/-- **Theorem 3.1 (2), mean and variance matching**: Unconditional non-uniform upper bound on
`|𝔼[𝒜 g_z(V)]|` with `localDepMeanVarFactor` for all `z > 1`. -/
theorem nonuniform_bound_locallyDependent_mean_var {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {A B : ι → Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hld : IsLocallyDependentFamily P J A B ζ)
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P)
    (z : ℝ) (hz : 1 < z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
      nbNonuniformFactor r p z * localDepMeanVarFactor P J A B ζ p := by
  have hM : 0 ≤ nbNonuniformFactor r p z :=
    (abs_nonneg _).trans (abs_fwdDiff_nbSteinSol_le_nonuniformFactor hr hp0 hp1 hz le_rfl)
  exact abs_integral_nbSteinOp_le_meanVar_of_fwdDiff_bound hr hp0 hp1 (by linarith) hM
    (fun k hk ↦ abs_fwdDiff_nbSteinSol_le_nonuniformFactor hr hp0 hp1 hz hk)
    hld h_int3 h_mean h_var

/-! ### Non-vacuity witnesses on product spaces of fair Bernoulli coordinates -/

private def fairBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private lemma isProbabilityMeasure_fairBool : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_fairBool (φ : Bool → ℝ) :
    ∫ b, φ b ∂fairBoolMeasure = (1 / 2 : ℝ) * φ false + (1 / 2 : ℝ) * φ true := by
  have hi_f : Integrable φ ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false) :=
    Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hi_t : Integrable φ ((2 : ℝ≥0∞)⁻¹ • Measure.dirac true) :=
    Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  rw [fairBoolMeasure, integral_add_measure hi_f hi_t, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma integral_eval_pi_fairBool {m : ℕ} (k : Fin m) (φ : Bool → ℝ) :
    (∫ ω, φ (ω k) ∂(Measure.pi fun _ : Fin m ↦ fairBoolMeasure)) =
      (1 / 2 : ℝ) * φ false + (1 / 2 : ℝ) * φ true := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ fairBoolMeasure) k
  calc (∫ ω, φ (ω k) ∂(Measure.pi fun _ : Fin m ↦ fairBoolMeasure)) =
        ∫ b, φ b ∂((Measure.pi fun _ : Fin m ↦ fairBoolMeasure).map (Function.eval k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm
    _ = ∫ b, φ b ∂fairBoolMeasure := by rw [hmp.map_eq]
    _ = (1 / 2 : ℝ) * φ false + (1 / 2 : ℝ) * φ true := integral_fairBool φ

private def witnessCoordSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.biUnion fun j ↦ {j.castSucc, j.succ}

private def finPairNbhd (n d : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d

private lemma mem_witnessCoordSet_left {n : ℕ} (j : Fin n) {S : Finset (Fin n)} (hj : j ∈ S) :
    j.castSucc ∈ witnessCoordSet S :=
  Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩

private lemma mem_witnessCoordSet_right {n : ℕ} (j : Fin n) {S : Finset (Fin n)} (hj : j ∈ S) :
    j.succ ∈ witnessCoordSet S :=
  Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private lemma isLocallyDependentFamily_fin_pair (n : ℕ) (f : Fin n → Bool → Bool → ℕ) :
    let P : Measure (Fin (n + 1) → Bool) := Measure.pi fun _ : Fin (n + 1) ↦ fairBoolMeasure
    let ζ : Fin n → (Fin (n + 1) → Bool) → ℕ := fun i ω ↦ f i (ω i.castSucc) (ω i.succ)
    IsProbabilityMeasure P ∧
      IsLocallyDependentFamily P Finset.univ (finPairNbhd n 1) (finPairNbhd n 2) ζ := by
  intro P ζ
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hind_pi :
      ProbabilityTheory.iIndepFun (fun (k : Fin (n + 1)) (ω : Fin (n + 1) → Bool) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hdisjA (i : Fin n) :
      Disjoint (witnessCoordSet {i}) (witnessCoordSet (Finset.univ \ finPairNbhd n 1 i)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [witnessCoordSet, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_sdiff, Finset.mem_univ, true_and, finPairNbhd, Finset.mem_filter] at hk1 hk2
    rcases hk1 with ⟨a, rfl, rfl | rfl⟩ <;> rcases hk2 with ⟨j, hj, hkj⟩ <;>
      rcases hkj with hkj | hkj <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hdisjB (i : Fin n) :
      Disjoint (witnessCoordSet (finPairNbhd n 1 i))
        (witnessCoordSet (Finset.univ \ finPairNbhd n 2 i)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [witnessCoordSet, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_sdiff, Finset.mem_univ, true_and, finPairNbhd, Finset.mem_filter] at hk1 hk2
    rcases hk1 with ⟨a, ha, rfl | rfl⟩ <;> rcases hk2 with ⟨b, hb, hkb⟩ <;>
      rcases hkb with hkb | hkb <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  refine ⟨hP_prob, ⟨fun _ _ ↦ Measurable.of_discrete,
    fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
    fun i _ j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (by omega)⟩,
    fun _ _ _ _ ↦ Finset.mem_univ _, ?_, ?_⟩⟩
  · intro i _
    have hbase := hind_pi.indepFun_finset (witnessCoordSet {i})
      (witnessCoordSet (Finset.univ \ finPairNbhd n 1 i)) (hdisjA i)
      (fun k ↦ measurable_pi_apply k)
    let φ1 : ({k // k ∈ witnessCoordSet {i}} → Bool) → ℕ := fun g ↦
      f i (g ⟨i.castSucc, mem_witnessCoordSet_left i (Finset.mem_singleton_self i)⟩)
        (g ⟨i.succ, mem_witnessCoordSet_right i (Finset.mem_singleton_self i)⟩)
    let ψ1 : ({k // k ∈ witnessCoordSet (Finset.univ \ finPairNbhd n 1 i)} → Bool) →
        ({j // j ∈ Finset.univ \ finPairNbhd n 1 i} → ℕ) :=
      fun g j ↦ f j.1 (g ⟨j.1.castSucc, mem_witnessCoordSet_left j.1 j.2⟩)
        (g ⟨j.1.succ, mem_witnessCoordSet_right j.1 j.2⟩)
    exact hbase.comp (Measurable.of_discrete (f := φ1)) (Measurable.of_discrete (f := ψ1))
  · intro i _
    have hbase := hind_pi.indepFun_finset (witnessCoordSet (finPairNbhd n 1 i))
      (witnessCoordSet (Finset.univ \ finPairNbhd n 2 i)) (hdisjB i)
      (fun k ↦ measurable_pi_apply k)
    let φ2 : ({k // k ∈ witnessCoordSet (finPairNbhd n 1 i)} → Bool) →
        ({j // j ∈ finPairNbhd n 1 i} → ℕ) :=
      fun g j ↦ f j.1 (g ⟨j.1.castSucc, mem_witnessCoordSet_left j.1 j.2⟩)
        (g ⟨j.1.succ, mem_witnessCoordSet_right j.1 j.2⟩)
    let ψ2 : ({k // k ∈ witnessCoordSet (Finset.univ \ finPairNbhd n 2 i)} → Bool) →
        ({j // j ∈ Finset.univ \ finPairNbhd n 2 i} → ℕ) :=
      fun g j ↦ f j.1 (g ⟨j.1.castSucc, mem_witnessCoordSet_left j.1 j.2⟩)
        (g ⟨j.1.succ, mem_witnessCoordSet_right j.1 j.2⟩)
    exact hbase.comp (Measurable.of_discrete (f := φ2)) (Measurable.of_discrete (f := ψ2))

/-- **Non-vacuity witness for `uniform_bound_locallyDependent_mean_var`**: An overlapping
1-dependent sum of `ℕ`-valued random variables on `Fin 5 → Bool` with `r = 96 / 13` and
`p = 8 / 21` satisfying `𝔼[N_{r,p}] = 𝔼[V] = 12` and `Var(N_{r,p}) = Var(V) = 63 / 2`, along
with the unconditional uniform call-function approximation bound for all `z ≥ 0`. -/
theorem uniform_bound_locallyDependent_mean_var_nonvacuous :
    let P : Measure (Fin 5 → Bool) :=
      Measure.pi fun _ : Fin 5 ↦
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
    let J : Finset (Fin 4) := Finset.univ
    let A : Fin 4 → Finset (Fin 4) :=
      fun i ↦ Finset.univ.filter fun j : Fin 4 ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1
    let B : Fin 4 → Finset (Fin 4) :=
      fun i ↦ Finset.univ.filter fun j : Fin 4 ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 2
    let ζ : Fin 4 → (Fin 5 → Bool) → ℕ :=
      fun i ω ↦ 3 * (if ω i.castSucc then 1 else 0) + 3 * (if ω i.succ then 1 else 0)
    let r : ℝ := 96 / 13
    let p : ℝ := 8 / 21
    IsProbabilityMeasure P ∧ 1 < r ∧ 0 < p ∧ p < 1 ∧
      IsLocallyDependentFamily P J A B ζ ∧
      (∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P) ∧
      r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P ∧
      r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P ∧
      ∀ z : ℝ, 0 ≤ z →
        |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
          (2 * Real.rpow p (-(r + 1)) - p⁻¹) * localDepMeanVarFactor P J A B ζ p := by
  intro P J A B ζ r p
  obtain ⟨hP_prob, hld⟩ := isLocallyDependentFamily_fin_pair 4
    (fun _ b1 b2 ↦ 3 * (if b1 then 1 else 0) + 3 * (if b2 then 1 else 0))
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have hP_eq : P = Measure.pi fun _ : Fin 5 ↦ fairBoolMeasure := rfl
  have : IsProbabilityMeasure P := by rw [hP_eq]; exact hP_prob
  have h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P := fun i _ ↦ by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (216 : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (ζ i ω : ℝ) ≤ 6 := by dsimp only [ζ]; split_ifs <;> norm_num
    nlinarith [sq_nonneg ((ζ i ω : ℝ) - 6), Nat.cast_nonneg (α := ℝ) (ζ i ω)]
  let w : Fin 5 → ℝ := ![3, 6, 6, 6, 3]
  let X : Fin 5 → (Fin 5 → Bool) → ℝ := fun k ω ↦ w k * (if ω k then 1 else 0)
  have hV_eq : (fun ω ↦ (totalSum J ζ ω : ℝ)) = ∑ k : Fin 5, X k := by
    funext ω; rw [totalSum_apply, Finset.sum_apply]; dsimp only [J, ζ, X, w]
    rw [Fin.sum_univ_four, Fin.sum_univ_five]; push_cast
    change ((3 * (if ω 0 then (1 : ℝ) else 0) + 3 * (if ω 1 then 1 else 0)) +
        (3 * (if ω 1 then 1 else 0) + 3 * (if ω 2 then 1 else 0)) +
        (3 * (if ω 2 then 1 else 0) + 3 * (if ω 3 then 1 else 0)) +
        (3 * (if ω 3 then 1 else 0) + 3 * (if ω 4 then 1 else 0))) =
      (3 * (if ω 0 then 1 else 0) + 6 * (if ω 1 then 1 else 0) +
        6 * (if ω 2 then 1 else 0) + 6 * (if ω 3 then 1 else 0) + 3 * (if ω 4 then 1 else 0))
    ring
  have hX_mean (k : Fin 5) : (∫ ω, X k ω ∂P) = w k / 2 := by
    rw [hP_eq, integral_eval_pi_fairBool k fun b ↦ w k * (if b then 1 else 0)]; simp; ring
  have h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P := by
    have hsum_int : (∫ ω, ∑ k : Fin 5, X k ω ∂P) = ∑ k : Fin 5, ∫ ω, X k ω ∂P :=
      MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable |w k|
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; dsimp only [X]; split_ifs <;> simp [abs_nonneg])
    rw [hV_eq]; change r * (1 - p) / p = ∫ ω, (∑ k : Fin 5, X k) ω ∂P
    simp only [Finset.sum_apply] at hsum_int ⊢
    rw [hsum_int]; simp only [hX_mean, Fin.sum_univ_five, w, Matrix.cons_val_zero,
      Matrix.cons_val_one]; dsimp only [r, p]; norm_num
  have h_var :
      r * (1 - p) / p ^ 2 = ProbabilityTheory.variance (fun ω ↦ (totalSum J ζ ω : ℝ)) P := by
    have hind_pi : ProbabilityTheory.iIndepFun (fun (k : Fin 5) (ω : Fin 5 → Bool) ↦ ω k) P := by
      rw [hP_eq]; exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hX_pair : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).Pairwise
        fun k l ↦ ProbabilityTheory.IndepFun (X k) (X l) P := fun k _ l _ hkl ↦
      (hind_pi.indepFun hkl).comp
        (Measurable.of_discrete (f := fun b : Bool ↦ w k * (if b then 1 else 0)))
        (Measurable.of_discrete (f := fun b : Bool ↦ w l * (if b then 1 else 0)))
    have hX_memLp (k : Fin 5) (_hk : k ∈ (Finset.univ : Finset (Fin 5))) : MemLp (X k) 2 P :=
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable |w k|
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; dsimp only [X]; split_ifs <;> simp [abs_nonneg])
    have hX_var (k : Fin 5) : ProbabilityTheory.variance (X k) P = w k ^ 2 / 4 := by
      rw [ProbabilityTheory.variance_eq_sub (hX_memLp k (Finset.mem_univ k))]
      have hsq : (∫ ω, (X k ^ 2) ω ∂P) = w k ^ 2 / 2 := by
        change (∫ ω, (w k * (if ω k then 1 else 0)) ^ 2 ∂P) = w k ^ 2 / 2
        rw [hP_eq, integral_eval_pi_fairBool k fun b ↦ (w k * (if b then 1 else 0)) ^ 2]
        simp; ring
      rw [hsq, hX_mean k]; ring
    rw [hV_eq, ProbabilityTheory.IndepFun.variance_sum hX_memLp hX_pair]
    simp only [hX_var, Fin.sum_univ_five, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [r, p]; norm_num
  have hr : 1 < r := by dsimp only [r]; norm_num
  have hp0 : 0 < p := by dsimp only [p]; norm_num
  have hp1 : p < 1 := by dsimp only [p]; norm_num
  exact ⟨hP_prob, hr, hp0, hp1, hld, h_int3, h_mean, h_var, fun z hz ↦
    uniform_bound_locallyDependent_mean_var hr hp0 hp1 hld h_int3 h_mean h_var z hz⟩

/-- **Non-vacuity witness for `uniform_bound_locallyDependent_bernoulli`**: An overlapping
1-dependent sum of Bernoulli indicators `ζ_i = 1_{ω_i ∧ ω_{i+1}}` on `Fin 6 → Bool` with
`r = 15 / 4` and `p = 3 / 4` satisfying `𝔼[N_{r,p}] = 𝔼[V] = 5 / 4`, along with Corollary 3.1's
uniform call-function approximation bound for all `z ≥ 0`. -/
theorem uniform_bound_locallyDependent_bernoulli_nonvacuous :
    let P : Measure (Fin 6 → Bool) :=
      Measure.pi fun _ : Fin 6 ↦
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
    let J : Finset (Fin 5) := Finset.univ
    let A : Fin 5 → Finset (Fin 5) :=
      fun i ↦ Finset.univ.filter fun j : Fin 5 ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1
    let B : Fin 5 → Finset (Fin 5) :=
      fun i ↦ Finset.univ.filter fun j : Fin 5 ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 2
    let ζ : Fin 5 → (Fin 6 → Bool) → ℕ :=
      fun i ω ↦ if ω i.castSucc && ω i.succ then 1 else 0
    let r : ℝ := 15 / 4
    let p : ℝ := 3 / 4
    IsProbabilityMeasure P ∧ 1 < r ∧ 0 < p ∧ p < 1 ∧
      IsLocallyDependentFamily P J A B ζ ∧
      (∀ i ∈ J, ∀ ω, ζ i ω = 0 ∨ ζ i ω = 1) ∧
      r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P ∧
      ∀ z : ℝ, 0 ≤ z →
        |∫ ω, nbSteinOp r p (nbSteinSol r p z) (totalSum J ζ ω) ∂P| ≤
          (2 * Real.rpow p (-(r + 1)) - p⁻¹) *
            ∑ i ∈ J,
              ((1 + (1 - p)) * ∑ j ∈ A i, P.real {ω | ζ i ω = 1 ∧ ζ j ω = 1} +
                P.real {ω | ζ i ω = 1} * (p * ∑ j ∈ A i, P.real {ω | ζ j ω = 1} - 1)) := by
  intro P J A B ζ r p
  obtain ⟨hP_prob, hld⟩ := isLocallyDependentFamily_fin_pair 5
    (fun _ b1 b2 ↦ if b1 && b2 then 1 else 0)
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  have hP_eq : P = Measure.pi fun _ : Fin 6 ↦ fairBoolMeasure := rfl
  have : IsProbabilityMeasure P := by rw [hP_eq]; exact hP_prob
  have hbern : ∀ i ∈ J, ∀ ω, ζ i ω = 0 ∨ ζ i ω = 1 := fun i _ ω ↦ by
    dsimp only [ζ]; split_ifs <;> simp
  have hind_pi : ProbabilityTheory.iIndepFun (fun (k : Fin 6) (ω : Fin 6 → Bool) ↦ ω k) P := by
    rw [hP_eq]; exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hζ_mean (i : Fin 5) : (∫ ω, (ζ i ω : ℝ) ∂P) = 1 / 4 := by
    have hsplit : (fun ω ↦ (ζ i ω : ℝ)) =
        fun ω ↦ (if ω i.castSucc then (1 : ℝ) else 0) * (if ω i.succ then 1 else 0) := by
      funext ω; dsimp only [ζ]; cases ω i.castSucc <;> cases ω i.succ <;> simp
    have hind := (hind_pi.indepFun (Fin.castSucc_lt_succ (i := i)).ne).comp
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
    have hmul := hind.integral_fun_mul_eq_mul_integral
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    simp only [Function.comp_apply] at hmul
    have h1 : (∫ x : Fin 6 → Bool, (if x i.castSucc then (1 : ℝ) else 0) ∂P) = 1 / 2 := by
      have hi1 := integral_eval_pi_fairBool (m := 6) (i.castSucc : Fin 6)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      simpa [hP_eq] using hi1
    have h2 : (∫ x : Fin 6 → Bool, (if x i.succ then (1 : ℝ) else 0) ∂P) = 1 / 2 := by
      have hi2 := integral_eval_pi_fairBool (m := 6) (i.succ : Fin 6)
        (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      simpa [hP_eq] using hi2
    rw [hsplit, hmul, h1, h2]
    norm_num
  have h_mean : r * (1 - p) / p = ∫ ω, (totalSum J ζ ω : ℝ) ∂P := by
    have hsum : (∫ ω, ∑ i ∈ J, (ζ i ω : ℝ) ∂P) = ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P :=
      MeasureTheory.integral_finsetSum J fun i _ ↦
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; dsimp only [ζ]; split_ifs <;> norm_num)
    rw [show (fun ω ↦ (totalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) from
        funext fun ω ↦ by simp [totalSum_apply], hsum]
    simp only [hζ_mean, Finset.sum_const, nsmul_eq_mul]; dsimp only [r, p, J]; norm_num
  have hr : 1 < r := by dsimp only [r]; norm_num
  have hp0 : 0 < p := by dsimp only [p]; norm_num
  have hp1 : p < 1 := by dsimp only [p]; norm_num
  exact ⟨hP_prob, hr, hp0, hp1, hld, hbern, h_mean, fun z hz ↦
    uniform_bound_locallyDependent_bernoulli hr hp0 hp1 hld hbern h_mean z hz⟩

end Papers.arxiv_2105_07191
end
