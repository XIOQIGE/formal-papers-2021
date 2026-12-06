module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.RandomForestBiasTheorem3

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shared `p = 1` Lower-Bound Identities and Theorem 3 Empty-Cell Counterexample (`arXiv:2106.02589`)

Formalization of `p = 1` squared bias representations (`rfNonemptySquaredBias_p1_eq`,
`rfSquaredBias_p1_eq`, `p1_integrable_of_ae_bound`, `clusterPointMeasure_real_eq`) together with the
Theorem 3 empty-cell counterexample `theorem3_empty_cell_counterexample`:

* At `k_n = n / Real.log (Real.log n)`, `k_n / n → 0` and `p_{nj} log k_n → ∞` hold, while the
  empty-cell probability `(1 - p_cell)^n` asymptotically dominates `k_n ^ logb 2 (1 - 3 * p_n / 4)`
  and forces `rfSquaredBias` to violate the Theorem 3 `(S/8)` and `(S/4)` rates eventually.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Shared `p = 1` Lower-Bound Helpers -/

section CounterexampleHelpers

/-- Mixture formula for the probability of a measurable set under `clusterPointMeasure`. -/
lemma clusterPointMeasure_real_eq {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {A : Set (Fin K × (Fin p → ℝ))} (hA : MeasurableSet A) :
    (clusterPointMeasure K p a b).real A =
      (K : ℝ)⁻¹ * ∑ t : Fin K,
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)).real
          {x | (t, x) ∈ A} := by
  have : ∀ t : Fin K, IsProbabilityMeasure
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := fun t ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
    infer_instance
  rw [← integral_indicator_one hA, integral_clusterPointMeasure hab _ fun t ↦ ?_]
  · congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpre : MeasurableSet {x : Fin p → ℝ | (t, x) ∈ A} := hA.preimage measurable_prodMk_left
    rw [← integral_indicator_one hpre]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator])
  · have hpre : MeasurableSet {x : Fin p → ℝ | (t, x) ∈ A} := hA.preimage measurable_prodMk_left
    exact (Integrable.indicator (integrable_const (1 : ℝ)) hpre).congr
      (ae_of_all _ fun x ↦ by simp [Set.indicator])

/-- Uniform boundedness and integrability of the `p = 1` non-empty-cell and full squared bias
integrands under sub-stochastic measurable weight functions. -/
lemma p1_integrable_of_ae_bound {K n L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (prob : Fin 1 → unitInterval)
    (hprob : ∑ j : Fin 1, (prob j : ℝ) = 1)
    (W : (Fin K × (Fin 1 → ℝ)) → (Fin n → Fin K × (Fin 1 → ℝ)) →
      (Fin L → Fin 1) → Fin n → ℝ)
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin 1 → ℝ)) × (Fin n → Fin K × (Fin 1 → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_sum : ∀ zStar D θ, (∀ i, 0 ≤ W zStar D θ i) ∧ ∑ i : Fin n, W zStar D θ i ≤ 1) :
    let ZMeas := clusterPointMeasure K 1 a b
    let DMeas := trainingDataMeasure K n 1 a b
    let Pθ := forestSplitMeasure L prob
    let F_ne : (Fin K × (Fin 1 → ℝ)) → (Fin n → Fin K × (Fin 1 → ℝ)) → ℝ := fun zStar D ↦
      (∑ i : Fin n, (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)) ^ 2
    let F_tot : (Fin K × (Fin 1 → ℝ)) → (Fin n → Fin K × (Fin 1 → ℝ)) → ℝ := fun zStar D ↦
      ((∑ i : Fin n, (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)) -
        (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) * zStar.2 0) ^ 2
    (∀ zStar, (∀ k : Fin 1, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      Integrable (F_ne zStar) DMeas ∧ Integrable (F_tot zStar) DMeas) ∧
    Integrable (fun zStar ↦ ∫ D, F_ne zStar D ∂DMeas) ZMeas ∧
    Integrable (fun zStar ↦ ∫ D, F_tot zStar D ∂DMeas) ZMeas := by
  intro ZMeas DMeas Pθ F_ne F_tot
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K 1 hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n 1 hab
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let θ₀ : Fin L → Fin 1 := fun _ ↦ 0
  have havg_eq : ∀ zStar D i, ∫ θ, W zStar D θ i ∂Pθ = W zStar D θ₀ i := fun zStar D i ↦ by
    have hfun : (fun θ : Fin L → Fin 1 ↦ W zStar D θ i) = fun _ ↦ W zStar D θ₀ i :=
      funext fun θ ↦ by rw [Subsingleton.elim θ θ₀]
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hw_meas : ∀ i : Fin n,
      Measurable fun q : (Fin K × (Fin 1 → ℝ)) × (Fin n → Fin K × (Fin 1 → ℝ)) ↦
        ∫ θ, W q.1 q.2 θ i ∂Pθ := fun i ↦ by
    simpa only [havg_eq] using hW_meas θ₀ i
  have hdiff_meas : ∀ i : Fin n,
      Measurable fun q : (Fin K × (Fin 1 → ℝ)) × (Fin n → Fin K × (Fin 1 → ℝ)) ↦
        (q.2 i).2 0 - q.1.2 0 := fun i ↦
    ((measurable_pi_apply 0).comp (measurable_snd.comp ((measurable_pi_apply i).comp
      measurable_snd))).sub (((measurable_pi_apply 0).comp measurable_snd).comp measurable_fst)
  have hFne_meas : Measurable fun q : (Fin K × (Fin 1 → ℝ)) × (Fin n → Fin K × (Fin 1 → ℝ)) ↦
      F_ne q.1 q.2 :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hw_meas i).mul (hdiff_meas i)).pow_const 2
  have hFtot_meas : Measurable fun q : (Fin K × (Fin 1 → ℝ)) × (Fin n → Fin K × (Fin 1 → ℝ)) ↦
      F_tot q.1 q.2 :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦ (hw_meas i).mul (hdiff_meas i)).sub
      ((measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hw_meas i)).mul
        (((measurable_pi_apply 0).comp measurable_snd).comp measurable_fst))).pow_const 2
  let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  have hM_nn : 0 ≤ M_base :=
    (le_max_of_le_left (abs_nonneg _)).trans
      (Finset.le_sup' (fun t : Fin K ↦ max |a t| |b t|) (Finset.mem_univ (0 : Fin K)))
  have hbd_ne : ∀ zStar : Fin K × (Fin 1 → ℝ),
      (∀ k : Fin 1, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      ∀ D : Fin n → Fin K × (Fin 1 → ℝ),
      (∀ i : Fin n, ∀ k : Fin 1, (D i).2 k ∈ Set.Ioo (a (D i).1) (b (D i).1)) →
      F_ne zStar D ≤ (2 * M_base) ^ 2 := fun zStar hzStar D hD ↦ by
    have hz_le : |zStar.2 0| ≤ M_base := abs_coord_le_sup_of_mem_Ioo hzStar 0
    have hsum_abs : |∑ i : Fin n, (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)| ≤
        2 * M_base := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : Fin n,
          |(∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)| ≤
            (W zStar D θ₀ i) * (2 * M_base) := fun i ↦ by
        rw [havg_eq, abs_mul, abs_of_nonneg ((hW_sum zStar D θ₀).1 i)]
        have hdiff : |(D i).2 0 - zStar.2 0| ≤ 2 * M_base :=
          (abs_sub _ _).trans (by linarith [abs_coord_le_sup_of_mem_Ioo (hD i) 0, hz_le])
        exact mul_le_mul_of_nonneg_left hdiff ((hW_sum zStar D θ₀).1 i)
      calc
        ∑ i : Fin n, |(∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)|
            ≤ ∑ i : Fin n, W zStar D θ₀ i * (2 * M_base) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin n, W zStar D θ₀ i) * (2 * M_base) := (Finset.sum_mul ..).symm
        _ ≤ 1 * (2 * M_base) :=
            mul_le_mul_of_nonneg_right (hW_sum zStar D θ₀).2 (by positivity)
        _ = 2 * M_base := one_mul _
    dsimp only [F_ne]; rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
  have hbd_tot : ∀ zStar : Fin K × (Fin 1 → ℝ),
      (∀ k : Fin 1, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      ∀ D : Fin n → Fin K × (Fin 1 → ℝ),
      (∀ i : Fin n, ∀ k : Fin 1, (D i).2 k ∈ Set.Ioo (a (D i).1) (b (D i).1)) →
      F_tot zStar D ≤ (3 * M_base) ^ 2 := fun zStar hzStar D hD ↦ by
    have hz_le : |zStar.2 0| ≤ M_base := abs_coord_le_sup_of_mem_Ioo hzStar 0
    have h1_le : |1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ| ≤ 1 := by
      have h01 : 0 ≤ ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ ∧
          ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ ≤ 1 := by
        simp_rw [havg_eq]
        exact ⟨Finset.sum_nonneg fun i _ ↦ (hW_sum zStar D θ₀).1 i, (hW_sum zStar D θ₀).2⟩
      rw [abs_le]; constructor <;> linarith
    have hA : |∑ i : Fin n, (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)| ≤ 2 * M_base := by
      have hsq := hbd_ne zStar hzStar D hD
      dsimp only [F_ne] at hsq; rw [← sq_abs] at hsq
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    have hB : |(1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) * zStar.2 0| ≤ M_base := by
      rw [abs_mul]
      exact (mul_le_mul h1_le hz_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    dsimp only [F_tot]; rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hD_int : ∀ zStar, (∀ k : Fin 1, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      Integrable (F_ne zStar) DMeas ∧ Integrable (F_tot zStar) DMeas := fun zStar hzStar ↦ by
    refine ⟨Integrable.of_bound
        (hFne_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((2 * M_base) ^ 2) ?_,
      Integrable.of_bound
        (hFtot_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((3 * M_base) ^ 2) ?_⟩
    · filter_upwards [trainingDataMeasure_ae_mem_Ioo (n := n) (p := 1) hab] with D hD
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd_ne zStar hzStar D hD
    · filter_upwards [trainingDataMeasure_ae_mem_Ioo (n := n) (p := 1) hab] with D hD
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd_tot zStar hzStar D hD
  refine ⟨hD_int, ?_, ?_⟩
  · refine Integrable.of_bound
        hFne_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        ((2 * M_base) ^ 2) ?_
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := 1) hab] with zStar hzStar
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_mono_ae (hD_int zStar hzStar).1 (integrable_const ((2 * M_base) ^ 2))
      (trainingDataMeasure_ae_mem_Ioo (n := n) (p := 1) hab |>.mono fun D hD ↦
        hbd_ne zStar hzStar D hD)).trans_eq (by simp)
  · refine Integrable.of_bound
        hFtot_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        ((3 * M_base) ^ 2) ?_
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := 1) hab] with zStar hzStar
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_mono_ae (hD_int zStar hzStar).2 (integrable_const ((3 * M_base) ^ 2))
      (trainingDataMeasure_ae_mem_Ioo (n := n) (p := 1) hab |>.mono fun D hD ↦
        hbd_tot zStar hzStar D hD)).trans_eq (by simp)

/-- Exact `p = 1` formula for `rfNonemptySquaredBias` after integrating out `β ∼ N(0, 1)`. -/
lemma rfNonemptySquaredBias_p1_eq {K n L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin 1 → unitInterval)
    (W : (Fin K × (Fin 1 → ℝ)) → (Fin n → Fin K × (Fin 1 → ℝ)) →
      (Fin L → Fin 1) → Fin n → ℝ) :
    rfNonemptySquaredBias K n 1 L a b prob Finset.univ W =
      ∫ zStar : Fin K × (Fin 1 → ℝ),
        ∫ D : Fin n → Fin K × (Fin 1 → ℝ),
          (∑ i : Fin n, (∫ θ, W zStar D θ i ∂forestSplitMeasure L prob) *
            ((D i).2 0 - zStar.2 0)) ^ 2
        ∂trainingDataMeasure K n 1 a b ∂clusterPointMeasure K 1 a b := by
  rw [rfNonemptySquaredBias_def]
  refine integral_congr_ae (ae_of_all _ fun zStar ↦ integral_congr_ae (ae_of_all _ fun D ↦ ?_))
  simpa using integral_beta_rfNonempty_eq (Finset.univ : Finset (Fin 1))
    (fun i ↦ ∫ θ, W zStar D θ i ∂forestSplitMeasure L prob) (fun i ↦ (D i).2) zStar.2

/-- Exact `p = 1` formula for `rfSquaredBias` after integrating out `β ∼ N(0, 1)`. -/
lemma rfSquaredBias_p1_eq {K n L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin 1 → unitInterval)
    (W : (Fin K × (Fin 1 → ℝ)) → (Fin n → Fin K × (Fin 1 → ℝ)) →
      (Fin L → Fin 1) → Fin n → ℝ) :
    rfSquaredBias K n 1 L a b prob Finset.univ W =
      ∫ zStar : Fin K × (Fin 1 → ℝ),
        ∫ D : Fin n → Fin K × (Fin 1 → ℝ),
          ((∑ i : Fin n, (∫ θ, W zStar D θ i ∂forestSplitMeasure L prob) *
              ((D i).2 0 - zStar.2 0)) -
            (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂forestSplitMeasure L prob) *
              zStar.2 0) ^ 2
        ∂trainingDataMeasure K n 1 a b ∂clusterPointMeasure K 1 a b := by
  rw [rfSquaredBias_def]
  refine integral_congr_ae (ae_of_all _ fun zStar ↦ integral_congr_ae (ae_of_all _ fun D ↦ ?_))
  simpa [rfForestPrediction_def] using integral_beta_rfTotal_eq (Finset.univ : Finset (Fin 1))
    (fun i ↦ ∫ θ, W zStar D θ i ∂forestSplitMeasure L prob) (fun i ↦ (D i).2) zStar.2

private lemma real_exp_neg_two_mul_le_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  have hsub : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one h1x.ne', div_le_iff₀ h1x]
    nlinarith
  rw [Real.log_inv] at hlog
  have hle : -2 * x ≤ Real.log (1 - x) := by linarith
  exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log h1x)

private lemma real_log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

end CounterexampleHelpers

/-! ### Section 2: Theorem 3 Empty-Cell Counterexample (`k_n = n / log(log n)`) -/

section Theorem3Counterexample

private lemma k_loglog_tendsto :
    let k_n : ℕ → ℝ := fun n ↦ (n : ℝ) / Real.log (Real.log (n : ℝ))
    (∀ᶠ n in atTop, 1 < k_n n) ∧
    Tendsto k_n atTop atTop ∧
    Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ Real.log (k_n n)) atTop atTop := by
  intro k_n
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hk_div : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ)))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hloglog_top
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [k_n]
    field_simp [hn_ne]
  have hk_top : Tendsto k_n atTop atTop := by
    have hlog_pos : ∀ᶠ n : ℕ in atTop,
        1 ≤ Real.log (n : ℝ) ∧ 1 ≤ Real.log (Real.log (n : ℝ)) :=
      (hlog_top.eventually_ge_atTop 1).and (hloglog_top.eventually_ge_atTop 1)
    have hnrpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop := by
      have h34 : Tendsto (fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      exact (h34.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hnrpow
    filter_upwards [hlog_pos, eventually_ge_atTop (1 : ℕ)] with n ⟨hl1, hll1⟩ hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hle3 : Real.log (Real.log (n : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans
        (real_log_le_four_rpow_quarter hn_pos)
    have hrpow_eq : (n : ℝ) / (4 * (n : ℝ) ^ (1 / 4 : ℝ)) =
        (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have heq : (n : ℝ) ^ (1 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [Real.rpow_one] at heq
      have hrpos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      calc
        (n : ℝ) / (4 * (n : ℝ) ^ (1 / 4 : ℝ))
            = ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) /
                (4 * (n : ℝ) ^ (1 / 4 : ℝ)) := by rw [← heq]
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by field_simp [hrpos.ne']
    rw [← hrpow_eq]
    exact div_le_div_of_nonneg_left hn_pos.le hll_pos hle3
  exact ⟨hk_top.eventually_gt_atTop 1, hk_top, hk_div, Real.tendsto_log_atTop.comp hk_top⟩

private lemma theorem3_empty_cell_lower_bound (n L : ℕ)
    (W : (Fin 2 × (Fin 1 → ℝ)) → (Fin n → Fin 2 × (Fin 1 → ℝ)) →
      (Fin L → Fin 1) → Fin n → ℝ)
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin 2 × (Fin 1 → ℝ)) × (Fin n → Fin 2 × (Fin 1 → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_sum : ∀ zStar D θ, (∀ i, 0 ≤ W zStar D θ i) ∧ ∑ i : Fin n, W zStar D θ i ≤ 1)
    (hW_empty : ∀ zStar : Fin 2 × (Fin 1 → ℝ), zStar.1 = 1 →
      zStar.2 0 ∈ Set.Ioo 1 (3 / 2) →
      ∀ D : Fin n → Fin 2 × (Fin 1 → ℝ),
      (∀ i : Fin n, (D i).2 0 ∈ Set.Ioo (twoClusterA (D i).1) (twoClusterB (D i).1)) →
      (∀ i : Fin n, ¬ ((D i).1 = 1 ∧
        (D i).2 ∈ dyadicCell (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ L) zStar.2)) →
      ∀ i : Fin n, W zStar D (fun _ ↦ 0) i = 0) :
    (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n ≤
      rfSquaredBias 2 n 1 L twoClusterA twoClusterB (fun _ ↦ 1) Finset.univ W := by
  let prob : Fin 1 → unitInterval := fun _ ↦ 1
  have hprob : ∑ j : Fin 1, (prob j : ℝ) = 1 := by simp [prob]
  let ZMeas := clusterPointMeasure 2 1 twoClusterA twoClusterB
  let DMeas := trainingDataMeasure 2 n 1 twoClusterA twoClusterB
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure 2 1 twoCluster_lt
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure 2 n 1 twoCluster_lt
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  have hint := p1_integrable_of_ae_bound twoCluster_lt prob hprob W hW_meas hW_sum
  rw [rfSquaredBias_p1_eq]
  let F_tot : (Fin 2 × (Fin 1 → ℝ)) → (Fin n → Fin 2 × (Fin 1 → ℝ)) → ℝ := fun zStar D ↦
    ((∑ i : Fin n, (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)) -
      (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) * zStar.2 0) ^ 2
  let Z₁ : Set (Fin 2 × (Fin 1 → ℝ)) := {z | z.1 = 1 ∧ z.2 0 ∈ Set.Ioo 1 (3 / 2)}
  have hZ₁_meas : MeasurableSet Z₁ :=
    ((measurableSet_singleton (1 : Fin 2)).preimage measurable_fst).inter
      (measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_snd))
  have hZ₁_real : ZMeas.real Z₁ = 1 / 2 := by
    rw [clusterPointMeasure_real_eq twoCluster_lt hZ₁_meas]
    have h0 : {x : Fin 1 → ℝ | ((0 : Fin 2), x) ∈ Z₁} = ∅ := by ext x; simp [Z₁]
    have h1 : {x : Fin 1 → ℝ | ((1 : Fin 2), x) ∈ Z₁} =
        Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo 1 (3 / 2) := by
      ext x; simp [Z₁]
    have hpi1 : (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (twoClusterA 1)
        (twoClusterB 1)).real {x | ((1 : Fin 2), x) ∈ Z₁} = 1 := by
      have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (twoClusterA 1)
          (twoClusterB 1)) := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
        (twoCluster_lt 1)
      rw [h1, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_unique]
      have hinter : Set.Ioo 1 (3 / 2) ∩ Set.Ioc (twoClusterA 1) (twoClusterB 1) =
          Set.Ioo 1 (3 / 2) :=
        Set.inter_eq_left.mpr (by
          rw [show twoClusterA 1 = 1 by simp [twoClusterA_def],
            show twoClusterB 1 = 3 / 2 by norm_num [twoClusterB_def]]
          exact Set.Ioo_subset_Ioc_self)
      rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioo]
      norm_num [twoClusterA_def, twoClusterB_def]
    rw [Fin.sum_univ_two, h0, measureReal_empty, zero_add, hpi1]
    norm_num
  have hinner_ge : ∀ zStar ∈ Z₁,
      (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n ≤ ∫ D, F_tot zStar D ∂DMeas := fun zStar hzStar ↦ by
    have hz_Ioo : ∀ k : Fin 1, zStar.2 k ∈ Set.Ioo (twoClusterA zStar.1) (twoClusterB zStar.1) :=
      fun k ↦ by
        rw [Fin.eq_zero k, hzStar.1]
        simpa [twoClusterA_def, twoClusterB_def] using hzStar.2
    have hD_int := (hint.1 zStar hz_Ioo).2
    let E_hit : (Fin 2 × (Fin 1 → ℝ)) → Prop := fun z ↦
      z.1 = 1 ∧ z.2 ∈ dyadicCell (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ L) zStar.2
    have hE_meas : MeasurableSet {z | E_hit z} :=
      ((measurableSet_singleton (1 : Fin 2)).preimage measurable_fst).inter
        ((measurableSet_dyadicCell_preimage (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ L)
          measurable_const measurable_id).preimage measurable_snd)
    have hE_real : ZMeas.real {z | E_hit z} = (2 : ℝ) ^ (-(L : ℤ) - 1) := by
      rw [clusterPointMeasure_real_eq twoCluster_lt hE_meas, Fin.sum_univ_two]
      have h0 : {x : Fin 1 → ℝ | ((0 : Fin 2), x) ∈ {z | E_hit z}} = ∅ := by
        ext x; simp [E_hit]
      have h1 : {x : Fin 1 → ℝ | ((1 : Fin 2), x) ∈ {z | E_hit z}} =
          dyadicCell (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ L) zStar.2 := by
        ext x; simp [E_hit]
      have hpi1 : (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (twoClusterA 1)
          (twoClusterB 1)).real (dyadicCell (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ L)
            zStar.2) = (2 : ℝ) ^ (-(L : ℤ)) := by
        have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (twoClusterA 1)
            (twoClusterB 1)) := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
          (twoCluster_lt 1)
        rw [dyadicCell_def, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_unique]
        have ha1 : twoClusterA 1 = 1 := by simp [twoClusterA_def]
        have hb1 : twoClusterB 1 = 1 + 1 / 2 := by norm_num [twoClusterB_def]
        rw [ha1, hb1]
        simpa [Measure.real] using uniformMeasure_dyadicInterval_real (a := 1) (ω := 1 / 2)
          (by norm_num) L ((zStar.2 0 - 1) / (1 / 2))
      rw [h0, measureReal_empty, zero_add, h1, hpi1,
        show ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm (-1 : ℤ) (-(L : ℤ)), sub_eq_add_neg]
    let G_empty : Set (Fin n → Fin 2 × (Fin 1 → ℝ)) :=
      Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_hit z}
    have hG_meas : MeasurableSet G_empty := MeasurableSet.univ_pi fun _ ↦ hE_meas.compl
    have hG_real : DMeas.real G_empty = (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n := by
      dsimp only [DMeas, G_empty]
      rw [trainingDataMeasure_def, Measure.real, Measure.pi_pi, ENNReal.toReal_prod,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [show {z | ¬ E_hit z} = {z | E_hit z}ᶜ from rfl, ← measureReal_def,
        measureReal_compl hE_meas, probReal_univ, hE_real]
    have hae : ∀ᵐ D ∂DMeas, G_empty.indicator (fun _ ↦ (1 : ℝ)) D ≤ F_tot zStar D := by
      filter_upwards [trainingDataMeasure_ae_mem_Ioo (n := n) (p := 1) twoCluster_lt] with D hD
      by_cases hDG : D ∈ G_empty
      · rw [Set.indicator_of_mem hDG]
        have hnone : ∀ i : Fin n, ¬ E_hit (D i) := by
          simpa [G_empty, Set.mem_univ_pi] using hDG
        have hzero : ∀ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ = 0 := fun i ↦ by
          have hfn : (fun θ : Fin L → Fin 1 ↦ W zStar D θ i) = fun _ ↦ 0 := funext fun θ ↦ by
            rw [Subsingleton.elim θ (fun _ ↦ 0)]
            exact hW_empty zStar hzStar.1 hzStar.2 D (fun k ↦ hD k 0) hnone i
          rw [hfn, integral_zero]
        dsimp only [F_tot]; simp_rw [hzero]; norm_num
        have hz1 : 1 ≤ |zStar.2 0| := (le_abs_self _).trans' hzStar.2.1.le
        nlinarith [sq_abs (zStar.2 0)]
      · rw [Set.indicator_of_notMem hDG]; exact sq_nonneg _
    have hmono := integral_mono_ae ((integrable_const (1 : ℝ)).indicator hG_meas) hD_int hae
    have hind1 : ∫ D, G_empty.indicator (fun _ ↦ (1 : ℝ)) D ∂DMeas = DMeas.real G_empty := by
      rw [show (fun _ : Fin n → Fin 2 × (Fin 1 → ℝ) ↦ (1 : ℝ)) = 1 from rfl,
        integral_indicator_one hG_meas]
    rw [hind1, hG_real] at hmono
    exact hmono
  have hae_outer : ∀ᵐ zStar ∂ZMeas,
      Z₁.indicator (fun _ ↦ (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n) zStar ≤
        ∫ D, F_tot zStar D ∂DMeas := ae_of_all _ fun zStar ↦ by
    by_cases hz : zStar ∈ Z₁
    · rw [Set.indicator_of_mem hz]; exact hinner_ge zStar hz
    · rw [Set.indicator_of_notMem hz]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hmono_outer := integral_mono_ae
    ((integrable_const ((1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n)).indicator hZ₁_meas) hint.2.2 hae_outer
  have hind_eq : ∫ zStar, Z₁.indicator (fun _ ↦ (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n) zStar ∂ZMeas =
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n := by
    rw [show Z₁.indicator (fun _ ↦ (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n) =
        fun zStar ↦ Z₁.indicator (1 : (Fin 2 × (Fin 1 → ℝ)) → ℝ) zStar *
          (1 - (2 : ℝ) ^ (-(L : ℤ) - 1)) ^ n from by ext zStar; simp [Set.indicator],
      integral_mul_const, integral_indicator_one hZ₁_meas, hZ₁_real]
  dsimp only [ZMeas, DMeas] at hind_eq
  exact hind_eq.symm.trans_le hmono_outer

/-- **Theorem 3 Empty-Cell Counterexample (`k_n = n / log(log n)`)**: at `k_n = n / log(log n)`,
`k_n / n → 0` and `p_{nj} log k_n → ∞` hold, while the empty-cell probability `(1 - p_cell)^n`
strictly dominates `k_n ^ logb 2 (1 - 3 * p_n / 4)` and forces `rfSquaredBias` for both Ensemble
and Merged centered forests to violate the `(S/8) * k_n^(...) * (1 + o(1))` and
`(S/4) * k_n^(...) * (1 + o(1))` bounds eventually (explaining why `k_n * log k_n / n → 0` is
necessary for full squared bias). -/
theorem theorem3_empty_cell_counterexample :
    let k_n : ℕ → ℝ := fun n ↦ (n : ℝ) / Real.log (Real.log (n : ℝ))
    let prob : Fin 1 → unitInterval := fun _ ↦ 1
    let S : Finset (Fin 1) := Finset.univ
    let p_n : ℕ → ℝ := fun _ ↦ 1
    let p_cell : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ) - 1)
    (∀ᶠ n in atTop, 1 < k_n n) ∧
    Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ (prob 0 : ℝ) * Real.log (k_n n)) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (1 - p_cell n) ^ n / k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4))
      atTop atTop ∧
    (∀ n : ℕ, (1 / 2 : ℝ) * (1 - p_cell n) ^ n ≤
        rfSquaredBias 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB prob S
          (rfUnifEnsembleWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB) ∧
      (1 / 2 : ℝ) * (1 - p_cell n) ^ n ≤
        rfSquaredBias 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB prob S
          (rfClusterMergedWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB)) ∧
    (∀ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) →
      ∀ᶠ n in atTop,
        ((S.card : ℝ) / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) <
          rfSquaredBias 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB prob S
            (rfUnifEnsembleWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB) ∧
        ((S.card : ℝ) / 4) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) <
          rfSquaredBias 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB prob S
            (rfClusterMergedWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB)) := by
  intro k_n prob S p_n p_cell
  rcases k_loglog_tendsto with ⟨hk1, hk_top, hk_div, hlogk⟩
  have hprob_log : Tendsto (fun n : ℕ ↦ (prob 0 : ℝ) * Real.log (k_n n)) atTop atTop := by
    simpa [prob] using hlogk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_eq : ∀ n, Real.logb 2 (1 - 3 * p_n n / 4) = (-2 : ℝ) := fun n ↦ by
    dsimp only [p_n]
    rw [show (1 - 3 * (1 : ℝ) / 4) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.logb,
      Real.log_zpow, Int.cast_neg, Int.cast_ofNat]
    field_simp [hlog2.ne']
  have hdom : Tendsto (fun n : ℕ ↦ (1 - p_cell n) ^ n /
      k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) atTop atTop := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog_top
    have hlow_top : Tendsto (fun n : ℕ ↦ (1 / 64 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hlow_top
    filter_upwards [hk1, hlog_top.eventually_ge_atTop 1, hloglog_top.eventually_ge_atTop 1,
      hk_div.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hkn hl1 hll1 _hdiv1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra h0
      have hn0 : n = 0 := by
        have : (n : ℝ) ≤ 0 := not_lt.mp h0
        exact_mod_cast (by linarith : (n : ℝ) = 0)
      subst hn0; simp at hkn; norm_num at hkn
    have hL_ge : Real.logb 2 (k_n n) ≤ (treeDepth (k_n n) : ℝ) := by
      rw [treeDepth_def]; exact Nat.le_ceil _
    have h2L : k_n n ≤ (2 : ℝ) ^ (treeDepth (k_n n) : ℤ) := by
      have h1 : (2 : ℝ) ^ Real.logb 2 (k_n n) = k_n n :=
        Real.rpow_logb zero_lt_two one_lt_two.ne' (zero_lt_one.trans hkn)
      rw [← Real.rpow_intCast, Int.cast_natCast]
      exact h1.symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hL_ge)
    have hpcell_le : p_cell n ≤ (2 * k_n n)⁻¹ := by
      dsimp only [p_cell]
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg_one, ← mul_inv]
      exact inv_anti₀ (by positivity) (by linarith)
    have hk_eq : (2 * k_n n)⁻¹ = Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ)) := by
      dsimp only [k_n]; field_simp [hn_pos.ne']
    have hpcell_half : p_cell n ≤ 1 / 2 := by
      have h1 : p_cell n ≤ (2 * 1)⁻¹ := hpcell_le.trans (inv_anti₀ (by positivity) (by linarith))
      linarith
    have hpcell_nn : 0 ≤ p_cell n := by dsimp only [p_cell]; positivity
    have hexp_ge : Real.exp (-(2 * (n : ℝ) * p_cell n)) ≤ (1 - p_cell n) ^ n := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le
        (real_exp_neg_two_mul_le_one_sub hpcell_nn hpcell_half) n
      rwa [← Real.exp_nat_mul, show (n : ℝ) * (-2 * p_cell n) = -(2 * (n : ℝ) * p_cell n) by
        ring] at hpow
    have hexp_log : (Real.log (n : ℝ))⁻¹ ≤ Real.exp (-(2 * (n : ℝ) * p_cell n)) := by
      rw [show (Real.log (n : ℝ))⁻¹ = Real.exp (-Real.log (Real.log (n : ℝ))) by
        rw [Real.exp_neg, Real.exp_log (by linarith : 0 < Real.log (n : ℝ))]]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (n : ℝ) * p_cell n ≤ Real.log (Real.log (n : ℝ)) / 2 := by
        calc
          (n : ℝ) * p_cell n ≤ (n : ℝ) * (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hpcell_le.trans_eq hk_eq) hn_pos.le
          _ = Real.log (Real.log (n : ℝ)) / 2 := by field_simp [hn_pos.ne']
      linarith
    have hkn_neg2 : k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) =
        (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ 2 := by
      rw [hlogb_eq n, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← inv_pow]
      congr 1; dsimp only [k_n]; field_simp [hn_pos.ne']
    rw [hkn_neg2]
    have hlog_bd : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
      real_log_le_four_rpow_quarter hn_pos
    have hloglog_bd : Real.log (Real.log (n : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hlog_bd
    have hden_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 := by positivity
    have hden_le : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 ≤
        64 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hsq : Real.log (Real.log (n : ℝ)) ^ 2 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hloglog_bd 2
      have hmul : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 ≤
          (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        mul_le_mul hlog_bd hsq (sq_nonneg _) (by positivity)
      refine hmul.trans_eq ?_
      have hr : (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [sq, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      linarith [hr]
    calc
      (1 / 64 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)
          = (n : ℝ) ^ 2 / (64 * (n : ℝ) ^ (3 / 4 : ℝ)) := by
            have hrpos : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
            have heq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            rw [Real.rpow_two] at heq; rw [heq]; field_simp [hrpos.ne']
      _ ≤ (n : ℝ) ^ 2 / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      _ = (Real.log (n : ℝ))⁻¹ / (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ 2 := by
            field_simp [hn_pos.ne']
      _ ≤ (1 - p_cell n) ^ n / (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (hexp_log.trans hexp_ge) (sq_nonneg _)
  have hbias_lb : ∀ n : ℕ,
      (1 / 2 : ℝ) * (1 - p_cell n) ^ n ≤
        rfSquaredBias 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB prob S
          (rfUnifEnsembleWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB) ∧
      (1 / 2 : ℝ) * (1 - p_cell n) ^ n ≤
        rfSquaredBias 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB prob S
          (rfClusterMergedWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB) := fun n ↦ by
    have hdisj := pairwise_disjoint_twoClusterBox (p := 1) one_pos
    refine ⟨?_, ?_⟩
    · refine theorem3_empty_cell_lower_bound n (treeDepth (k_n n))
        (rfUnifEnsembleWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB)
        (fun θ i ↦ measurable_rfUnifEnsembleWeight twoClusterA twoClusterB θ i)
        (fun zStar D θ ↦ ?_) (fun zStar hz1 hz2 D hD hnone i ↦ ?_)
      · refine ⟨fun i ↦ (bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i).1, ?_⟩
        classical
        simp_rw [rfUnifEnsembleWeight_def, rfEnsembleWeight_def]
        by_cases hex : ∃ t₀ : Fin 2, zStar.2 ∈ unifClusterBox (p := 1) twoClusterA twoClusterB t₀
        · rcases hex with ⟨t₀, ht₀⟩
          have hsum : ∀ i : Fin n,
              (∑ t : Fin 2, rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t))
                (unifClusterBox twoClusterA twoClusterB t)
                (dyadicCell (fun _ ↦ twoClusterA t) (fun _ ↦ twoClusterB t - twoClusterA t)
                  (splitCount θ) zStar.2) zStar.2 i) =
              rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t₀))
                (unifClusterBox twoClusterA twoClusterB t₀)
                (dyadicCell (fun _ ↦ twoClusterA t₀) (fun _ ↦ twoClusterB t₀ - twoClusterA t₀)
                  (splitCount θ) zStar.2) zStar.2 i := fun i ↦ by
            rw [Finset.sum_eq_single t₀]
            · intro t _ hne
              have hnot : zStar.2 ∉ unifClusterBox (p := 1) twoClusterA twoClusterB t :=
                Set.disjoint_right.mp (hdisj hne) ht₀
              rw [rfClusterWeight_def]; simp [hnot]
            · intro h; exact absurd (Finset.mem_univ t₀) h
          simp_rw [hsum, rfClusterWeight_def, rfClusterCellCount_def]
          exact weight_sum_le_one_of_eq (fun _ ↦ rfl)
        · push Not at hex
          have h0 : ∀ i : Fin n,
              (∑ t : Fin 2, rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t))
                (unifClusterBox twoClusterA twoClusterB t)
                (dyadicCell (fun _ ↦ twoClusterA t) (fun _ ↦ twoClusterB t - twoClusterA t)
                  (splitCount θ) zStar.2) zStar.2 i) = 0 := fun i ↦
            Finset.sum_eq_zero fun t _ ↦ by rw [rfClusterWeight_def]; simp [hex t]
          simp [h0]
      · have hz_not0 : zStar.2 ∉ unifClusterBox (p := 1) twoClusterA twoClusterB 0 := by
          rw [unifClusterBox_def, Set.mem_univ_pi]; push Not; refine ⟨0, ?_⟩
          norm_num [twoClusterA_def, twoClusterB_def]; intro _; linarith [hz2.1]
        rw [rfUnifEnsembleWeight_def, rfEnsembleWeight_def, Fin.sum_univ_two,
          rfClusterWeight_def, rfClusterWeight_def]
        simp only [hz_not0, false_and, and_false, ↓reduceIte, zero_add]
        have hnot : ¬ ((D i).1 = 1 ∧ zStar.2 ∈ unifClusterBox (p := 1) twoClusterA twoClusterB 1 ∧
            (D i).2 ∈ unifClusterBox (p := 1) twoClusterA twoClusterB 1 ∧
            (D i).2 ∈ dyadicCell (fun _ ↦ twoClusterA 1) (fun _ ↦ twoClusterB 1 - twoClusterA 1)
              (splitCount (fun _ : Fin (treeDepth (k_n n)) ↦ (0 : Fin 1))) zStar.2) := by
          intro h; refine hnone i ⟨h.1, ?_⟩
          have hsc : splitCount (fun _ : Fin (treeDepth (k_n n)) ↦ (0 : Fin 1)) =
              fun _ ↦ treeDepth (k_n n) := funext fun j ↦ by
            rw [Subsingleton.elim j 0, splitCount_def]; simp
          rw [hsc, show twoClusterB 1 - twoClusterA 1 = 1 / 2 by
              norm_num [twoClusterA_def, twoClusterB_def],
            show twoClusterA 1 = 1 by simp [twoClusterA_def]] at h
          exact h.2.2.2
        classical
        rw [ite_eq_right_iff]
        intro h
        exact absurd ⟨of_decide_eq_true h.1, h.2⟩ hnot
    · refine theorem3_empty_cell_lower_bound n (treeDepth (k_n n))
        (rfClusterMergedWeight 2 n 1 (treeDepth (k_n n)) twoClusterA twoClusterB)
        (fun θ i ↦ measurable_rfClusterMergedWeight twoClusterA twoClusterB θ i)
        (fun zStar D θ ↦ ?_) (fun zStar hz1 hz2 D hD hnone i ↦ ?_)
      · classical
        refine ⟨fun i ↦ by rw [rfClusterMergedWeight_def]; exact (bdd_rfMergedWeight _ _ i).1, ?_⟩
        simp_rw [rfClusterMergedWeight_def, rfMergedWeight_def, rfCellCount_def]
        exact weight_sum_le_one_of_eq (fun _ ↦ rfl)
      · rw [rfClusterMergedWeight_def, rfMergedWeight_def, hz1,
          show twoClusterB 1 - twoClusterA 1 = 1 / 2 by
            norm_num [twoClusterA_def, twoClusterB_def],
          show twoClusterA 1 = 1 by simp [twoClusterA_def]]
        have hsc : splitCount (fun _ : Fin (treeDepth (k_n n)) ↦ (0 : Fin 1)) =
            fun _ ↦ treeDepth (k_n n) := funext fun j ↦ by
          rw [Subsingleton.elim j 0, splitCount_def]; simp
        rw [hsc]
        have hnot : (D i).2 ∉
            dyadicCell (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ treeDepth (k_n n)) zStar.2 := by
          intro hmem
          by_cases hdi : (D i).1 = 1
          · exact hnone i ⟨hdi, hmem⟩
          · have hdi0 : (D i).1 = 0 :=
              Fin.ext (by have := (D i).1.isLt; have := Fin.val_ne_of_ne hdi; omega)
            have hD0 := hD i
            rw [hdi0] at hD0
            norm_num [twoClusterA_def, twoClusterB_def] at hD0
            rw [dyadicCell_def, Set.mem_univ_pi] at hmem
            have hsub := dyadicInterval_subset_Ioc (a := (1 : ℝ)) (ω := 1 / 2) (by norm_num)
              (treeDepth (k_n n)) ((zStar.2 0 - 1) / (1 / 2)) (hmem 0)
            linarith [hsub.1, hD0.2]
        classical
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
  refine ⟨hk1, hk_div, hprob_log, hdom, hbias_lb, fun ε hε ↦ ?_⟩
  have hev_rate : ∀ᶠ n in atTop,
      (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) <
        2 * (1 - p_cell n) ^ n := by
    have hε_bd : ∀ᶠ n in atTop, 1 + ε n < 2 :=
      (hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun n hn ↦ by linarith
    have hdom2 : ∀ᶠ n in atTop,
        1 < (1 - p_cell n) ^ n / k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
      hdom.eventually_gt_atTop 1
    filter_upwards [hk1, hε_bd, hdom2] with n hkn h1ε hrat
    have hrpos : 0 < k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans hkn) _
    have hlt1 : k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) < (1 - p_cell n) ^ n :=
      (one_lt_div hrpos).mp hrat
    nlinarith
  filter_upwards [hev_rate] with n hrate
  have hS1 : (S.card : ℝ) = 1 := by simp [S]
  rw [hS1]
  have hlb := hbias_lb n
  have hp_le1 : p_cell n ≤ 1 := by
    dsimp only [p_cell]
    exact zpow_le_one_of_nonpos₀ one_le_two (by omega)
  have hpow_nn : 0 ≤ (1 - p_cell n) ^ n := pow_nonneg (sub_nonneg.mpr hp_le1) n
  constructor <;> linarith

end Theorem3Counterexample

end Papers.arxiv_2106_02589
