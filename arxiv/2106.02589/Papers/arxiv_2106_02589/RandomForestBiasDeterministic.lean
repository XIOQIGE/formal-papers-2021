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

public import Papers.arxiv_2106_02589.RandomForestBiasDeterministicEngine
public import Papers.arxiv_2106_02589.RandomForestBias

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Centered Random Forest Bias under Deterministic Equal Cluster Counts (`arXiv:2106.02589`)

Complements `RandomForestBiasPrelims` (`trainingDataMeasure`, i.e., the i.i.d. equal-weight
`K`-cluster mixture matching `main.tex:370` and Appendices A.7--A.8) by formalizing the
deterministic equal-cluster-count sampling model (`n_t = m`, `n = K * m`, `detTrainingDataMeasure`,
`main.tex:368`) and proving Theorems 3 & 5 under `detTrainingDataMeasure`:

* `detCellErr`: Poisson--Binomial Chernoff + diagonal error
  `(1 + errChernoff N₀) * (1 + 4 / N₀) - 1`.
* `det_integral_training_nonempty_coord_le` & `det_integral_training_empty_coord_le`.
* `detRfNonemptySquaredBias_le_of_cell_bounds` & `detRfSquaredBias_le_of_cell_bounds`.
* `detRfNonempty_asymptotic_of_cell` & `detRfSquaredBias_asymptotic_of_cell`.
  (Theorems 3 & 5 under `detTrainingDataMeasure` are in `RandomForestBiasDeterministicTheorems`.)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Local Helpers and Deterministic Cell Error Term -/

section HelpersAndError

private lemma det_integrable_prod_W_mul_Δ {n K p : ℕ}
    {DMeas : Measure (Fin n → Fin K × (Fin p → ℝ))} [IsFiniteMeasure DMeas]
    {w₁ w₂ : (Fin n → Fin K × (Fin p → ℝ)) → ℝ} {Δ : Fin K × (Fin p → ℝ) → ℝ}
    {i₁ i₂ : Fin n} {M_x : ℝ}
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) (hΔ : Measurable Δ)
    (hb₁ : ∀ D, 0 ≤ w₁ D ∧ w₁ D ≤ 1) (hb₂ : ∀ D, 0 ≤ w₂ D ∧ w₂ D ≤ 1)
    (hD_bdd : ∀ᵐ D ∂DMeas, ∀ i : Fin n, |Δ (D i)| ≤ M_x) :
    Integrable (fun D ↦ w₁ D * w₂ D * Δ (D i₁) * Δ (D i₂)) DMeas := by
  refine Integrable.of_bound
    ((((hw₁.mul hw₂).mul (hΔ.comp (measurable_pi_apply i₁))).mul
      (hΔ.comp (measurable_pi_apply i₂))).aestronglyMeasurable) (M_x ^ 2) ?_
  filter_upwards [hD_bdd] with D hD
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (hb₁ D).1, abs_of_nonneg (hb₂ D).1]
  have hw12 : w₁ D * w₂ D ≤ 1 :=
    (mul_le_of_le_one_left (hb₂ D).1 (hb₁ D).2).trans (hb₂ D).2
  have hM_nn : 0 ≤ M_x := (abs_nonneg _).trans (hD i₁)
  have h12 : |Δ (D i₁)| * |Δ (D i₂)| ≤ M_x ^ 2 :=
    (mul_le_mul (hD i₁) (hD i₂) (abs_nonneg _) hM_nn).trans_eq (sq M_x).symm
  calc
    w₁ D * w₂ D * |Δ (D i₁)| * |Δ (D i₂)|
        = (w₁ D * w₂ D) * (|Δ (D i₁)| * |Δ (D i₂)|) := by ring
    _ ≤ 1 * M_x ^ 2 := mul_le_mul hw12 h12 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = M_x ^ 2 := one_mul _

private lemma det_integrable_nonneg_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {B : ℝ} (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hle : ∀ᵐ x ∂μ, f x ≤ B) : Integrable f μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable (max B 0) ?_
  filter_upwards [hle] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
  exact hx.trans (le_max_left B 0)

private lemma det_measurable_coord_diff {K m p : ℕ} (i : Fin (K * m)) (j : Fin p) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
      (q.2 i).2 j - q.1.2 j :=
  ((measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply i).comp
    measurable_snd))).sub ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))

private lemma det_one_sub_sum_avg_weight_bounds {K n p L : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsProbabilityMeasure Pθ]
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    {E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop}
    {zStar : Fin K × (Fin p → ℝ)}
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (D : Fin n → Fin K × (Fin p → ℝ)) :
    (1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ =
      ∫ θ : Fin L → Fin p, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ) ∧
    (0 ≤ 1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ ∧
      1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ ≤ 1) := by
  classical
  have hw_ite : ∀ θ D' i, W zStar D' θ i =
      if E θ zStar (D' i)
      then ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D' k)).card : ℝ)⁻¹
      else 0 := fun θ D' i ↦ (hW_eq θ D' i).trans (rfIndicatorCellWeight_eq_ite _ D' i)
  have heq : 1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ =
      ∫ θ : Fin L → Fin p, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ := by
    have hconst : (1 : ℝ) = ∫ _ : Fin L → Fin p, (1 : ℝ) ∂Pθ := by simp [probReal_univ]
    rw [← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    conv_lhs => lhs; rw [hconst]
    exact (integral_sub (integrable_const 1) Integrable.of_finite).symm
  have hval : ∀ θ : Fin L → Fin p, 1 - ∑ i : Fin n, W zStar D θ i =
      if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0 :=
    fun θ ↦ one_sub_weight_sum_of_eq (hw_ite θ D)
  have h0 : 0 ≤ ∫ θ : Fin L → Fin p, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ :=
    integral_nonneg fun θ ↦ by rw [hval θ]; split_ifs <;> positivity
  have h1 : ∫ θ : Fin L → Fin p, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ ≤ 1 := by
    simpa using integral_mono (Integrable.of_finite : Integrable _ Pθ) (integrable_const (1 : ℝ))
      fun θ ↦ by rw [hval θ]; split_ifs <;> norm_num
  exact ⟨heq, ⟨by rwa [heq], by rwa [heq]⟩⟩

private lemma det_young_sq_sub_le {δ A B : ℝ} (hδ : 0 < δ) :
    (A - B) ^ 2 ≤ (1 + δ) * A ^ 2 + (1 + δ⁻¹) * B ^ 2 := by
  have h1 : 0 ≤ (δ * A + B) ^ 2 := sq_nonneg _
  have h2 : δ * ((1 + δ) * A ^ 2 + (1 + δ⁻¹) * B ^ 2 - (A - B) ^ 2) = (δ * A + B) ^ 2 := by
    field_simp [hδ.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (h2.symm ▸ h1) hδ]

private lemma det_pmin_ge_div_two_mul {k pmin c_p : ℝ} (hc : 0 < c_p) (hk : 1 < k)
    (hpmin : c_p * (2 : ℝ) ^ (-(treeDepth k : ℤ)) ≤ pmin) :
    c_p / (2 * k) ≤ pmin := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hceil_lt : (treeDepth k : ℝ) < Real.logb 2 k + 1 := by
    rw [treeDepth_def]
    exact Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hk.le)
  have hpow_lt : (2 : ℝ) ^ (treeDepth k : ℤ) < 2 * k := by
    have h1 : (2 : ℝ) ^ (treeDepth k : ℝ) < (2 : ℝ) ^ (Real.logb 2 k + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hceil_lt
    have h2 : (2 : ℝ) ^ (Real.logb 2 k + 1) = 2 * k := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one,
        Real.rpow_logb zero_lt_two one_lt_two.ne' hk_pos]
      ring
    rw [← Real.rpow_intCast, Int.cast_natCast]
    exact h1.trans_eq h2
  have hinv : (2 * k)⁻¹ ≤ (2 : ℝ) ^ (-(treeDepth k : ℤ)) := by
    rw [_root_.zpow_neg]
    exact inv_anti₀ (by positivity) hpow_lt.le
  calc
    c_p / (2 * k) = c_p * (2 * k)⁻¹ := div_eq_mul_inv _ _
    _ ≤ c_p * (2 : ℝ) ^ (-(treeDepth k : ℤ)) := mul_le_mul_of_nonneg_left hinv hc.le
    _ ≤ pmin := hpmin

/-- Combined Poisson--Binomial Chernoff + diagonal finite-sample error factor at
`N₀ = (K * m) * pmin`. -/
@[nolint defsWithUnderscore]
def detCellErr (N₀ : ℝ) : ℝ :=
  (1 + errChernoff N₀) * (1 + 4 / N₀) - 1

lemma detCellErr_def (N₀ : ℝ) :
    detCellErr N₀ = (1 + errChernoff N₀) * (1 + 4 / N₀) - 1 := by rfl

lemma detCellErr_nonneg {N₀ : ℝ} (hN : 16 ≤ N₀) : 0 ≤ detCellErr N₀ := by
  have he := errChernoff_nonneg hN
  have h4 : 0 ≤ 4 / N₀ := div_nonneg (by norm_num) (by linarith)
  rw [detCellErr_def]
  nlinarith

lemma tendsto_detCellErr_atTop :
    Tendsto detCellErr atTop (nhds 0) := by
  have h1 : Tendsto (fun N₀ : ℝ ↦ 1 + errChernoff N₀) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_errChernoff_zero
  have h2 : Tendsto (fun N₀ : ℝ ↦ 1 + 4 / N₀) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  have hmul : Tendsto (fun N₀ : ℝ ↦ (1 + errChernoff N₀) * (1 + 4 / N₀) - 1)
      atTop (nhds (1 * 1 - 1)) := (h1.mul h2).sub tendsto_const_nhds
  rw [show detCellErr = fun N₀ ↦ (1 + errChernoff N₀) * (1 + 4 / N₀) - 1 from
    funext detCellErr_def]
  simpa using hmul

private lemma tendsto_det_N0_atTop {K : ℕ} (_hK : 0 < K) {k_m pmin : ℕ → ℝ} {c_p : ℝ}
    (hc : 0 < c_p) (hk : ∀ m, 1 < k_m m)
    (hpmin : ∀ m, c_p * (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ)) ≤ pmin m)
    (hlim : Tendsto (fun m : ℕ ↦ k_m m / ((K * m : ℕ) : ℝ)) atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ ((K * m : ℕ) : ℝ) * pmin m) atTop atTop := by
  have hgt : ∀ᶠ m in atTop, (0 : ℝ) < k_m m / ((K * m : ℕ) : ℝ) :=
    (eventually_ge_atTop (1 : ℕ)).mono fun m hm ↦ by
      have hkpos : 0 < k_m m := zero_lt_one.trans (hk m)
      have hKm : (0 : ℝ) < ((K * m : ℕ) : ℝ) := by positivity
      exact div_pos hkpos hKm
  have hinv := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
    hgt).inv_tendsto_nhdsGT_zero
  have hdiv_top : Tendsto (fun m : ℕ ↦ ((K * m : ℕ) : ℝ) / k_m m) atTop atTop :=
    hinv.congr' (Eventually.of_forall fun m ↦ by simp)
  have hmul_top : Tendsto (fun m : ℕ ↦ (c_p / 2) * (((K * m : ℕ) : ℝ) / k_m m)) atTop atTop :=
    (tendsto_const_nhds (x := c_p / 2)).pos_mul_atTop (by positivity) hdiv_top
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℕ)).mono fun m _ ↦ ?_) hmul_top
  have hlb := det_pmin_ge_div_two_mul hc (hk m) (hpmin m)
  have hKm_nn : (0 : ℝ) ≤ ((K * m : ℕ) : ℝ) := Nat.cast_nonneg _
  calc
    (c_p / 2) * (((K * m : ℕ) : ℝ) / k_m m) = ((K * m : ℕ) : ℝ) * (c_p / (2 * k_m m)) := by ring
    _ ≤ ((K * m : ℕ) : ℝ) * pmin m := mul_le_mul_of_nonneg_left hlb hKm_nn

end HelpersAndError

/-! ### Section 2: Coordinate-Wise Deterministic Training Data Bounds -/

section CoordinateTrainingBounds

/-- Non-empty-cell coordinate-wise expectation bound under `detTrainingDataMeasure K m p`. -/
lemma det_integral_training_nonempty_coord_le {K m p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (zStar : Fin K × (Fin p → ℝ)) (j : Fin p)
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z})
    {pmin Cw : ℝ} (hpmin : 0 < pmin) (hCw : 0 ≤ Cw)
    (hN : 16 ≤ ((K * m : ℕ) : ℝ) * pmin)
    (hp_lb : ∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z})
    (hL1 : ∀ θ,
      ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
          ∂(clusterPointMeasure K p a b) ≤
        (clusterPointMeasure K p a b).real {z | E θ zStar z} * Cw *
          (2 : ℝ) ^ (-(splitCount θ j : ℤ)))
    (hL2 : ∀ θ z, E θ zStar z →
      |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) :
    ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
        (∑ i : Fin (K * m),
          (∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) *
            ((D i).2 j - zStar.2 j)) ^ 2
        ∂(detTrainingDataMeasure K m p a b) ≤
      (1 + detCellErr (((K * m : ℕ) : ℝ) * pmin)) * Cw ^ 2 *
        (1 - 3 * (prob j : ℝ) / 4) ^ L := by
  classical
  let n : ℕ := K * m
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := detTrainingDataMeasure K m p a b
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  have hW_ite : ∀ θ D i, W zStar D θ i =
      if E θ zStar (D i)
      then ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D k)).card : ℝ)⁻¹
      else 0 := fun θ D i ↦ (hW_eq θ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  let Δ : (Fin K × (Fin p → ℝ)) → ℝ := fun z ↦ z.2 j - zStar.2 j
  let w : (Fin n → Fin K × (Fin p → ℝ)) → Fin n → ℝ := fun D i ↦ ∫ θ, W zStar D θ i ∂Pθ
  let M_x : ℝ := 1 + (Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|) +
    |zStar.2 j|
  have hM_nonneg : 0 ≤ M_x := by
    have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t| :=
      (le_max_of_le_left (abs_nonneg _)).trans
        (Finset.le_sup' (fun t : Fin K ↦ max |a t| |b t|) (Finset.mem_univ (0 : Fin K)))
    positivity
  have hRow_bdd : ∀ t : Fin K, ∀ᵐ z ∂detClusterRowMeasure K p a b t, |Δ z| ≤ M_x := fun t ↦ by
    filter_upwards [detClusterRowMeasure_ae_mem_Ioo hab t] with z hz
    have ha := abs_coord_le_sup_of_mem_Ioo hz.2 j
    calc
      |Δ z| = |z.2 j - zStar.2 j| := rfl
      _ ≤ |z.2 j| + |zStar.2 j| := abs_sub _ _
      _ ≤ M_x := by dsimp only [M_x]; linarith
  have hD_bdd : ∀ᵐ D ∂DMeas, ∀ i : Fin n, |Δ (D i)| ≤ M_x := by
    filter_upwards [detTrainingDataMeasure_ae_mem_Ioo hab] with D hD i
    have ha := abs_coord_le_sup_of_mem_Ioo (hD i).2 j
    calc
      |Δ (D i)| = |(D i).2 j - zStar.2 j| := rfl
      _ ≤ |(D i).2 j| + |zStar.2 j| := abs_sub _ _
      _ ≤ M_x := by dsimp only [M_x]; linarith
  have hW_measD : ∀ θ i, Measurable fun D ↦ W zStar D θ i := fun θ i ↦ by
    have hEm : ∀ k : Fin n, MeasurableSet {D : Fin n → Fin K × (Fin p → ℝ) | E θ zStar (D k)} :=
      fun k ↦ (hE_meas θ).preimage (measurable_pi_apply k)
    have heq : (fun D ↦ W zStar D θ i) = fun D ↦
        if E θ zStar (D i)
        then ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D k)).card : ℝ)⁻¹
        else 0 := funext fun D ↦ hW_ite θ D i
    rw [heq]
    have hcard : Measurable fun D : Fin n → Fin K × (Fin p → ℝ) ↦
        ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D k)).card : ℝ) := by
      have hc : (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
          ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D k)).card : ℝ)) =
          fun D ↦ ∑ k : Fin n, if E θ zStar (D k) then (1 : ℝ) else 0 := by
        ext D; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [hc]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.ite (hEm k) measurable_const measurable_const
    exact Measurable.ite (hEm i) hcard.inv measurable_const
  have hW_le1 : ∀ θ D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1 := fun θ D i ↦ by
    refine ⟨weight_nonneg_of_eq (hW_ite θ D) i, ?_⟩
    have hs := weight_sum_le_one_of_eq (hW_ite θ D)
    have hle : W zStar D θ i ≤ ∑ k : Fin n, W zStar D θ k :=
      Finset.single_le_sum (fun k _ ↦ weight_nonneg_of_eq (hW_ite θ D) k) (Finset.mem_univ i)
    exact hle.trans hs
  have hw_eq_sum : ∀ D i, w D i = ∑ θ : Fin L → Fin p, Pθ.real {θ} * W zStar D θ i := fun D i ↦ by
    dsimp only [w]
    rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ)]
    simp_rw [smul_eq_mul]
  have hw_meas : ∀ i, Measurable fun D ↦ w D i := fun i ↦ by
    rw [show (fun D ↦ w D i) = fun D ↦ ∑ θ : Fin L → Fin p, Pθ.real {θ} * W zStar D θ i from
      funext fun D ↦ hw_eq_sum D i]
    exact Finset.measurable_sum Finset.univ fun θ _ ↦ (hW_measD θ i).const_mul _
  have hw_le1 : ∀ D i, 0 ≤ w D i ∧ w D i ≤ 1 := fun D i ↦ by
    have hnonneg : 0 ≤ w D i := integral_nonneg fun θ ↦ (hW_le1 θ D i).1
    have hle : w D i ≤ 1 := by
      have hi : w D i ≤ ∫ _ : Fin L → Fin p, (1 : ℝ) ∂Pθ :=
        integral_mono (Integrable.of_finite : Integrable _ Pθ)
          (integrable_const _) fun θ ↦ (hW_le1 θ D i).2
      simpa using hi
    exact ⟨hnonneg, hle⟩
  have hΔ_meas : Measurable Δ := (measurable_pi_apply j).comp measurable_snd |>.sub_const _
  have hint_prod : ∀ i₁ i₂ : Fin n,
      Integrable (fun D ↦ w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂)) DMeas := fun i₁ i₂ ↦
    det_integrable_prod_W_mul_Δ (hw_meas i₁) (hw_meas i₂) hΔ_meas
      (fun D ↦ hw_le1 D i₁) (fun D ↦ hw_le1 D i₂) hD_bdd
  have hexp_sq :
      (fun D ↦ (∑ i : Fin n, w D i * Δ (D i)) ^ 2) =
        fun D ↦ ∑ i₁ : Fin n, ∑ i₂ : Fin n, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) := by
    ext D
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
  rw [hexp_sq, integral_finsetSum Finset.univ fun i₁ _ ↦
      integrable_finsetSum Finset.univ fun i₂ _ ↦ hint_prod i₁ i₂]
  have hsplit_sum :
      (∑ i₁ : Fin n, ∫ D, ∑ i₂ : Fin n, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) =
        (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) +
        (∑ i₀ : Fin n, ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) := by
    have hrow : ∀ i₁ : Fin n,
        (∫ D, ∑ i₂ : Fin n, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) =
          (∑ i₂ ∈ Finset.univ.erase i₁,
            ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) +
          ∫ D, w D i₁ ^ 2 * Δ (D i₁) ^ 2 ∂DMeas := fun i₁ ↦ by
      rw [integral_finsetSum Finset.univ fun i₂ _ ↦ hint_prod i₁ i₂,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), add_comm]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun D ↦ by ring)
    simp_rw [hrow, Finset.sum_add_distrib]
  rw [hsplit_sum]
  have hint_splitCount :
      ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) =
        (1 - 3 * (prob j : ℝ) / 4) ^ L := by
    have h1 := integral_two_pow_neg_two_mul_splitCount L prob hprob j
    have h2 : ∫ θ : Fin L → Fin p, (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) ∂Pθ =
        ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := by
      rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ)]
      simp_rw [smul_eq_mul]
    exact h2.symm.trans h1
  let N₀ : ℝ := (n : ℝ) * pmin
  have herr_nn : 0 ≤ 1 + errChernoff N₀ := by linarith [errChernoff_nonneg hN]
  have h_offdiag_sum :
      (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) ≤
        (1 + errChernoff N₀) * Cw ^ 2 * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
    have hexp_w : ∀ i₁ i₂,
        (fun D ↦ w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂)) =
        fun D ↦ ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p,
          (Pθ.real {θ} * Pθ.real {θ'}) *
            (W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂)) := fun i₁ i₂ ↦ by
      ext D
      rw [hw_eq_sum D i₁, hw_eq_sum D i₂, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun θ' _ ↦ by ring
    have hint_θ : ∀ i₁ i₂ θ θ',
        Integrable (fun D ↦ W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂)) DMeas :=
      fun i₁ i₂ θ θ' ↦ det_integrable_prod_W_mul_Δ (hW_measD θ i₁) (hW_measD θ' i₂) hΔ_meas
        (fun D ↦ hW_le1 θ D i₁) (fun D ↦ hW_le1 θ' D i₂) hD_bdd
    have hswap :
        (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) =
        ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p, (Pθ.real {θ} * Pθ.real {θ'}) *
          (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
            ∫ D, W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) := by
      have hterm_eq : ∀ i₁ i₂,
          ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas =
            ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p, (Pθ.real {θ} * Pθ.real {θ'}) *
              ∫ D, W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas := fun i₁ i₂ ↦ by
        rw [hexp_w i₁ i₂, integral_finsetSum Finset.univ fun θ _ ↦
          integrable_finsetSum Finset.univ fun θ' _ ↦ (hint_θ i₁ i₂ θ θ').const_mul _]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun θ' _ ↦ (hint_θ i₁ i₂ θ θ').const_mul _]
        exact Finset.sum_congr rfl fun θ' _ ↦ integral_const_mul _ _
      have hswap1 : ∀ i₁ : Fin n,
          (∑ i₂ ∈ Finset.univ.erase i₁, ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p,
            (Pθ.real {θ} * Pθ.real {θ'}) *
              ∫ D, W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) =
          ∑ θ : Fin L → Fin p, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ θ' : Fin L → Fin p,
            (Pθ.real {θ} * Pθ.real {θ'}) *
              ∫ D, W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hterm_eq, hswap1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      have hswap2 : ∀ g : Fin n → Fin n → (Fin L → Fin p) → ℝ,
          (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ θ' : Fin L → Fin p, g i₁ i₂ θ') =
          ∑ θ' : Fin L → Fin p, ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, g i₁ i₂ θ' := by
        intro g
        have hswap2a : ∀ i₁ : Fin n,
            (∑ i₂ ∈ Finset.univ.erase i₁, ∑ θ' : Fin L → Fin p, g i₁ i₂ θ') =
            ∑ θ' : Fin L → Fin p, ∑ i₂ ∈ Finset.univ.erase i₁, g i₁ i₂ θ' :=
          fun _ ↦ Finset.sum_comm
        simp_rw [hswap2a]
        exact Finset.sum_comm
      rw [hswap2]
      refine Finset.sum_congr rfl fun θ' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]
    have hθθ' : ∀ θ θ' : Fin L → Fin p,
        ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∫ D, W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas ≤
          (1 + errChernoff N₀) * Cw ^ 2 *
            ((2 : ℝ) ^ (-(splitCount θ j : ℤ)) * (2 : ℝ) ^ (-(splitCount θ' j : ℤ))) :=
      fun θ θ' ↦ det_offdiag_sum_theta_le hab zStar j (fun D ↦ W zStar D θ)
        (fun D ↦ W zStar D θ') (E θ zStar) (E θ' zStar) (hW_eq θ) (hW_eq θ') (hE_meas θ)
        (hE_meas θ') hM_nonneg hRow_bdd hD_bdd (hW_measD θ) (hW_measD θ')
        (hW_le1 θ) (hW_le1 θ') hpmin hCw (by positivity) (by positivity) hN
        (hp_lb θ) (hp_lb θ') (hL1 θ) (hL1 θ')
    have hsum_bd :
        (∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p, (Pθ.real {θ} * Pθ.real {θ'}) *
          (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
            ∫ D, W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas)) ≤
        ((1 + errChernoff N₀) * Cw ^ 2) *
          (∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 := by
      calc
        ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p, (Pθ.real {θ} * Pθ.real {θ'}) *
            (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
              ∫ D, W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas)
            ≤ ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p, (Pθ.real {θ} * Pθ.real {θ'}) *
                ((1 + errChernoff N₀) * Cw ^ 2 *
                  ((2 : ℝ) ^ (-(splitCount θ j : ℤ)) * (2 : ℝ) ^ (-(splitCount θ' j : ℤ)))) :=
              Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun θ' _ ↦
                mul_le_mul_of_nonneg_left (hθθ' θ θ') (by positivity)
        _ = ((1 + errChernoff N₀) * Cw ^ 2) *
              (∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 := by
              conv_rhs => rhs; rw [sq, Finset.sum_mul]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun θ _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun θ' _ ↦ by ring
    have hsq :
        (∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 ≤
          (1 - 3 * (prob j : ℝ) / 4) ^ L := by
      rw [← hint_splitCount]
      have hcs := integral_mul_le_sqrt_mul_sqrt (P := Pθ)
        (f := fun θ : Fin L → Fin p ↦ (2 : ℝ) ^ (-(splitCount θ j : ℤ)))
        (g := fun _ ↦ (1 : ℝ)) Integrable.of_finite (integrable_const _) Integrable.of_finite
      have hI1 : ∫ θ : Fin L → Fin p, (2 : ℝ) ^ (-(splitCount θ j : ℤ)) ∂Pθ =
          ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
        rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ)]
        simp_rw [smul_eq_mul]
      have hI2 : ∫ θ : Fin L → Fin p, ((2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 ∂Pθ =
          ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := by
        have hpow : ∀ θ : Fin L → Fin p,
            ((2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 =
              (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := fun θ ↦ by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
        simp_rw [hpow]
        rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ)]
        simp_rw [smul_eq_mul]
      have h1_int : ∫ _θ : Fin L → Fin p, (1 : ℝ) ^ 2 ∂Pθ = 1 := by
        simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
      simp only [mul_one] at hcs
      rw [hI1, hI2, h1_int, Real.sqrt_one, mul_one] at hcs
      have hnn : 0 ≤ ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) :=
        Finset.sum_nonneg fun θ _ ↦ mul_nonneg measureReal_nonneg (by positivity)
      calc
        (∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2
            ≤ (√(∑ θ : Fin L → Fin p,
                Pθ.real {θ} * (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))))) ^ 2 :=
              pow_le_pow_left₀ hnn hcs 2
        _ = ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) :=
              Real.sq_sqrt (Finset.sum_nonneg fun θ _ ↦ mul_nonneg measureReal_nonneg
                (by positivity))
    rw [hswap]
    exact hsum_bd.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg herr_nn (sq_nonneg Cw)))
  have h_diag_sum :
      (∑ i₀ : Fin n, ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) ≤
        (4 * (1 + errChernoff N₀) / N₀) * Cw ^ 2 * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
    have hcs_w : ∀ D i₀, w D i₀ ^ 2 ≤ ∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ := fun D i₀ ↦ by
      have hcs := integral_mul_le_sqrt_mul_sqrt (P := Pθ)
        (f := fun θ ↦ W zStar D θ i₀) (g := fun _ ↦ (1 : ℝ))
        Integrable.of_finite (integrable_const _) Integrable.of_finite
      have h1 : ∫ _ : Fin L → Fin p, (1 : ℝ) ^ 2 ∂Pθ = 1 := by
        simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
      simp only [mul_one] at hcs
      rw [h1, Real.sqrt_one, mul_one] at hcs
      calc
        w D i₀ ^ 2 ≤ (√(∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ)) ^ 2 :=
            pow_le_pow_left₀ (hw_le1 D i₀).1 hcs 2
        _ = ∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ :=
            Real.sq_sqrt (integral_nonneg fun θ ↦ sq_nonneg _)
    have hexp_sqW : ∀ D i₀,
        (∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ) * Δ (D i₀) ^ 2 =
          ∑ θ : Fin L → Fin p, Pθ.real {θ} * (W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2) := fun D i₀ ↦ by
      rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ _ ↦ by rw [smul_eq_mul]; ring
    have hint_θ_sq : ∀ i₀ θ, Integrable (fun D ↦ W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2) DMeas :=
      fun i₀ θ ↦ integrable_W_sq_mul_Δ_sq (hW_measD θ i₀) hΔ_meas (fun D ↦ hW_le1 θ D i₀) hD_bdd
    have hterm_diag : ∀ i₀ : Fin n,
        ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas ≤
          ∑ θ : Fin L → Fin p, Pθ.real {θ} *
            ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas := fun i₀ ↦ by
      have hint_lhs : Integrable (fun D ↦ w D i₀ ^ 2 * Δ (D i₀) ^ 2) DMeas :=
        (hint_prod i₀ i₀).congr (ae_of_all _ fun D ↦ by ring)
      have hint_rhs : Integrable (fun D ↦ ∑ θ : Fin L → Fin p,
          Pθ.real {θ} * (W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2)) DMeas :=
        integrable_finsetSum Finset.univ fun θ _ ↦ (hint_θ_sq i₀ θ).const_mul _
      have h1 : ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas ≤
          ∫ D, (∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ) * Δ (D i₀) ^ 2 ∂DMeas :=
        integral_mono hint_lhs (by simpa only [hexp_sqW] using hint_rhs) fun D ↦
          mul_le_mul_of_nonneg_right (hcs_w D i₀) (sq_nonneg _)
      refine h1.trans_eq ?_
      simp_rw [hexp_sqW]
      rw [integral_finsetSum Finset.univ fun θ _ ↦ (hint_θ_sq i₀ θ).const_mul _]
      refine Finset.sum_congr rfl fun θ _ ↦ integral_const_mul _ _
    have hswap_diag :
        (∑ i₀ : Fin n, ∑ θ : Fin L → Fin p, Pθ.real {θ} *
          ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) =
        ∑ θ : Fin L → Fin p, Pθ.real {θ} *
          (∑ i₀ : Fin n, ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ ↦ by rw [← Finset.mul_sum]
    have hθ_diag : ∀ θ : Fin L → Fin p,
        (∑ i₀ : Fin n, ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) ≤
          (4 * (1 + errChernoff N₀) / N₀) * Cw ^ 2 *
            (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := fun θ ↦ by
      have hpow : ((2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 =
          (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      have hcall := det_diag_sum_theta_le hab zStar j (fun D ↦ W zStar D θ) (E θ zStar)
        (hW_eq θ) (hE_meas θ) hM_nonneg hRow_bdd hD_bdd (hW_measD θ) (hW_le1 θ)
        hpmin hCw (by positivity) hN (hp_lb θ) (hL2 θ)
      exact hcall.trans_eq (by rw [hpow])
    calc
      ∑ i₀ : Fin n, ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas
          ≤ ∑ i₀ : Fin n, ∑ θ : Fin L → Fin p, Pθ.real {θ} *
              ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas :=
            Finset.sum_le_sum fun i₀ _ ↦ hterm_diag i₀
      _ = ∑ θ : Fin L → Fin p, Pθ.real {θ} *
            (∑ i₀ : Fin n, ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) := hswap_diag
      _ ≤ ∑ θ : Fin L → Fin p, Pθ.real {θ} *
            ((4 * (1 + errChernoff N₀) / N₀) * Cw ^ 2 *
              (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ)))) :=
            Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hθ_diag θ) measureReal_nonneg
      _ = (4 * (1 + errChernoff N₀) / N₀) * Cw ^ 2 *
            ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ by ring
      _ = (4 * (1 + errChernoff N₀) / N₀) * Cw ^ 2 * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
            rw [hint_splitCount]
  refine (add_le_add h_offdiag_sum h_diag_sum).trans_eq ?_
  rw [detCellErr_def]
  ring

/-- Empty-cell coordinate-wise expectation bound under `detTrainingDataMeasure K m p`:
`E[(1 - ∑_i w_i)^2 * (z* j)^2] ≤ (z* j)^2 * exp(-(K * m) * pmin)`. -/
lemma det_integral_training_empty_coord_le {K m p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (zStar : Fin K × (Fin p → ℝ)) (j : Fin p)
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z})
    {pmin : ℝ} (_hpmin : 0 ≤ pmin)
    (hp_lb : ∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z}) :
    ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
        ((1 - ∑ i : Fin (K * m),
          ∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) *
          zStar.2 j) ^ 2
        ∂(detTrainingDataMeasure K m p a b) ≤
      zStar.2 j ^ 2 * Real.exp (-((K * m : ℕ) : ℝ) * pmin) := by
  classical
  let n : ℕ := K * m
  let μ : Fin n → Measure (Fin K × (Fin p → ℝ)) := fun i ↦
    detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1
  have : ∀ i : Fin n, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_detClusterRowMeasure K p hab _
  let ZMeas := clusterPointMeasure K p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  let DMeas := detTrainingDataMeasure K m p a b
  have hDMeas : DMeas = Measure.pi μ := detTrainingDataMeasure_def K m p a b
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  have hW_ite : ∀ θ D i, W zStar D θ i =
      if E θ zStar (D i)
      then ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D k)).card : ℝ)⁻¹
      else 0 := fun θ D i ↦ (hW_eq θ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  have h1_sub : ∀ D,
      (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) =
        ∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ∂Pθ := fun D ↦
    (det_one_sub_sum_avg_weight_bounds (Pθ := Pθ) hW_eq D).1
  have hcs_emp : ∀ D,
      (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) ^ 2 ≤
        ∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ∂Pθ := fun D ↦ by
    rw [h1_sub D]
    have hcs := integral_mul_le_sqrt_mul_sqrt (P := Pθ)
      (f := fun θ ↦ 1 - ∑ i : Fin n, W zStar D θ i) (g := fun _ ↦ (1 : ℝ))
      Integrable.of_finite (integrable_const _) Integrable.of_finite
    have h1 : ∫ _ : Fin L → Fin p, (1 : ℝ) ^ 2 ∂Pθ = 1 := by simp
    rw [h1, Real.sqrt_one, mul_one] at hcs
    simp only [mul_one] at hcs
    have hval : ∀ θ, 1 - ∑ i : Fin n, W zStar D θ i =
        if ∀ i : Fin n, ¬ E θ zStar (D i) then 1 else 0 :=
      fun θ ↦ one_sub_weight_sum_of_eq (hW_ite θ D)
    have hnn : 0 ≤ ∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ∂Pθ :=
      integral_nonneg fun θ ↦ by rw [hval θ]; split_ifs <;> positivity
    have hsq : ∀ θ, (1 - ∑ i : Fin n, W zStar D θ i) ^ 2 = 1 - ∑ i : Fin n, W zStar D θ i :=
      fun θ ↦ by rw [hval θ]; split_ifs <;> simp
    calc
      (∫ θ, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ) ^ 2
          ≤ (√(∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ^ 2 ∂Pθ)) ^ 2 :=
            pow_le_pow_left₀ hnn hcs 2
      _ = ∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ^ 2 ∂Pθ :=
            Real.sq_sqrt (integral_nonneg fun θ ↦ sq_nonneg _)
      _ = ∫ θ, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ := by simp_rw [hsq]
  have hmeas_ind : ∀ θ : Fin L → Fin p,
      Measurable fun D : Fin n → Fin K × (Fin p → ℝ) ↦
        if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0 := fun θ ↦ by
    have hs : MeasurableSet {D : Fin n → Fin K × (Fin p → ℝ) | ∀ i : Fin n, ¬ E θ zStar (D i)} := by
      rw [show {D : Fin n → Fin K × (Fin p → ℝ) | ∀ i : Fin n, ¬ E θ zStar (D i)} =
          ⋂ i : Fin n, {D | E θ zStar (D i)}ᶜ from by ext D; simp]
      exact MeasurableSet.iInter fun i ↦ ((hE_meas θ).preimage (measurable_pi_apply i)).compl
    exact Measurable.ite hs measurable_const measurable_const
  have hmeas_int : Measurable fun D : Fin n → Fin K × (Fin p → ℝ) ↦
      (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) := by
    have heq : (fun D ↦ 1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) =
        fun D ↦ ∑ θ : Fin L → Fin p, Pθ.real {θ} *
          (if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) := by
      ext D
      rw [h1_sub D, integral_fintype (Integrable.of_finite : Integrable _ Pθ)]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [smul_eq_mul, one_sub_weight_sum_of_eq (hW_ite θ D)]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun θ _ ↦ (hmeas_ind θ).const_mul _
  have hLHS_int : Integrable (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
      ((1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) * zStar.2 j) ^ 2) DMeas := by
    refine Integrable.of_bound
      ((hmeas_int.mul_const (zStar.2 j)).pow_const 2).aestronglyMeasurable (zStar.2 j ^ 2) ?_
    refine ae_of_all _ fun D ↦ ?_
    have h01 := (det_one_sub_sum_avg_weight_bounds (Pθ := Pθ) hW_eq D).2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hsq1 : (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have hRHS_eq :
      (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
        (∫ θ, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ) * zStar.2 j ^ 2) =
      fun D ↦ ∑ θ : Fin L → Fin p, (Pθ.real {θ} * zStar.2 j ^ 2) *
        (if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) := by
    ext D
    rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [smul_eq_mul, one_sub_weight_sum_of_eq (hW_ite θ D)]
    ring
  have hint_ind : ∀ θ : Fin L → Fin p,
      Integrable (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
        if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) DMeas := fun θ ↦
    Integrable.of_bound (hmeas_ind θ).aestronglyMeasurable 1 (ae_of_all _ fun D ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hRHS_int : Integrable (fun D ↦
      (∫ θ, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ) * zStar.2 j ^ 2) DMeas := by
    rw [hRHS_eq]
    exact integrable_finsetSum Finset.univ fun θ _ ↦ (hint_ind θ).const_mul _
  have hmono :
      ∫ D, ((1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) * zStar.2 j) ^ 2 ∂DMeas ≤
        ∫ D, (∫ θ, 1 - ∑ i : Fin n, W zStar D θ i ∂Pθ) * zStar.2 j ^ 2 ∂DMeas := by
    refine integral_mono hLHS_int hRHS_int fun D ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hcs_emp D) (sq_nonneg _)
  have hθ_emp : ∀ θ : Fin L → Fin p,
      ∫ D : Fin n → Fin K × (Fin p → ℝ),
          (if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) ∂DMeas ≤
        Real.exp (-(n : ℝ) * pmin) := fun θ ↦ by
    let f_ind : Fin n → (Fin K × (Fin p → ℝ)) → ℝ :=
      fun _ z ↦ if ¬ E θ zStar z then (1 : ℝ) else 0
    have hprod :
        (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
          if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) =
        fun D ↦ ∏ i : Fin n, f_ind i (D i) := by
      ext D
      dsimp only [f_ind]
      by_cases h : ∀ i : Fin n, ¬ E θ zStar (D i)
      · simp [h]
      · simp only [h, ↓reduceIte]
        push Not at h
        rcases h with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    have hpi :
        ∫ D : Fin n → Fin K × (Fin p → ℝ), (∏ i : Fin n, f_ind i (D i)) ∂DMeas =
          ∏ i : Fin n, ∫ z : Fin K × (Fin p → ℝ), f_ind i z ∂(μ i) := by
      rw [hDMeas]
      exact integral_fintype_prod_eq_prod f_ind
    have hsingle : ∀ i : Fin n,
        ∫ z : Fin K × (Fin p → ℝ), f_ind i z ∂(μ i) = 1 - (μ i).real {z | E θ zStar z} := by
      intro i
      have heq_ind : f_ind i = ({z | E θ zStar z}ᶜ : Set (Fin K × (Fin p → ℝ))).indicator 1 := by
        ext z; dsimp only [f_ind]; simp [Set.indicator]
      rw [heq_ind, integral_indicator_one (hE_meas θ).compl,
        measureReal_compl (hE_meas θ), probReal_univ]
    have hcoord_le : ∀ i : Fin n,
        (1 - (μ i).real {z | E θ zStar z}) ≤ Real.exp (-(μ i).real {z | E θ zStar z}) := by
      intro i
      have h1 : (-(μ i).real {z | E θ zStar z}) + 1 = 1 - (μ i).real {z | E θ zStar z} := by ring
      rw [← h1]
      exact Real.add_one_le_exp _
    have h01 : ∀ i : Fin n, 0 ≤ 1 - (μ i).real {z | E θ zStar z} :=
      fun _ ↦ sub_nonneg.mpr measureReal_le_one
    have hprod_ind : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (1 - (μ i).real {z | E θ zStar z})) ≤
          ∏ i ∈ s, Real.exp (-(μ i).real {z | E θ zStar z}) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (hcoord_le i) ih (Finset.prod_nonneg fun k _ ↦ h01 k) (by positivity)
    rw [hprod, hpi]
    simp_rw [hsingle]
    refine (hprod_ind Finset.univ).trans ?_
    rw [← Real.exp_sum, Finset.sum_neg_distrib, sum_real_detClusterRow_eq hab (hE_meas θ)]
    exact Real.exp_le_exp.mpr (by nlinarith [hp_lb θ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine hmono.trans ?_
  rw [hRHS_eq, integral_finsetSum Finset.univ fun θ _ ↦ (hint_ind θ).const_mul _]
  calc
    ∑ θ : Fin L → Fin p, ∫ D, (Pθ.real {θ} * zStar.2 j ^ 2) *
        (if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) ∂DMeas
        = ∑ θ : Fin L → Fin p, (Pθ.real {θ} * zStar.2 j ^ 2) *
            ∫ D, (if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) ∂DMeas :=
          Finset.sum_congr rfl fun θ _ ↦ integral_const_mul _ _
    _ ≤ ∑ θ : Fin L → Fin p, (Pθ.real {θ} * zStar.2 j ^ 2) * Real.exp (-(n : ℝ) * pmin) :=
          Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hθ_emp θ)
            (mul_nonneg measureReal_nonneg (sq_nonneg _))
    _ = zStar.2 j ^ 2 * Real.exp (-(n : ℝ) * pmin) * ∑ θ : Fin L → Fin p, Pθ.real {θ} := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ by ring
    _ = zStar.2 j ^ 2 * Real.exp (-(n : ℝ) * pmin) := by
          have hP1 : ∑ θ : Fin L → Fin p, Pθ.real {θ} = 1 := by
            have h := integral_fintype (μ := Pθ)
              (f := fun _ : Fin L → Fin p ↦ (1 : ℝ)) (integrable_const 1)
            rw [integral_const, probReal_univ, one_smul] at h
            simp_rw [smul_eq_mul, mul_one] at h
            exact h.symm
          rw [hP1, mul_one]

end CoordinateTrainingBounds

/-! ### Section 3: Deterministic Cell-Level & Asymptotic Squared Bias Bounds -/

section UnifiedDeterministicBiasBounds

private def detRfBiasNonemptyTerm {K m p L : ℕ} (Pθ : Measure (Fin L → Fin p))
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin (K * m) → Fin K × (Fin p → ℝ)) : ℝ :=
  ∑ j ∈ S,
    (∑ i : Fin (K * m), (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2

private def detRfBiasTotTerm {K m p L : ℕ} (Pθ : Measure (Fin L → Fin p)) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin (K * m) → Fin K × (Fin p → ℝ)) : ℝ :=
  ∑ j ∈ S,
    ((∑ i : Fin (K * m), (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) -
      (1 - ∑ i : Fin (K * m), ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * zStar.2 j) ^ 2

private lemma detRfBiasNonemptyTerm_nonneg {K m p L : ℕ} (Pθ : Measure (Fin L → Fin p))
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin (K * m) → Fin K × (Fin p → ℝ)) :
    0 ≤ detRfBiasNonemptyTerm Pθ S W zStar D :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma detRfBiasTotTerm_nonneg {K m p L : ℕ} (Pθ : Measure (Fin L → Fin p))
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin (K * m) → Fin K × (Fin p → ℝ)) :
    0 ≤ detRfBiasTotTerm Pθ S W zStar D :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma measurable_detRfBiasNonemptyTerm {K m p L : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsFiniteMeasure Pθ] (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ}
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
      detRfBiasNonemptyTerm Pθ S W q.1 q.2 := by
  have hw := measurable_det_avg_weight (Pθ := Pθ) hW_meas
  refine Finset.measurable_sum S fun j _ ↦ ?_
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (hw i).mul (det_measurable_coord_diff i j)).pow_const 2

private lemma measurable_detRfBiasTotTerm {K m p L : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsFiniteMeasure Pθ] (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ}
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
      detRfBiasTotTerm Pθ S W q.1 q.2 := by
  have hw := measurable_det_avg_weight (Pθ := Pθ) hW_meas
  refine Finset.measurable_sum S fun j _ ↦ ?_
  have hdiff : Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
      ∑ i : Fin (K * m),
        (∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ) * ((q.2 i).2 j - q.1.2 j) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hw i).mul (det_measurable_coord_diff i j)
  have hrem : Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
      (1 - ∑ i : Fin (K * m), ∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ) * q.1.2 j :=
    (measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hw i)).mul
      (((measurable_pi_apply j).comp measurable_snd).comp measurable_fst)
  exact (hdiff.sub hrem).pow_const 2

private lemma inner_det_tot_le_young_of_cell {K m p L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (prob : Fin p → unitInterval)
    (hprob : ∑ j : Fin p, (prob j : ℝ) = 1) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (zStar : Fin K × (Fin p → ℝ))
    (hzStar : ∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1))
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z})
    {pmin δ M_base B_tot B_ne : ℝ} (hpmin : 0 < pmin) (hδ : 0 < δ)
    (hM_base : M_base = Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|)
    (hp_lb : ∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z})
    (hDtot : ∀ᵐ D ∂detTrainingDataMeasure K m p a b,
      detRfBiasTotTerm (forestSplitMeasure L prob) S W zStar D ≤ B_tot)
    (hDne : ∀ᵐ D ∂detTrainingDataMeasure K m p a b,
      detRfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D ≤ B_ne) :
    ∫ D, detRfBiasTotTerm (forestSplitMeasure L prob) S W zStar D
        ∂detTrainingDataMeasure K m p a b ≤
      (1 + δ) * (∫ D, detRfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D
        ∂detTrainingDataMeasure K m p a b) +
      (1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-((K * m : ℕ) : ℝ) * pmin)) := by
  have : IsProbabilityMeasure (detTrainingDataMeasure K m p a b) :=
    isProbabilityMeasure_detTrainingDataMeasure K m p hab
  have : IsProbabilityMeasure (forestSplitMeasure L prob) :=
    isProbabilityMeasure_forestSplitMeasure L prob hprob
  have hw_meas_joint := measurable_det_avg_weight (Pθ := forestSplitMeasure L prob) hW_meas
  have hmk : Measurable fun D : Fin (K * m) → Fin K × (Fin p → ℝ) ↦ (zStar, D) :=
    measurable_const.prodMk measurable_id
  have hFtot_m : Measurable (detRfBiasTotTerm (forestSplitMeasure L prob) S W zStar) := by
    change Measurable
      ((fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        detRfBiasTotTerm (forestSplitMeasure L prob) S W q.1 q.2) ∘ fun D ↦ (zStar, D))
    exact (measurable_detRfBiasTotTerm (Pθ := forestSplitMeasure L prob) S hW_meas).comp hmk
  have hFtot_intD := det_integrable_nonneg_of_ae_le hFtot_m (detRfBiasTotTerm_nonneg _ _ _ _) hDtot
  have hFne_m : Measurable (detRfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar) := by
    change Measurable
      ((fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        detRfBiasNonemptyTerm (forestSplitMeasure L prob) S W q.1 q.2) ∘ fun D ↦ (zStar, D))
    exact (measurable_detRfBiasNonemptyTerm (Pθ := forestSplitMeasure L prob) S hW_meas).comp hmk
  have hFne_intD := det_integrable_nonneg_of_ae_le hFne_m
    (detRfBiasNonemptyTerm_nonneg _ _ _ _) hDne
  let F_em : (Fin (K * m) → Fin K × (Fin p → ℝ)) → ℝ := fun D ↦ ∑ j ∈ S, ((1 - ∑ i : Fin (K * m),
    ∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2
  have hFem_j_int : ∀ j ∈ S,
      Integrable (fun D : Fin (K * m) → Fin K × (Fin p → ℝ) ↦ ((1 - ∑ i : Fin (K * m),
        ∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2)
      (detTrainingDataMeasure K m p a b) := fun j _ ↦ by
    have hm : Measurable fun D : Fin (K * m) → Fin K × (Fin p → ℝ) ↦ ((1 - ∑ i : Fin (K * m),
        ∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2 :=
      ((measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦
        (hw_meas_joint i).comp hmk)).mul_const (zStar.2 j)).pow_const 2
    refine det_integrable_nonneg_of_ae_le (B := zStar.2 j ^ 2) hm (fun _ ↦ sq_nonneg _)
      (ae_of_all (detTrainingDataMeasure K m p a b) fun D ↦ ?_)
    have h01 := (det_one_sub_sum_avg_weight_bounds (Pθ := forestSplitMeasure L prob) hW_eq D).2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      ((pow_le_pow_left₀ h01.1 h01.2 2).trans_eq (one_pow 2))
  have hFem_intD := integrable_finsetSum S hFem_j_int
  have hpt_young : ∀ D, detRfBiasTotTerm (forestSplitMeasure L prob) S W zStar D ≤
      (1 + δ) * detRfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D +
        (1 + δ⁻¹) * F_em D := fun D ↦ by
    dsimp only [detRfBiasTotTerm, detRfBiasNonemptyTerm, F_em]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ det_young_sq_sub_le hδ
  have hFne_scaled := hFne_intD.const_mul (1 + δ)
  have hFem_scaled := hFem_intD.const_mul (1 + δ⁻¹)
  have hD_step1 : ∫ D, detRfBiasTotTerm (forestSplitMeasure L prob) S W zStar D
        ∂detTrainingDataMeasure K m p a b ≤
      (1 + δ) * ∫ D, detRfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D
          ∂detTrainingDataMeasure K m p a b +
        (1 + δ⁻¹) * ∫ D, F_em D ∂detTrainingDataMeasure K m p a b := by
    have hsum_int : Integrable (fun D ↦
        (1 + δ) * detRfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D +
          (1 + δ⁻¹) * F_em D) (detTrainingDataMeasure K m p a b) :=
      (hFne_scaled.add hFem_scaled).congr (ae_of_all _ fun _ ↦ rfl)
    have hm := integral_mono hFtot_intD hsum_int hpt_young
    rwa [integral_add hFne_scaled hFem_scaled, integral_const_mul, integral_const_mul] at hm
  have hFem_le : ∫ D, F_em D ∂detTrainingDataMeasure K m p a b ≤
      (S.card : ℝ) * M_base ^ 2 * Real.exp (-((K * m : ℕ) : ℝ) * pmin) := by
    dsimp only [F_em]
    rw [integral_finsetSum S hFem_j_int]
    have hj_le : ∀ j ∈ S, ∫ D, ((1 - ∑ i : Fin (K * m),
          ∫ θ, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2
          ∂detTrainingDataMeasure K m p a b ≤
        M_base ^ 2 * Real.exp (-((K * m : ℕ) : ℝ) * pmin) := fun j _ ↦ by
      have h1 := det_integral_training_empty_coord_le hab prob hprob W E zStar j hW_eq hE_meas
        hpmin.le hp_lb
      have hz : zStar.2 j ^ 2 ≤ M_base ^ 2 := by
        rw [← sq_abs, hM_base]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_sup_of_mem_Ioo hzStar j) 2
      exact h1.trans (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)
    exact (Finset.sum_le_sum hj_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have h1inv : 0 ≤ 1 + δ⁻¹ := by positivity
  exact hD_step1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFem_le h1inv))

/-- Cell-level upper bound on deterministic-count non-empty squared bias
`detRfNonemptySquaredBias` when `(K * m) * pmin ≥ 16`. -/
theorem detRfNonemptySquaredBias_le_of_cell_bounds {K m p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t)
    {k_n p_n : ℝ} (hk : 1 < k_n) (hp_pos : 0 < p_n) (_hp_le_one : p_n ≤ 1)
    (hL : L = treeDepth k_n)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ j ∈ S, p_n ≤ (prob j : ℝ))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1)
    {pmin Cw : ℝ} (hpmin : 0 < pmin) (hCw : 0 ≤ Cw)
    (hN : 16 ≤ ((K * m : ℕ) : ℝ) * pmin)
    (hcell : ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E θ zStar z}) ∧
      (∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E θ zStar z} * Cw *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))) :
    detRfNonemptySquaredBias K m p L a b prob S W ≤
      (S.card : ℝ) * Cw ^ 2 * (1 + detCellErr (((K * m : ℕ) : ℝ) * pmin)) *
        k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let ZMeas := clusterPointMeasure K p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  let DMeas := detTrainingDataMeasure K m p a b
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
  have hrw : detRfNonemptySquaredBias K m p L a b prob S W =
      ∫ zStar, ∫ D, detRfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ∂ZMeas := by
    rw [detRfNonemptySquaredBias_def]
    exact integral_congr_ae (ae_of_all _ fun zStar ↦
      integral_congr_ae (ae_of_all _ fun D ↦ integral_beta_rfNonempty_eq S _ _ _))
  rw [hrw]
  let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  have hw_meas_joint := measurable_det_avg_weight (Pθ := Pθ) hW_meas
  have hFne_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas,
      detRfBiasNonemptyTerm Pθ S W zStar D ≤
        (S.card : ℝ) * ((K * m : ℕ) : ℝ) ^ 2 * (2 * M_base) ^ 2 :=
    ae_det_Fne_le hab hprob S hW_bdd
  have houter_int := integrable_det_outer_of_ae_le hab
    (measurable_detRfBiasNonemptyTerm (Pθ := Pθ) S hW_meas)
    (detRfBiasNonemptyTerm_nonneg Pθ S W) hFne_bd
  have hae_le : ∀ᵐ zStar ∂ZMeas, ∫ D, detRfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ≤
      (S.card : ℝ) * Cw ^ 2 * (1 + detCellErr (((K * m : ℕ) : ℝ) * pmin)) *
        k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab] with zStar hzStar
    rcases hcell zStar hzStar with ⟨hW_eq, hE_meas, hp_lb, hL1, hL2⟩
    have hD_j_int : ∀ j ∈ S, Integrable (fun D : Fin (K * m) → Fin K × (Fin p → ℝ) ↦
        (∑ i : Fin (K * m),
          (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2) DMeas := by
      intro j _
      have hmj : Measurable fun D : Fin (K * m) → Fin K × (Fin p → ℝ) ↦
          (∑ i : Fin (K * m),
            (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2 :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((hw_meas_joint i).comp (measurable_const.prodMk measurable_id)).mul
            (((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply i))).sub_const
              _)).pow_const 2
      refine det_integrable_nonneg_of_ae_le (B := ((K * m : ℕ) : ℝ) ^ 2 * (2 * M_base) ^ 2) hmj
        (fun _ ↦ sq_nonneg _) ?_
      filter_upwards [detTrainingDataMeasure_ae_mem_Ioo (m := m) (p := p) hab] with D hD
      exact abs_sum_weight_mul_sub_sq_le (Pθ := Pθ) hW_bdd hzStar (fun i j' ↦ (hD i).2 j') j
    dsimp only [detRfBiasNonemptyTerm]
    rw [integral_finsetSum S hD_j_int]
    have hcoord_le : ∀ j ∈ S, ∫ D, (∑ i : Fin (K * m), (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) *
          ((D i).2 j - zStar.2 j)) ^ 2 ∂DMeas ≤
        Cw ^ 2 * (1 + detCellErr (((K * m : ℕ) : ℝ) * pmin)) *
          k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := fun j hj ↦ by
      have h1 := det_integral_training_nonempty_coord_le hab prob hprob W E zStar j hW_eq hE_meas
        hpmin hCw hN hp_lb (hL1 j hj) (hL2 j hj)
      have h2 := integral_two_pow_neg_two_mul_binomial_le hk hp_pos (hp_le j hj)
      rw [integral_two_pow_neg_two_mul_binomial_eq, ← hL] at h2
      have h1' :
          ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
              (∑ i : Fin (K * m),
                (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2 ∂DMeas ≤
            Cw ^ 2 * (1 + detCellErr (((K * m : ℕ) : ℝ) * pmin)) *
              (1 - 3 * (prob j : ℝ) / 4) ^ L :=
        h1.trans_eq (by ring)
      exact h1'.trans (mul_le_mul_of_nonneg_left h2
        (mul_nonneg (sq_nonneg Cw) (by linarith [detCellErr_nonneg hN])))
    exact (Finset.sum_le_sum hcoord_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  calc
    ∫ zStar, ∫ D, detRfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ∂ZMeas
        ≤ ∫ _zStar : Fin K × (Fin p → ℝ), (S.card : ℝ) * Cw ^ 2 *
            (1 + detCellErr (((K * m : ℕ) : ℝ) * pmin)) *
            k_n ^ Real.logb 2 (1 - 3 * p_n / 4) ∂ZMeas :=
          integral_mono_ae houter_int (integrable_const _) hae_le
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- Cell-level upper bound on deterministic-count full squared bias `detRfSquaredBias` when
`(K * m) * pmin ≥ 16`. -/
theorem detRfSquaredBias_le_of_cell_bounds {K m p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t)
    {k_n p_n : ℝ} (hk : 1 < k_n) (hp_pos : 0 < p_n) (_hp_le_one : p_n ≤ 1)
    (hL : L = treeDepth k_n)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ j ∈ S, p_n ≤ (prob j : ℝ))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1)
    {pmin Cw δ : ℝ} (hpmin : 0 < pmin) (hCw : 0 < Cw) (hδ : 0 < δ)
    (hN : 16 ≤ ((K * m : ℕ) : ℝ) * pmin)
    (hcell : ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E θ zStar z}) ∧
      (∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E θ zStar z} * Cw *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))) :
    let M_base := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
    let err_full := δ + (1 + δ) * detCellErr (((K * m : ℕ) : ℝ) * pmin) +
      (1 + δ⁻¹) * (M_base ^ 2 / Cw ^ 2) *
        (Real.exp (-((K * m : ℕ) : ℝ) * pmin) / k_n ^ Real.logb 2 (1 - 3 * p_n / 4))
    detRfSquaredBias K m p L a b prob S W ≤
      (S.card : ℝ) * Cw ^ 2 * (1 + err_full) * k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
  dsimp only
  let DMeas := detTrainingDataMeasure K m p a b
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
  let ZMeas := clusterPointMeasure K p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  let B_ne : ℝ := (S.card : ℝ) * ((K * m : ℕ) : ℝ) ^ 2 * (2 * M_base) ^ 2
  let B_tot : ℝ :=
    (S.card : ℝ) * (((K * m : ℕ) : ℝ) * (2 * M_base) + (1 + ((K * m : ℕ) : ℝ)) * M_base) ^ 2
  have hFne_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas, detRfBiasNonemptyTerm Pθ S W zStar D ≤ B_ne :=
    ae_det_Fne_le hab hprob S hW_bdd
  have hFtot_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas, detRfBiasTotTerm Pθ S W zStar D ≤ B_tot :=
    ae_det_Ftot_le hab prob hprob S hW_bdd
  have hFne_int_outer := integrable_det_outer_of_ae_le hab
    (measurable_detRfBiasNonemptyTerm (Pθ := Pθ) S hW_meas)
    (detRfBiasNonemptyTerm_nonneg Pθ S W) hFne_bd
  have hFtot_int_outer := integrable_det_outer_of_ae_le hab
    (measurable_detRfBiasTotTerm (Pθ := Pθ) S hW_meas) (detRfBiasTotTerm_nonneg Pθ S W) hFtot_bd
  have hae_zStar : ∀ᵐ zStar ∂ZMeas, ∫ D, detRfBiasTotTerm Pθ S W zStar D ∂DMeas ≤
      (1 + δ) * (∫ D, detRfBiasNonemptyTerm Pθ S W zStar D ∂DMeas) +
        (1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-((K * m : ℕ) : ℝ) * pmin)) := by
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab, hFtot_bd, hFne_bd] with
      zStar hzStar hDtot hDne
    rcases hcell zStar hzStar with ⟨hW_eq, hE_meas, hp_lb, _, _⟩
    exact inner_det_tot_le_young_of_cell hab prob hprob S W E zStar hzStar hW_meas hW_eq hE_meas
      hpmin hδ rfl hp_lb hDtot hDne
  have houter_step : ∫ zStar, ∫ D, detRfBiasTotTerm Pθ S W zStar D ∂DMeas ∂ZMeas ≤
      (1 + δ) * detRfNonemptySquaredBias K m p L a b prob S W +
        (1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-((K * m : ℕ) : ℝ) * pmin)) := by
    have hne_eq : ∫ zStar, ∫ D, detRfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ∂ZMeas =
        detRfNonemptySquaredBias K m p L a b prob S W := by
      rw [detRfNonemptySquaredBias_def]
      exact integral_congr_ae (ae_of_all _ fun zStar ↦
        integral_congr_ae (ae_of_all _ fun D ↦ (integral_beta_rfNonempty_eq S _ _ _).symm))
    have hFne_scaled := hFne_int_outer.const_mul (1 + δ)
    have hConst := integrable_const
      ((1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-((K * m : ℕ) : ℝ) * pmin)))
      (μ := ZMeas)
    have hm := integral_mono_ae hFtot_int_outer (hFne_scaled.add hConst) hae_zStar
    simp only [Pi.add_apply] at hm
    rwa [integral_add hFne_scaled hConst, integral_const_mul, integral_const,
      probReal_univ, one_smul, hne_eq] at hm
  have hne_bound := detRfNonemptySquaredBias_le_of_cell_bounds hab hk hp_pos _hp_le_one hL prob
    hprob S hp_le W E hW_meas hW_bdd hpmin hCw.le hN hcell
  have hrate_pos : 0 < k_n ^ Real.logb 2 (1 - 3 * p_n / 4) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hk) _
  have hrw : detRfSquaredBias K m p L a b prob S W =
      ∫ zStar, ∫ D, detRfBiasTotTerm Pθ S W zStar D ∂DMeas ∂ZMeas := by
    rw [detRfSquaredBias_def]
    exact integral_congr_ae (ae_of_all _ fun zStar ↦ integral_congr_ae (ae_of_all _ fun D ↦ by
      simp only [rfForestPrediction_def]
      exact integral_beta_rfTotal_eq S _ (fun i ↦ (D i).2) zStar.2))
  rw [hrw]
  refine houter_step.trans ((add_le_add (mul_le_mul_of_nonneg_left hne_bound
    (by linarith : 0 ≤ 1 + δ)) le_rfl).trans_eq ?_)
  field_simp [hCw.ne', hrate_pos.ne']; ring

private lemma detRfNonemptySquaredBias_empty_S {K m p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    detRfNonemptySquaredBias K m p L a b prob ∅ W = 0 := by
  simp [detRfNonemptySquaredBias_def, linearRegFun_def]

private lemma detRfSquaredBias_empty_S {K m p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    detRfSquaredBias K m p L a b prob ∅ W = 0 := by
  simp [detRfSquaredBias_def, rfForestPrediction_def, linearRegFun_def]

/-- Asymptotic deterministic-count leading + diagonal non-empty-cell bound from cell-level
estimates under `k_m m / (K * m) → 0`. -/
theorem detRfNonempty_asymptotic_of_cell {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {k_m p_m pmin : ℕ → ℝ} {c_p Cw : ℝ}
    (hc : 0 < c_p) (hCw : 0 < Cw) (hk : ∀ m, 1 < k_m m) (hp_pos : ∀ m, 0 < p_m m)
    (hpmin : ∀ m, c_p * (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ)) ≤ pmin m)
    (hlim : Tendsto (fun m : ℕ ↦ k_m m / ((K * m : ℕ) : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ m, ∑ j : Fin p, (prob m j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ m, ∀ j ∈ S, p_m m ≤ (prob m j : ℝ))
    (W : ∀ m, (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin (treeDepth (k_m m)) → Fin p) → Fin (K * m) → ℝ)
    (E : ∀ m, (Fin (treeDepth (k_m m)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ m θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W m q.1 q.2 θ i)
    (hW_bdd : ∀ m θ zStar D i, 0 ≤ W m zStar D θ i ∧ W m zStar D θ i ≤ 1)
    (hcell : ∀ m, ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, W m zStar D θ i = rfIndicatorCellWeight (E m θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E m θ zStar z}) ∧
      (∀ θ, pmin m ≤ (clusterPointMeasure K p a b).real {z | E m θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E m θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E m θ zStar z} * Cw *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E m θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
      ∀ m, 1 ≤ m →
        detRfNonemptySquaredBias K m p (treeDepth (k_m m)) a b (prob m) S (W m) ≤
          (S.card : ℝ) * Cw ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by
  classical
  by_cases hS : S = ∅
  · subst hS
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun m _ ↦ ?_⟩
    rw [detRfNonemptySquaredBias_empty_S]
    simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨j₀, hj₀⟩
    have hp_le_one : ∀ m, p_m m ≤ 1 := fun m ↦ (hp_le m j₀ hj₀).trans (prob m j₀).2.2
    have hpmin_pos : ∀ m, 0 < pmin m := fun m ↦ lt_of_lt_of_le (by positivity) (hpmin m)
    let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
    let N₀ : ℕ → ℝ := fun m ↦ ((K * m : ℕ) : ℝ) * pmin m
    let rate : ℕ → ℝ := fun m ↦ k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)
    let ε : ℕ → ℝ := fun m ↦
      if 16 ≤ N₀ m then detCellErr (N₀ m)
      else (((K * m : ℕ) : ℝ) ^ 2 * (2 * M_base) ^ 2) / (Cw ^ 2 * rate m)
    have hK_pos : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
    have hN₀_top : Tendsto N₀ atTop atTop := tendsto_det_N0_atTop hK_pos hc hk hpmin hlim
    have hN₀_ev : ∀ᶠ m in atTop, 16 ≤ N₀ m := hN₀_top.eventually (eventually_ge_atTop (16 : ℝ))
    have hε_lim : Tendsto ε atTop (nhds 0) := by
      have hdet : Tendsto (fun m ↦ detCellErr (N₀ m)) atTop (nhds 0) :=
        tendsto_detCellErr_atTop.comp hN₀_top
      refine hdet.congr' (hN₀_ev.mono fun m hm ↦ ?_)
      dsimp only [ε]
      simp only [hm, ↓reduceIte]
    have hε_nn : ∀ m, 0 ≤ ε m := fun m ↦ by
      dsimp only [ε]
      split_ifs with h16
      · exact detCellErr_nonneg h16
      · have hrate_pos : 0 < rate m := Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _
        positivity
    refine ⟨ε, hε_lim, hε_nn, fun m _ ↦ ?_⟩
    dsimp only [ε]
    split_ifs with h16
    · exact detRfNonemptySquaredBias_le_of_cell_bounds hab (hk m) (hp_pos m) (hp_le_one m) rfl
        (prob m) (hprob m) S (hp_le m) (W m) (E m) (hW_meas m) (hW_bdd m)
        (hpmin_pos m) hCw.le h16 (hcell m)
    · let Pθ := forestSplitMeasure (treeDepth (k_m m)) (prob m)
      have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure _ _ (hprob m)
      let ZMeas := clusterPointMeasure K p a b
      have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
      let DMeas := detTrainingDataMeasure K m p a b
      have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
      have hrw : detRfNonemptySquaredBias K m p (treeDepth (k_m m)) a b (prob m) S (W m) =
          ∫ zStar, ∫ D, detRfBiasNonemptyTerm Pθ S (W m) zStar D ∂DMeas ∂ZMeas := by
        rw [detRfNonemptySquaredBias_def]
        exact integral_congr_ae (ae_of_all _ fun zStar ↦
          integral_congr_ae (ae_of_all _ fun D ↦ integral_beta_rfNonempty_eq S _ _ _))
      let B_ne : ℝ := (S.card : ℝ) * ((K * m : ℕ) : ℝ) ^ 2 * (2 * M_base) ^ 2
      have hFne_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas,
          detRfBiasNonemptyTerm Pθ S (W m) zStar D ≤ B_ne :=
        ae_det_Fne_le hab (hprob m) S (hW_bdd m)
      have houter_int := integrable_det_outer_of_ae_le hab
        (measurable_detRfBiasNonemptyTerm (Pθ := Pθ) S (hW_meas m))
        (detRfBiasNonemptyTerm_nonneg Pθ S (W m)) hFne_bd
      have hae_le :
          ∀ᵐ zStar ∂ZMeas, ∫ D, detRfBiasNonemptyTerm Pθ S (W m) zStar D ∂DMeas ≤ B_ne := by
        filter_upwards [hFne_bd] with zStar hzStar
        have hD_m : Measurable (detRfBiasNonemptyTerm Pθ S (W m) zStar) := by
          change Measurable
            ((fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
              detRfBiasNonemptyTerm Pθ S (W m) q.1 q.2) ∘ fun D ↦ (zStar, D))
          exact (measurable_detRfBiasNonemptyTerm (Pθ := Pθ) S (hW_meas m)).comp
            (measurable_const.prodMk measurable_id)
        have hD_int := det_integrable_nonneg_of_ae_le hD_m
          (detRfBiasNonemptyTerm_nonneg Pθ S (W m) zStar) hzStar
        exact (integral_mono_ae hD_int (integrable_const B_ne) hzStar).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      have hbd_raw :
          detRfNonemptySquaredBias K m p (treeDepth (k_m m)) a b (prob m) S (W m) ≤ B_ne := by
        rw [hrw]
        exact (integral_mono_ae houter_int (integrable_const B_ne) hae_le).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      have hrate_pos : 0 < rate m := Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _
      have hB_le : B_ne ≤
          (S.card : ℝ) * Cw ^ 2 *
            (1 + (((K * m : ℕ) : ℝ) ^ 2 * (2 * M_base) ^ 2) / (Cw ^ 2 * rate m)) * rate m := by
        have heq : (S.card : ℝ) * Cw ^ 2 *
            (0 + (((K * m : ℕ) : ℝ) ^ 2 * (2 * M_base) ^ 2) / (Cw ^ 2 * rate m)) * rate m =
            B_ne := by
          dsimp only [B_ne]
          field_simp [hCw.ne', hrate_pos.ne']; ring
        rw [← heq]
        have hS0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
        gcongr
        linarith
      exact hbd_raw.trans hB_le

/-- Asymptotic deterministic-count full squared bias bound from cell-level estimates under
`k_m m * Real.log (k_m m) / (K * m) → 0`. -/
theorem detRfSquaredBias_asymptotic_of_cell {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {k_m p_m pmin : ℕ → ℝ} {c_p Cw : ℝ}
    (hc : 0 < c_p) (hCw : 0 < Cw) (hk : ∀ m, 1 < k_m m) (hp_pos : ∀ m, 0 < p_m m)
    (hpmin : ∀ m, c_p * (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ)) ≤ pmin m)
    (hlim : Tendsto (fun m : ℕ ↦ k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ m, ∑ j : Fin p, (prob m j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ m, ∀ j ∈ S, p_m m ≤ (prob m j : ℝ))
    (W : ∀ m, (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin (treeDepth (k_m m)) → Fin p) → Fin (K * m) → ℝ)
    (E : ∀ m, (Fin (treeDepth (k_m m)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ m θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W m q.1 q.2 θ i)
    (hW_bdd : ∀ m θ zStar D i, 0 ≤ W m zStar D θ i ∧ W m zStar D θ i ≤ 1)
    (hcell : ∀ m, ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, W m zStar D θ i = rfIndicatorCellWeight (E m θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E m θ zStar z}) ∧
      (∀ θ, pmin m ≤ (clusterPointMeasure K p a b).real {z | E m θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E m θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E m θ zStar z} * Cw *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E m θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
      ∀ m, 1 ≤ m →
        detRfSquaredBias K m p (treeDepth (k_m m)) a b (prob m) S (W m) ≤
          (S.card : ℝ) * Cw ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by
  classical
  by_cases hS : S = ∅
  · subst hS
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun m _ ↦ ?_⟩
    rw [detRfSquaredBias_empty_S]
    simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨j₀, hj₀⟩
    have hp_le_one : ∀ m, p_m m ≤ 1 := fun m ↦ (hp_le m j₀ hj₀).trans (prob m j₀).2.2
    have hpmin_pos : ∀ m, 0 < pmin m := fun m ↦ lt_of_lt_of_le (by positivity) (hpmin m)
    have hK_pos : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
    have hk_div : Tendsto (fun m : ℕ ↦ k_m m / ((K * m : ℕ) : ℝ)) atTop (nhds 0) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hupp : Tendsto (fun m : ℕ ↦
          (Real.log 2)⁻¹ * |k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)| +
            2 / ((K * m : ℕ) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ ↦
            (Real.log 2)⁻¹ * |k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)|) atTop (nhds 0) := by
          simpa using hlim.abs.const_mul (Real.log 2)⁻¹
        have htop_Km : Tendsto (fun m : ℕ ↦ ((K * m : ℕ) : ℝ)) atTop atTop := by
          simpa only [Nat.cast_mul] using
            (tendsto_const_nhds (x := (K : ℝ))).pos_mul_atTop (by positivity)
              tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((K * m : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop htop_Km
        simpa using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
        (Eventually.of_forall fun m ↦ div_nonneg (zero_lt_one.trans (hk m)).le (Nat.cast_nonneg _))
        (eventually_ge_atTop (1 : ℕ) |>.mono fun m _ ↦ ?_)
      have hk_pos : 0 < k_m m := zero_lt_one.trans (hk m)
      have hn_pos : (0 : ℝ) < ((K * m : ℕ) : ℝ) := by positivity
      by_cases h2 : 2 ≤ k_m m
      · have hl : Real.log 2 ≤ Real.log (k_m m) := Real.log_le_log zero_lt_two h2
        have h1 : k_m m / ((K * m : ℕ) : ℝ) ≤
            (Real.log 2)⁻¹ * (k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)) := by
          rw [inv_mul_eq_div, div_le_div_iff₀ hn_pos (by positivity)]
          calc
            k_m m * Real.log 2 ≤ k_m m * Real.log (k_m m) := mul_le_mul_of_nonneg_left hl hk_pos.le
            _ = k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ) * ((K * m : ℕ) : ℝ) := by
                field_simp [hn_pos.ne']
        have h2' : (Real.log 2)⁻¹ * (k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)) ≤
            (Real.log 2)⁻¹ * |k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hlog2.le)
        have h3 : (0 : ℝ) ≤ 2 / ((K * m : ℕ) : ℝ) := by positivity
        linarith
      · push Not at h2
        have h1 : k_m m / ((K * m : ℕ) : ℝ) ≤ 2 / ((K * m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h2.le hn_pos.le
        have h0 : 0 ≤ (Real.log 2)⁻¹ * |k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)| := by
          positivity
        linarith
    have hlim_m : Tendsto (fun m : ℕ ↦ k_m m * Real.log (k_m m) / (m : ℝ)) atTop (nhds 0) := by
      have heq : (fun m : ℕ ↦ k_m m * Real.log (k_m m) / (m : ℝ)) =
          fun m ↦ (K : ℝ) * (k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)) := funext fun m ↦ by
        rw [Nat.cast_mul]; field_simp [(by positivity : (K : ℝ) ≠ 0)]
      rw [heq]
      simpa using hlim.const_mul (K : ℝ)
    let N₀ : ℕ → ℝ := fun m ↦ ((K * m : ℕ) : ℝ) * pmin m
    have hN₀_top : Tendsto N₀ atTop atTop := tendsto_det_N0_atTop hK_pos hc hk hpmin hk_div
    have hN₀_ev : ∀ᶠ m in atTop, 16 ≤ N₀ m := hN₀_top.eventually (eventually_ge_atTop (16 : ℝ))
    let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
    let rate : ℕ → ℝ := fun m ↦ k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)
    let R : ℕ → ℝ := fun m ↦ Real.exp (-N₀ m) / rate m
    let δ : ℕ → ℝ := fun m ↦ √(R m) + (((K * m : ℕ) : ℝ) + 1)⁻¹
    let err16 : ℕ → ℝ := fun m ↦
      δ m + (1 + δ m) * detCellErr (N₀ m) + (1 + (δ m)⁻¹) * (M_base ^ 2 / Cw ^ 2) * R m
    let B_tot_fac : ℕ → ℝ := fun m ↦
      (((K * m : ℕ) : ℝ) * (2 * M_base) + (1 + ((K * m : ℕ) : ℝ)) * M_base) ^ 2
    let ε : ℕ → ℝ := fun m ↦
      if 16 ≤ N₀ m then err16 m else B_tot_fac m / (Cw ^ 2 * rate m)
    have hR_lim : Tendsto R atTop (nhds 0) := by
      have hr := tendsto_empty_bias_ratio_zero (c_p := (K : ℝ) * c_p)
        (pmin := fun m ↦ (K : ℝ) * pmin m)
        (by positivity) hk hp_pos hp_le_one (fun m ↦ by
          calc
            ((K : ℝ) * c_p) * (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ))
                = (K : ℝ) * (c_p * (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ))) := by ring
            _ ≤ (K : ℝ) * pmin m := mul_le_mul_of_nonneg_left (hpmin m) (Nat.cast_nonneg K))
        hlim_m
      refine hr.congr (fun m ↦ ?_)
      exact congrArg (fun x ↦ Real.exp x / rate m)
        (by dsimp only [N₀]; rw [Nat.cast_mul]; ring)
    have hR_nn : ∀ m, 0 ≤ R m := fun m ↦
      div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _).le
    have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by
      have h1 : 0 ≤ √(R m) := Real.sqrt_nonneg _
      have h2 : (0 : ℝ) < (((K * m : ℕ) : ℝ) + 1)⁻¹ := by positivity
      exact add_pos_of_nonneg_of_pos h1 h2
    have hsqrt_lim : Tendsto (fun m ↦ √(R m)) atTop (nhds 0) := by
      simpa only [Real.sqrt_zero] using hR_lim.sqrt
    have hδ_lim : Tendsto δ atTop (nhds 0) := by
      have htop_Km : Tendsto (fun m : ℕ ↦ ((K * m : ℕ) : ℝ)) atTop atTop := by
        simpa only [Nat.cast_mul] using
          (tendsto_const_nhds (x := (K : ℝ))).pos_mul_atTop (by positivity)
            tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun m : ℕ ↦ (((K * m : ℕ) : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (htop_Km.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using hsqrt_lim.add hinv
    have herr16_lim : Tendsto err16 atTop (nhds 0) := by
      have h1 : Tendsto (fun m ↦ 1 + δ m) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hδ_lim
      have hcell : Tendsto (fun m ↦ detCellErr (N₀ m)) atTop (nhds 0) :=
        tendsto_detCellErr_atTop.comp hN₀_top
      have hterm2 : Tendsto (fun m ↦ (1 + δ m) * detCellErr (N₀ m)) atTop (nhds 0) := by
        simpa only [one_mul] using h1.mul hcell
      have hratio_lim : Tendsto (fun m ↦ (1 + (δ m)⁻¹) * R m) atTop (nhds 0) := by
        have hupp : Tendsto (fun m ↦ R m + √(R m)) atTop (nhds 0) := by
          simpa only [add_zero] using hR_lim.add hsqrt_lim
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
          (Eventually.of_forall fun m ↦
            mul_nonneg (by linarith [hδ_pos m, inv_pos.mpr (hδ_pos m)]) (hR_nn m))
          (Eventually.of_forall fun m ↦ ?_)
        have hdiv_le : (δ m)⁻¹ * R m ≤ √(R m) := by
          by_cases hR0 : R m = 0
          · simp [hR0]
          · have hR_pos : 0 < R m := lt_of_le_of_ne (hR_nn m) (Ne.symm hR0)
            have hsqrt_pos : 0 < √(R m) := Real.sqrt_pos.mpr hR_pos
            have hle_d : √(R m) ≤ δ m := by
              linarith [(show (0 : ℝ) < (((K * m : ℕ) : ℝ) + 1)⁻¹ by positivity)]
            rw [inv_mul_eq_div, div_le_iff₀ (hδ_pos m)]
            calc
              R m = √(R m) * √(R m) := (Real.mul_self_sqrt (hR_nn m)).symm
              _ ≤ √(R m) * δ m := mul_le_mul_of_nonneg_left hle_d hsqrt_pos.le
        calc
          (1 + (δ m)⁻¹) * R m = R m + (δ m)⁻¹ * R m := by ring
          _ ≤ R m + √(R m) := by linarith [hdiv_le]
      have hterm3 : Tendsto (fun m ↦ (1 + (δ m)⁻¹) * (M_base ^ 2 / Cw ^ 2) * R m)
          atTop (nhds 0) := by
        have heq : (fun m ↦ (1 + (δ m)⁻¹) * (M_base ^ 2 / Cw ^ 2) * R m) =
            fun m ↦ (M_base ^ 2 / Cw ^ 2) * ((1 + (δ m)⁻¹) * R m) := funext fun m ↦ by ring
        rw [heq]
        simpa only [mul_zero] using hratio_lim.const_mul (M_base ^ 2 / Cw ^ 2)
      simpa only [add_zero] using (hδ_lim.add hterm2).add hterm3
    have hε_lim : Tendsto ε atTop (nhds 0) :=
      herr16_lim.congr' (hN₀_ev.mono fun m hm ↦ by dsimp only [ε]; simp only [hm, ↓reduceIte])
    have hε_nn : ∀ m, 0 ≤ ε m := fun m ↦ by
      dsimp only [ε]
      split_ifs with h16
      · have hδm := hδ_pos m
        have hRm := hR_nn m
        have hcm := detCellErr_nonneg h16
        dsimp only [err16]; positivity
      · have hrate_pos : 0 < rate m := Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _
        dsimp only [B_tot_fac]; positivity
    refine ⟨ε, hε_lim, hε_nn, fun m _ ↦ ?_⟩
    dsimp only [ε]
    split_ifs with h16
    · exact (detRfSquaredBias_le_of_cell_bounds hab (hk m) (hp_pos m) (hp_le_one m) rfl
        (prob m) (hprob m) S (hp_le m) (W m) (E m) (hW_meas m) (hW_bdd m)
        (hpmin_pos m) hCw (hδ_pos m) h16 (hcell m)).trans_eq
        (by dsimp only [err16, N₀, rate, R]; rw [neg_mul])
    · let Pθ := forestSplitMeasure (treeDepth (k_m m)) (prob m)
      have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure _ _ (hprob m)
      let ZMeas := clusterPointMeasure K p a b
      have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
      let DMeas := detTrainingDataMeasure K m p a b
      have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
      have hrw : detRfSquaredBias K m p (treeDepth (k_m m)) a b (prob m) S (W m) =
          ∫ zStar, ∫ D, detRfBiasTotTerm Pθ S (W m) zStar D ∂DMeas ∂ZMeas := by
        rw [detRfSquaredBias_def]
        exact integral_congr_ae (ae_of_all _ fun zStar ↦ integral_congr_ae (ae_of_all _ fun D ↦ by
          simp only [rfForestPrediction_def]
          exact integral_beta_rfTotal_eq S _ (fun i ↦ (D i).2) zStar.2))
      let B_tot : ℝ := (S.card : ℝ) * B_tot_fac m
      have hFtot_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas,
          detRfBiasTotTerm Pθ S (W m) zStar D ≤ B_tot :=
        ae_det_Ftot_le hab (prob m) (hprob m) S (hW_bdd m)
      have houter_int := integrable_det_outer_of_ae_le hab
        (measurable_detRfBiasTotTerm (Pθ := Pθ) S (hW_meas m))
        (detRfBiasTotTerm_nonneg Pθ S (W m)) hFtot_bd
      have hae_le : ∀ᵐ zStar ∂ZMeas, ∫ D, detRfBiasTotTerm Pθ S (W m) zStar D ∂DMeas ≤ B_tot := by
        filter_upwards [hFtot_bd] with zStar hzStar
        have hD_m : Measurable (detRfBiasTotTerm Pθ S (W m) zStar) := by
          change Measurable
            ((fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
              detRfBiasTotTerm Pθ S (W m) q.1 q.2) ∘ fun D ↦ (zStar, D))
          exact (measurable_detRfBiasTotTerm (Pθ := Pθ) S (hW_meas m)).comp
            (measurable_const.prodMk measurable_id)
        have hD_int := det_integrable_nonneg_of_ae_le hD_m
          (detRfBiasTotTerm_nonneg Pθ S (W m) zStar) hzStar
        exact (integral_mono_ae hD_int (integrable_const B_tot) hzStar).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      have hbd_raw :
          detRfSquaredBias K m p (treeDepth (k_m m)) a b (prob m) S (W m) ≤ B_tot := by
        rw [hrw]
        exact (integral_mono_ae houter_int (integrable_const B_tot) hae_le).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      have hrate_pos : 0 < rate m := Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _
      have hB_le : B_tot ≤
          (S.card : ℝ) * Cw ^ 2 * (1 + B_tot_fac m / (Cw ^ 2 * rate m)) * rate m := by
        have heq : (S.card : ℝ) * Cw ^ 2 * (0 + B_tot_fac m / (Cw ^ 2 * rate m)) * rate m =
            B_tot := by
          dsimp only [B_tot]
          field_simp [hCw.ne', hrate_pos.ne']; ring
        rw [← heq]
        have hS0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
        gcongr
        linarith
      exact hbd_raw.trans hB_le

end UnifiedDeterministicBiasBounds

end Papers.arxiv_2106_02589
