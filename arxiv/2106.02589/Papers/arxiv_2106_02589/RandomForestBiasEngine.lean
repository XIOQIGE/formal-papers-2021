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

public import Papers.arxiv_2106_02589.RandomForestBiasSetup

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Unified Finite-Sample and Asymptotic Squared Bias Engine (`arXiv:2106.02589`)

Unified cell-level upper bounds on both the non-empty-cell (leading + diagonal) squared bias
`rfNonemptySquaredBias` and the full squared bias `rfSquaredBias` using `Bin(n - 2, p_cell)`
Cauchy--Schwarz estimates, `Bin(n - 1, p_cell)` diagonal second-moment bounds, and empty-cell
Young's-inequality decay.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Joint Measurability, Outer Integrability, and Weight Helpers -/

section EngineHelpers

private lemma integrable_nonneg_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {B : ℝ} (hm : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hb : ∀ᵐ x ∂μ, f x ≤ B) : Integrable f μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable B ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  exact hx

private lemma integrable_outer_integral_of_ae_le {K n p : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t)
    {F : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) → ℝ} {B : ℝ}
    (hFm : Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      F q.1 q.2)
    (hF0 : ∀ zStar D, 0 ≤ F zStar D)
    (hFbd : ∀ᵐ zStar ∂clusterPointMeasure K p a b,
      ∀ᵐ D ∂trainingDataMeasure K n p a b, F zStar D ≤ B) :
    Integrable (fun zStar ↦ ∫ D, F zStar D ∂trainingDataMeasure K n p a b)
      (clusterPointMeasure K p a b) := by
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := trainingDataMeasure K n p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n p hab
  refine Integrable.of_bound hFm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    B ?_
  filter_upwards [hFbd] with zStar hz
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun D ↦ hF0 zStar D)]
  have hD_int : Integrable (F zStar) DMeas :=
    integrable_nonneg_of_ae_le (hFm.comp (measurable_const.prodMk measurable_id))
      (hF0 zStar) hz
  simpa using integral_mono_ae hD_int (integrable_const B) hz

private lemma measurable_avg_weight {K n p L : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsFiniteMeasure Pθ]
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i) (i : Fin n) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      ∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ := by
  have heq :
      (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        ∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ) =
      fun q ↦ ∑ θ : Fin L → Fin p, Pθ.real {θ} * W q.1 q.2 θ i := by
    ext q
    rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ)]
    simp_rw [smul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun θ _ ↦ (hW_meas θ i).const_mul _

private lemma one_sub_sum_avg_weight_bounds {n p L K : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsProbabilityMeasure Pθ]
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    {E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop}
    {zStar : Fin K × (Fin p → ℝ)}
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (D : Fin n → Fin K × (Fin p → ℝ)) :
    (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ =
      ∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ∂Pθ) ∧
    (0 ≤ 1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ ∧
      1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ ≤ 1) := by
  classical
  have h1_sub :
      1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ =
        ∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ∂Pθ := by
    rw [integral_sub (integrable_const _)
        (integrable_finsetSum Finset.univ fun _ _ ↦ (Integrable.of_finite : Integrable _ Pθ)),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun _ _ ↦ (Integrable.of_finite : Integrable _ Pθ)]
  refine ⟨h1_sub, ?_⟩
  rw [h1_sub]
  have hbd : ∀ θ, 0 ≤ 1 - ∑ i : Fin n, W zStar D θ i ∧
      1 - ∑ i : Fin n, W zStar D θ i ≤ 1 := fun θ ↦ by
    have hW_ite : ∀ i, W zStar D θ i =
        if E θ zStar (D i)
        then ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D k)).card : ℝ)⁻¹
        else 0 := fun i ↦ (hW_eq θ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
    rw [one_sub_weight_sum_of_eq hW_ite]
    split_ifs <;> norm_num
  refine ⟨integral_nonneg fun θ ↦ (hbd θ).1, ?_⟩
  simpa using integral_mono (Integrable.of_finite : Integrable _ Pθ)
    (integrable_const (1 : ℝ)) fun θ ↦ (hbd θ).2

private lemma integrable_prod_W_mul_Δ {n K p : ℕ}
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

private lemma abs_indicator_abs_le {α : Type*} (S : Set α) (f : α → ℝ) {z : α} {M : ℝ}
    (hM : 0 ≤ M) (hf : |f z| ≤ M) :
    |S.indicator (fun x ↦ |f x|) z| ≤ M := by
  classical
  rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z), Set.indicator_apply]
  split_ifs
  · exact hf
  · exact hM

private lemma measurable_filter_card_ne_two {n0 : ℕ} {α : Type*} [MeasurableSpace α]
    {i₁ i₂ : Fin n0} {Q : α → Prop} [DecidablePred Q] (hQ : MeasurableSet {z : α | Q z}) :
    Measurable fun D : Fin n0 → α ↦
      (Finset.univ.filter fun k : Fin n0 ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ Q (D k)).card := by
  have heq :
      (fun D : Fin n0 → α ↦
        (Finset.univ.filter fun k : Fin n0 ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ Q (D k)).card) =
      fun D ↦ ∑ k : Fin n0, if k ≠ i₁ ∧ k ≠ i₂ ∧ Q (D k) then (1 : ℕ) else 0 := by
    ext D
    rw [Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  by_cases hk : k ≠ i₁ ∧ k ≠ i₂
  · have hset : {D : Fin n0 → α | k ≠ i₁ ∧ k ≠ i₂ ∧ Q (D k)} = {D | Q (D k)} := by
      ext D; simp [hk]
    exact Measurable.ite (by rw [hset]; exact hQ.preimage (measurable_pi_apply k))
      measurable_const measurable_const
  · have hfun : (fun D : Fin n0 → α ↦ if k ≠ i₁ ∧ k ≠ i₂ ∧ Q (D k) then (1 : ℕ) else 0) =
        fun _ ↦ 0 := by
      ext D; rw [ite_eq_right_iff]; intro h; exact absurd ⟨h.1, h.2.1⟩ hk
    rw [hfun]
    exact measurable_const

private lemma measurable_filter_card_ne_one {n0 : ℕ} {α : Type*} [MeasurableSpace α]
    {i₀ : Fin n0} {Q : α → Prop} [DecidablePred Q] (hQ : MeasurableSet {z : α | Q z}) :
    Measurable fun D : Fin n0 → α ↦
      (Finset.univ.filter fun k : Fin n0 ↦ k ≠ i₀ ∧ Q (D k)).card := by
  have heq :
      (fun D : Fin n0 → α ↦
        (Finset.univ.filter fun k : Fin n0 ↦ k ≠ i₀ ∧ Q (D k)).card) =
      fun D ↦ ∑ k : Fin n0, if k ≠ i₀ ∧ Q (D k) then (1 : ℕ) else 0 := by
    ext D
    rw [Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  by_cases hk : k ≠ i₀
  · have hset : {D : Fin n0 → α | k ≠ i₀ ∧ Q (D k)} = {D | Q (D k)} := by
      ext D; simp [hk]
    exact Measurable.ite (by rw [hset]; exact hQ.preimage (measurable_pi_apply k))
      measurable_const measurable_const
  · have hfun : (fun D : Fin n0 → α ↦ if k ≠ i₀ ∧ Q (D k) then (1 : ℕ) else 0) =
        fun _ ↦ 0 := by
      ext D; rw [ite_eq_right_iff]; intro h; exact absurd h.1 hk
    rw [hfun]
    exact measurable_const

private lemma measurable_coord_diff {K n p : ℕ} (i : Fin n) (j : Fin p) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      (q.2 i).2 j - q.1.2 j :=
  ((measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply i).comp
    measurable_snd))).sub (((measurable_pi_apply j).comp measurable_snd).comp measurable_fst)

private lemma ae_Fne_le {K n p L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {prob : Fin p → unitInterval}
    (hprob : ∑ j : Fin p, (prob j : ℝ) = 1) (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1) :
    ∀ᵐ zStar ∂clusterPointMeasure K p a b,
      ∀ᵐ D ∂trainingDataMeasure K n p a b,
        (∑ j ∈ S, (∑ i : Fin n,
          (∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) *
            ((D i).2 j - zStar.2 j)) ^ 2) ≤
          (S.card : ℝ) * (n : ℝ) ^ 2 *
            (2 * (Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|)) ^ 2 := by
  have : IsProbabilityMeasure (forestSplitMeasure L prob) :=
    isProbabilityMeasure_forestSplitMeasure L prob hprob
  filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab] with zStar hzStar
  filter_upwards [trainingDataMeasure_ae_mem_Ioo (n := n) (p := p) hab] with D hD
  refine (Finset.sum_le_sum fun j _ ↦
    abs_sum_weight_mul_sub_sq_le (Pθ := forestSplitMeasure L prob) hW_bdd hzStar hD j).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end EngineHelpers

/-! ### Section 2: Coordinate-Wise Training-Sample Bounds -/

section CoordinateTrainingBounds

private lemma integral_diag_theta_le {K n p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (hn : 1 ≤ n) (i₀ : Fin n) (zStar : Fin K × (Fin p → ℝ))
    (j : Fin p) (W_fn : (Fin n → Fin K × (Fin p → ℝ)) → Fin n → ℝ)
    (E_fn : (Fin K × (Fin p → ℝ)) → Prop)
    (hW_eq : ∀ D i, W_fn D i = rfIndicatorCellWeight E_fn D i)
    (hE_meas : MeasurableSet {z | E_fn z})
    {M_x pmin Cw s : ℝ}
    (hZ_bdd : ∀ᵐ z ∂clusterPointMeasure K p a b, |z.2 j - zStar.2 j| ≤ M_x)
    (hD_bdd : ∀ᵐ D ∂trainingDataMeasure K n p a b, ∀ i : Fin n, |(D i).2 j - zStar.2 j| ≤ M_x)
    (hW_measD : Measurable fun D ↦ W_fn D i₀)
    (hW_le1 : ∀ D, 0 ≤ W_fn D i₀ ∧ W_fn D i₀ ≤ 1)
    (hpmin : 0 < pmin) (_hCw : 0 ≤ Cw) (_hs : 0 ≤ s)
    (hp_lb : pmin ≤ (clusterPointMeasure K p a b).real {z | E_fn z})
    (hL2 : ∀ z, E_fn z → |z.2 j - zStar.2 j| ≤ 2 * Cw * s) :
    ∫ D : Fin n → Fin K × (Fin p → ℝ), W_fn D i₀ ^ 2 * ((D i₀).2 j - zStar.2 j) ^ 2
        ∂trainingDataMeasure K n p a b ≤
      (8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 * s ^ 2 := by
  classical
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := trainingDataMeasure K n p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n p hab
  have hW_ite : ∀ D i, W_fn D i =
      if E_fn (D i)
      then ((Finset.univ.filter fun k : Fin n ↦ E_fn (D k)).card : ℝ)⁻¹
      else 0 := fun D i ↦ (hW_eq D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  let Δ : (Fin K × (Fin p → ℝ)) → ℝ := fun z ↦ z.2 j - zStar.2 j
  have hΔ_meas : Measurable Δ := (measurable_pi_apply j).comp measurable_snd |>.sub_const _
  let T1 : (Fin n → Fin K × (Fin p → ℝ)) → ℕ := fun D ↦
    (Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ E_fn (D k)).card
  let F : (Fin K × (Fin p → ℝ)) → ℝ := fun z ↦ if E_fn z then Δ z ^ 2 else 0
  let G : (Fin n → Fin K × (Fin p → ℝ)) → ℝ := fun D ↦ ((1 + (T1 D : ℝ)) ^ 2)⁻¹
  have hdom : ∀ D, W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2 ≤ F (D i₀) * G D := fun D ↦ by
    have hw := weight_le_inv_one_of_eq (hW_ite D) i₀
    have hwsq : W_fn D i₀ ^ 2 ≤
        if E_fn (D i₀)
        then ((1 + ((Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ E_fn (D k)).card : ℝ)) ^ 2)⁻¹
        else 0 := by
      have h2 := pow_le_pow_left₀ (hW_le1 D).1 hw 2
      by_cases hE : E_fn (D i₀)
      · simpa only [hE, ↓reduceIte, inv_pow] using h2
      · simpa only [hE, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          using h2
    refine (mul_le_mul_of_nonneg_right hwsq (sq_nonneg _)).trans_eq ?_
    dsimp only [F, G, T1]
    by_cases hE : E_fn (D i₀)
    · simp only [hE, ↓reduceIte, mul_comm]
    · simp only [hE, ↓reduceIte, zero_mul]
  have hint_lhs : Integrable (fun D ↦ W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2) DMeas :=
    integrable_W_sq_mul_Δ_sq hW_measD hΔ_meas hW_le1 hD_bdd
  have hF_meas : Measurable F := Measurable.ite hE_meas (hΔ_meas.pow_const 2) measurable_const
  have hF_int : Integrable F ZMeas := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (M_x ^ 2) ?_
    filter_upwards [hZ_bdd] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [F]; split_ifs <;> positivity)]
    dsimp only [F]; split_ifs
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    · exact sq_nonneg M_x
  have hT_meas : Measurable T1 := measurable_filter_card_ne_one hE_meas
  have hG_meas : Measurable G :=
    ((measurable_const.add (measurable_from_top.comp hT_meas)).pow_const 2).inv
  have hG_le1 : ∀ D, ‖G D‖ ≤ 1 := fun D ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [G]; positivity)]
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ 1 + (T1 D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T1 D)]
      nlinarith)
  have hG_int : Integrable G DMeas :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ hG_le1)
  have hFG_int : Integrable (fun D ↦ F (D i₀) * G D) DMeas := by
    refine Integrable.of_bound
      ((hF_meas.comp (measurable_pi_apply i₀)).mul hG_meas).aestronglyMeasurable (M_x ^ 2) ?_
    filter_upwards [hD_bdd] with D hD
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |F (D i₀)| ≤ M_x ^ 2 := by
      dsimp only [F]; split_ifs
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD i₀) 2
      · simpa using sq_nonneg M_x
    have hg := hG_le1 D; rw [Real.norm_eq_abs] at hg
    nlinarith [abs_nonneg (F (D i₀)), abs_nonneg (G D)]
  have hG_indep : ∀ D D' : Fin n → Fin K × (Fin p → ℝ),
      (∀ k ≠ i₀, D k = D' k) → G D = G D' := fun D D' hD' ↦ by
    dsimp only [G, T1]
    have hf : (Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ E_fn (D k)) =
        Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ E_fn (D' k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hk1, hk2⟩ <;> refine ⟨hk1, ?_⟩
      · rwa [← hD' k hk1]
      · rwa [hD' k hk1]
    rw [hf]
  have hDMeas : DMeas = Measure.pi fun _ : Fin n ↦ ZMeas := trainingDataMeasure_def K n p a b
  have hmono := integral_mono hint_lhs hFG_int hdom
  have hsplit1 : ∫ D, F (D i₀) * G D ∂DMeas = (∫ z, F z ∂ZMeas) * ∫ D, G D ∂DMeas := by
    rw [hDMeas]
    exact integral_pi_splitOne ZMeas i₀ F G hG_indep hF_int (by rwa [← hDMeas])
  have hF_le : ∫ z, F z ∂ZMeas ≤ ZMeas.real {z | E_fn z} * (4 * Cw ^ 2 * s ^ 2) := by
    have hpt : ∀ z, F z ≤ (if E_fn z then (1 : ℝ) else 0) * (4 * Cw ^ 2 * s ^ 2) := fun z ↦ by
      dsimp only [F]
      split_ifs with hE
      · rw [one_mul]
        calc
          Δ z ^ 2 = |Δ z| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * Cw * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hL2 z hE) 2
          _ = 4 * Cw ^ 2 * s ^ 2 := by ring
      · simp
    have hind_int : Integrable (fun z ↦ (if E_fn z then (1 : ℝ) else 0) *
        (4 * Cw ^ 2 * s ^ 2)) ZMeas :=
      ((Integrable.indicator (integrable_const (1 : ℝ)) hE_meas).congr
        (ae_of_all _ fun z ↦ by simp [Set.indicator])).mul_const _
    have hm := integral_mono hF_int hind_int hpt
    rw [integral_mul_const] at hm
    have hind_eq : ∫ z, (if E_fn z then (1 : ℝ) else 0) ∂ZMeas = ZMeas.real {z | E_fn z} := by
      rw [show (fun z ↦ if E_fn z then (1 : ℝ) else 0) =
          ({z | E_fn z} : Set (Fin K × (Fin p → ℝ))).indicator 1 from by
        ext z; simp [Set.indicator], integral_indicator_one hE_meas]
    rwa [hind_eq] at hm
  have hpE : 0 < ZMeas.real {z | E_fn z} := hpmin.trans_le hp_lb
  have hlaw : HasLaw T1 Bin(n - 1,
      ⟨ZMeas.real {z | E_fn z}, measureReal_nonneg, measureReal_le_one⟩) DMeas := by
    rw [hDMeas]
    exact hasLaw_count_filter_ne_one ZMeas i₀ hE_meas rfl
  have hbin : ∫ D, G D ∂DMeas ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1) * ZMeas.real {z | E_fn z} ^ 2) := by
    have hcomp : ∫ D, G D ∂DMeas =
        ∫ z : ℕ, ((1 + (z : ℝ)) ^ 2)⁻¹
          ∂Bin(n - 1, ⟨ZMeas.real {z | E_fn z}, measureReal_nonneg, measureReal_le_one⟩) :=
      hlaw.integral_comp (f := fun z : ℕ ↦ ((1 + (z : ℝ)) ^ 2)⁻¹)
        Measurable.of_discrete.aestronglyMeasurable
    rw [hcomp]
    have hb := integral_inv_one_add_sq_binomial_le_two (n - 1)
      (p := ⟨ZMeas.real {z | E_fn z}, measureReal_nonneg, measureReal_le_one⟩) hpE
    have hc1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn]; ring
    have hc2 : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by rw [Nat.cast_sub hn]; ring
    rwa [hc1, hc2] at hb
  have hG_nn : 0 ≤ ∫ D, G D ∂DMeas := integral_nonneg fun D ↦ by dsimp only [G]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  calc
    ∫ D, W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas
        ≤ ∫ D, F (D i₀) * G D ∂DMeas := hmono
    _ = (∫ z, F z ∂ZMeas) * ∫ D, G D ∂DMeas := hsplit1
    _ ≤ (ZMeas.real {z | E_fn z} * (4 * Cw ^ 2 * s ^ 2)) *
          (2 / ((n : ℝ) * ((n : ℝ) + 1) * ZMeas.real {z | E_fn z} ^ 2)) :=
        mul_le_mul hF_le hbin hG_nn (by positivity)
    _ = (8 / ((n : ℝ) * ((n : ℝ) + 1) * ZMeas.real {z | E_fn z})) * Cw ^ 2 * s ^ 2 := by
        field_simp [hpE.ne', hn_pos.ne']; ring
    _ ≤ (8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 * s ^ 2 := by gcongr

private lemma integral_offdiag_theta_le {K n p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (hn : 2 ≤ n) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (zStar : Fin K × (Fin p → ℝ)) (j : Fin p)
    (W₁ W₂ : (Fin n → Fin K × (Fin p → ℝ)) → Fin n → ℝ)
    (E₁ E₂ : (Fin K × (Fin p → ℝ)) → Prop)
    (hW₁ : ∀ D i, W₁ D i = rfIndicatorCellWeight E₁ D i)
    (hW₂ : ∀ D i, W₂ D i = rfIndicatorCellWeight E₂ D i)
    (hE₁ : MeasurableSet {z | E₁ z}) (hE₂ : MeasurableSet {z | E₂ z})
    {M_x pmin Cw s₁ s₂ : ℝ} (hM_nonneg : 0 ≤ M_x)
    (hZ_bdd : ∀ᵐ z ∂clusterPointMeasure K p a b, |z.2 j - zStar.2 j| ≤ M_x)
    (hD_bdd : ∀ᵐ D ∂trainingDataMeasure K n p a b, ∀ i : Fin n, |(D i).2 j - zStar.2 j| ≤ M_x)
    (hW₁_meas : Measurable fun D ↦ W₁ D i₁) (hW₂_meas : Measurable fun D ↦ W₂ D i₂)
    (hW₁_le1 : ∀ D, 0 ≤ W₁ D i₁ ∧ W₁ D i₁ ≤ 1) (hW₂_le1 : ∀ D, 0 ≤ W₂ D i₂ ∧ W₂ D i₂ ≤ 1)
    (hpmin : 0 < pmin) (hCw : 0 ≤ Cw) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hp₁ : pmin ≤ (clusterPointMeasure K p a b).real {z | E₁ z})
    (hp₂ : pmin ≤ (clusterPointMeasure K p a b).real {z | E₂ z})
    (hL₁ : ∫ z, Set.indicator {z | E₁ z} (fun z ↦ |z.2 j - zStar.2 j|) z
        ∂(clusterPointMeasure K p a b) ≤
      (clusterPointMeasure K p a b).real {z | E₁ z} * Cw * s₁)
    (hL₂ : ∫ z, Set.indicator {z | E₂ z} (fun z ↦ |z.2 j - zStar.2 j|) z
        ∂(clusterPointMeasure K p a b) ≤
      (clusterPointMeasure K p a b).real {z | E₂ z} * Cw * s₂) :
    ∫ D : Fin n → Fin K × (Fin p → ℝ),
        W₁ D i₁ * W₂ D i₂ * ((D i₁).2 j - zStar.2 j) * ((D i₂).2 j - zStar.2 j)
        ∂trainingDataMeasure K n p a b ≤
      (1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) * Cw ^ 2 * (s₁ * s₂) := by
  classical
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := trainingDataMeasure K n p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n p hab
  have hW₁_ite : ∀ D i, W₁ D i =
      if E₁ (D i) then ((Finset.univ.filter fun k : Fin n ↦ E₁ (D k)).card : ℝ)⁻¹ else 0 :=
    fun D i ↦ (hW₁ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  have hW₂_ite : ∀ D i, W₂ D i =
      if E₂ (D i) then ((Finset.univ.filter fun k : Fin n ↦ E₂ (D k)).card : ℝ)⁻¹ else 0 :=
    fun D i ↦ (hW₂ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  let Δ : (Fin K × (Fin p → ℝ)) → ℝ := fun z ↦ z.2 j - zStar.2 j
  have hΔ_meas : Measurable Δ := (measurable_pi_apply j).comp measurable_snd |>.sub_const _
  let T1 : (Fin n → Fin K × (Fin p → ℝ)) → ℕ := fun D ↦
    (Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ E₁ (D k)).card
  let T2 : (Fin n → Fin K × (Fin p → ℝ)) → ℕ := fun D ↦
    (Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ E₂ (D k)).card
  let F1 : (Fin K × (Fin p → ℝ)) → ℝ :=
    Set.indicator {z | E₁ z} (fun z ↦ |z.2 j - zStar.2 j|)
  let F2 : (Fin K × (Fin p → ℝ)) → ℝ :=
    Set.indicator {z | E₂ z} (fun z ↦ |z.2 j - zStar.2 j|)
  let G : (Fin n → Fin K × (Fin p → ℝ)) → ℝ := fun D ↦
    ((1 + (T1 D : ℝ)) * (1 + (T2 D : ℝ)))⁻¹
  have hdom : ∀ D, W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ≤ F1 (D i₁) * F2 (D i₂) * G D :=
    fun D ↦ by
      have hw1 := weight_le_inv_two_of_eq (hW₁_ite D) (i₁ := i₁) (i₂ := i₂)
      have hw2 := weight_le_inv_two_of_eq (hW₂_ite D) (i₁ := i₂) (i₂ := i₁)
      have hT2_eq : (Finset.univ.filter fun k : Fin n ↦ k ≠ i₂ ∧ k ≠ i₁ ∧ E₂ (D k)).card =
          T2 D := by
        congr 1; ext k; simp [and_comm, and_left_comm, and_assoc]
      rw [hT2_eq] at hw2
      have h1 : W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ≤
          W₁ D i₁ * W₂ D i₂ * |Δ (D i₁)| * |Δ (D i₂)| := by
        have hw_nn : 0 ≤ W₁ D i₁ * W₂ D i₂ := mul_nonneg (hW₁_le1 D).1 (hW₂_le1 D).1
        calc
          W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂)
              = (W₁ D i₁ * W₂ D i₂) * (Δ (D i₁) * Δ (D i₂)) := by ring
          _ ≤ (W₁ D i₁ * W₂ D i₂) * (|Δ (D i₁)| * |Δ (D i₂)|) :=
              mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) hw_nn
          _ = W₁ D i₁ * W₂ D i₂ * |Δ (D i₁)| * |Δ (D i₂)| := by ring
      have h2 : W₁ D i₁ * W₂ D i₂ ≤
          (if E₁ (D i₁) then (1 + (T1 D : ℝ))⁻¹ else 0) *
          (if E₂ (D i₂) then (1 + (T2 D : ℝ))⁻¹ else 0) :=
        mul_le_mul hw1 hw2 (hW₂_le1 D).1 (by split_ifs <;> positivity)
      have h3 : (if E₁ (D i₁) then (1 + (T1 D : ℝ))⁻¹ else 0) *
            (if E₂ (D i₂) then (1 + (T2 D : ℝ))⁻¹ else 0) *
            |Δ (D i₁)| * |Δ (D i₂)| =
          F1 (D i₁) * F2 (D i₂) * G D := by
        dsimp only [F1, F2, G, Δ]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases hA : E₁ (D i₁) <;> by_cases hB : E₂ (D i₂) <;>
          simp only [hA, hB, ↓reduceIte, mul_zero, zero_mul, mul_inv]; ring
      exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        (abs_nonneg _)).trans_eq h3)
  have hint_lhs : Integrable (fun D ↦ W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂)) DMeas :=
    integrable_prod_W_mul_Δ hW₁_meas hW₂_meas hΔ_meas hW₁_le1 hW₂_le1 hD_bdd
  have hF1_meas : Measurable F1 := (continuous_abs.measurable.comp hΔ_meas).indicator hE₁
  have hF2_meas : Measurable F2 := (continuous_abs.measurable.comp hΔ_meas).indicator hE₂
  have hF_int : ∀ (F : (Fin K × (Fin p → ℝ)) → ℝ) (E₀ : (Fin K × (Fin p → ℝ)) → Prop),
      F = Set.indicator {z | E₀ z} (fun z ↦ |z.2 j - zStar.2 j|) →
      Measurable F → Integrable F ZMeas := fun F E₀ hFeq hFm ↦ by
    refine Integrable.of_bound hFm.aestronglyMeasurable M_x ?_
    filter_upwards [hZ_bdd] with z hz
    rw [hFeq, Real.norm_eq_abs]
    exact abs_indicator_abs_le _ _ hM_nonneg hz
  have hF1_int : Integrable F1 ZMeas := hF_int F1 E₁ rfl hF1_meas
  have hF2_int : Integrable F2 ZMeas := hF_int F2 E₂ rfl hF2_meas
  have hT1_meas : Measurable T1 := measurable_filter_card_ne_two hE₁
  have hT2_meas : Measurable T2 := measurable_filter_card_ne_two hE₂
  have hG_meas : Measurable G :=
    (((measurable_const.add (measurable_from_top.comp hT1_meas)).mul
      (measurable_const.add (measurable_from_top.comp hT2_meas)))).inv
  have hG_le1 : ∀ D, ‖G D‖ ≤ 1 := fun D ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [G]; positivity)]
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ 1 + (T1 D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T1 D)]
      have : (1 : ℝ) ≤ 1 + (T2 D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T2 D)]
      nlinarith)
  have hG_int : Integrable G DMeas :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ hG_le1)
  have hF2G_int : Integrable (fun D ↦ F2 (D i₂) * G D) DMeas := by
    refine Integrable.of_bound
      ((hF2_meas.comp (measurable_pi_apply i₂)).mul hG_meas).aestronglyMeasurable M_x ?_
    filter_upwards [hD_bdd] with D hD
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |F2 (D i₂)| ≤ M_x := abs_indicator_abs_le _ _ hM_nonneg (hD i₂)
    have hg := hG_le1 D; rw [Real.norm_eq_abs] at hg
    exact (mul_le_mul h2 hg (abs_nonneg _) hM_nonneg).trans_eq (mul_one M_x)
  have hRHS_int : Integrable (fun D ↦ F1 (D i₁) * F2 (D i₂) * G D) DMeas := by
    refine Integrable.of_bound
      (((hF1_meas.comp (measurable_pi_apply i₁)).mul
        (hF2_meas.comp (measurable_pi_apply i₂))).mul hG_meas).aestronglyMeasurable
      (M_x ^ 2) ?_
    filter_upwards [hD_bdd] with D hD
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |F1 (D i₁)| ≤ M_x := abs_indicator_abs_le _ _ hM_nonneg (hD i₁)
    have h2 : |F2 (D i₂)| ≤ M_x := abs_indicator_abs_le _ _ hM_nonneg (hD i₂)
    have hg := hG_le1 D; rw [Real.norm_eq_abs] at hg
    have h12 : |F1 (D i₁)| * |F2 (D i₂)| ≤ M_x ^ 2 :=
      (mul_le_mul h1 h2 (abs_nonneg _) hM_nonneg).trans_eq (sq M_x).symm
    exact (mul_le_mul h12 hg (abs_nonneg _) (sq_nonneg M_x)).trans_eq (mul_one (M_x ^ 2))
  have hG_indep : ∀ D D' : Fin n → Fin K × (Fin p → ℝ),
      (∀ k, k ≠ i₁ → k ≠ i₂ → D k = D' k) → G D = G D' := fun D D' hD' ↦ by
    dsimp only [G, T1, T2]
    rw [filter_ne_two_congr hD', filter_ne_two_congr (Q := E₂) hD']
  have hDMeas : DMeas = Measure.pi fun _ : Fin n ↦ ZMeas := trainingDataMeasure_def K n p a b
  have hmono := integral_mono hint_lhs hRHS_int hdom
  have hsplit2 : ∫ D, F1 (D i₁) * F2 (D i₂) * G D ∂DMeas =
      (∫ z, F1 z ∂ZMeas) * (∫ z, F2 z ∂ZMeas) * ∫ D, G D ∂DMeas := by
    rw [hDMeas]
    exact integral_pi_splitTwo ZMeas hne F1 F2 G hG_indep hF1_int hF2_int (by rwa [← hDMeas])
      (by rwa [← hDMeas])
  have hlaw1 : HasLaw T1 Bin(n - 2,
      ⟨ZMeas.real {z | E₁ z}, measureReal_nonneg, measureReal_le_one⟩) DMeas := by
    rw [hDMeas]
    exact hasLaw_count_filter_ne_two ZMeas hne hE₁ rfl
  have hlaw2 : HasLaw T2 Bin(n - 2,
      ⟨ZMeas.real {z | E₂ z}, measureReal_nonneg, measureReal_le_one⟩) DMeas := by
    rw [hDMeas]
    exact hasLaw_count_filter_ne_two ZMeas hne hE₂ rfl
  have hCS := integral_inv_one_add_mul_cauchy_schwarz hpmin hp₁ hp₂ hlaw1 hlaw2
  have hcast1 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; ring
  have hcast2 : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by rw [Nat.cast_sub hn]; ring
  have hcast3 : ((n - 2 : ℕ) : ℝ) + 3 = (n : ℝ) + 1 := by rw [Nat.cast_sub hn]; ring
  rw [hcast1, hcast2, hcast3] at hCS
  have hp1_pos : 0 < ZMeas.real {z | E₁ z} := hpmin.trans_le hp₁
  have hp2_pos : 0 < ZMeas.real {z | E₂ z} := hpmin.trans_le hp₂
  have hF2_nn : 0 ≤ ∫ z, F2 z ∂ZMeas :=
    integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z
  have hG_nn : 0 ≤ ∫ D, G D ∂DMeas := integral_nonneg fun D ↦ by dsimp only [G]; positivity
  have hn_pos : (0 : ℝ) < ((n : ℝ) - 1) * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc
    ∫ D, W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas
        ≤ ∫ D, F1 (D i₁) * F2 (D i₂) * G D ∂DMeas := hmono
    _ = (∫ z, F1 z ∂ZMeas) * (∫ z, F2 z ∂ZMeas) * ∫ D, G D ∂DMeas := hsplit2
    _ ≤ (ZMeas.real {z | E₁ z} * Cw * s₁) * (ZMeas.real {z | E₂ z} * Cw * s₂) *
          ((1 + 3 / (((n : ℝ) + 1) * pmin)) /
            (((n : ℝ) - 1) * (n : ℝ) * ZMeas.real {z | E₁ z} * ZMeas.real {z | E₂ z})) := by
        refine mul_le_mul (mul_le_mul hL₁ hL₂ hF2_nn (by positivity)) hCS hG_nn (by positivity)
    _ = (1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) * Cw ^ 2 * (s₁ * s₂) := by
        field_simp [hp1_pos.ne', hp2_pos.ne', hn_pos.ne']

private lemma integral_training_nonempty_coord_le {K n p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t) (hn : 2 ≤ n)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (zStar : Fin K × (Fin p → ℝ)) (j : Fin p)
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z})
    {pmin Cw : ℝ} (hpmin : 0 < pmin) (hCw : 0 ≤ Cw)
    (hp_lb : ∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z})
    (hL1 : ∀ θ,
      ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
          ∂(clusterPointMeasure K p a b) ≤
        (clusterPointMeasure K p a b).real {z | E θ zStar z} * Cw *
          (2 : ℝ) ^ (-(splitCount θ j : ℤ)))
    (hL2 : ∀ θ z, E θ zStar z →
      |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) :
    ∫ D : Fin n → Fin K × (Fin p → ℝ),
        (∑ i : Fin n,
          (∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) *
            ((D i).2 j - zStar.2 j)) ^ 2
        ∂(trainingDataMeasure K n p a b) ≤
      Cw ^ 2 * (1 + 11 / (((n : ℝ) + 1) * pmin)) * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
  classical
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := trainingDataMeasure K n p a b
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n p hab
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
  have hZ_bdd : ∀ᵐ z ∂ZMeas, |Δ z| ≤ M_x := by
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab] with z hz
    have ha := abs_coord_le_sup_of_mem_Ioo hz j
    calc
      |Δ z| = |z.2 j - zStar.2 j| := rfl
      _ ≤ |z.2 j| + |zStar.2 j| := abs_sub _ _
      _ ≤ M_x := by dsimp only [M_x]; linarith
  have hD_bdd : ∀ᵐ D ∂DMeas, ∀ i : Fin n, |Δ (D i)| ≤ M_x := by
    dsimp only [DMeas]
    rw [trainingDataMeasure_def, eventually_all]
    intro i
    have hev := (measurePreserving_eval (fun _ : Fin n ↦ ZMeas) i).quasiMeasurePreserving
    exact hev.ae hZ_bdd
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
  have hw_eq_sum : ∀ D i, w D i = ∑ θ : Fin L → Fin p, Pθ.real {θ} * W zStar D θ i := by
    intro D i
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
    integrable_prod_W_mul_Δ (hw_meas i₁) (hw_meas i₂) hΔ_meas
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
  have hoff_term : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
      ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas ≤
        (1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) *
          Cw ^ 2 * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
    intro i₁ i₂ hne
    have hexp_w :
        (fun D ↦ w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂)) =
        fun D ↦ ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p,
          (Pθ.real {θ} * Pθ.real {θ'}) *
            (W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂)) := by
      ext D
      rw [hw_eq_sum D i₁, hw_eq_sum D i₂, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun θ' _ ↦ by ring
    have hint_θ : ∀ θ θ' : Fin L → Fin p,
        Integrable (fun D ↦ W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂)) DMeas :=
      fun θ θ' ↦ integrable_prod_W_mul_Δ (hW_measD θ i₁) (hW_measD θ' i₂) hΔ_meas
        (fun D ↦ hW_le1 θ D i₁) (fun D ↦ hW_le1 θ' D i₂) hD_bdd
    rw [hexp_w, integral_finsetSum Finset.univ fun θ _ ↦
        integrable_finsetSum Finset.univ fun θ' _ ↦ (hint_θ θ θ').const_mul _]
    have hθθ' : ∀ θ θ' : Fin L → Fin p,
        ∫ D, (Pθ.real {θ} * Pθ.real {θ'}) *
            (W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂)) ∂DMeas ≤
          (Pθ.real {θ} * Pθ.real {θ'}) *
            ((1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) * Cw ^ 2 *
              ((2 : ℝ) ^ (-(splitCount θ j : ℤ)) *
                (2 : ℝ) ^ (-(splitCount θ' j : ℤ)))) := fun θ θ' ↦ by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact integral_offdiag_theta_le hab hn hne zStar j
        (fun D ↦ W zStar D θ) (fun D ↦ W zStar D θ') (E θ zStar) (E θ' zStar)
        (hW_eq θ) (hW_eq θ') (hE_meas θ) (hE_meas θ')
        hM_nonneg hZ_bdd hD_bdd (hW_measD θ i₁) (hW_measD θ' i₂)
        (fun D ↦ hW_le1 θ D i₁) (fun D ↦ hW_le1 θ' D i₂)
        hpmin hCw (by positivity) (by positivity)
        (hp_lb θ) (hp_lb θ') (hL1 θ) (hL1 θ')
    have hsum_θ :
        (∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p,
          (Pθ.real {θ} * Pθ.real {θ'}) *
            ((1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) * Cw ^ 2 *
              ((2 : ℝ) ^ (-(splitCount θ j : ℤ)) * (2 : ℝ) ^ (-(splitCount θ' j : ℤ))))) ≤
          (1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) * Cw ^ 2 *
            (1 - 3 * (prob j : ℝ) / 4) ^ L := by
      have hfactor :
          (∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p,
            (Pθ.real {θ} * Pθ.real {θ'}) *
              ((1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) * Cw ^ 2 *
                ((2 : ℝ) ^ (-(splitCount θ j : ℤ)) * (2 : ℝ) ^ (-(splitCount θ' j : ℤ))))) =
          ((1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) * Cw ^ 2) *
            ((∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) *
              (∑ θ' : Fin L → Fin p, Pθ.real {θ'} * (2 : ℝ) ^ (-(splitCount θ' j : ℤ)))) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun θ' _ ↦ by ring
      rw [hfactor]
      have hsq :
          (∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 ≤
            (1 - 3 * (prob j : ℝ) / 4) ^ L := by
        rw [← hint_splitCount]
        have hcs := integral_mul_le_sqrt_mul_sqrt
          (P := Pθ) (f := fun θ : Fin L → Fin p ↦ (2 : ℝ) ^ (-(splitCount θ j : ℤ)))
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
      rw [← sq]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      refine mul_le_mul_of_nonneg_left hsq ?_
      exact mul_nonneg (div_nonneg (by positivity)
        (mul_nonneg (by linarith) (Nat.cast_nonneg n))) (sq_nonneg Cw)
    have hinner_swap :
        (∑ θ : Fin L → Fin p, ∫ D, ∑ θ' : Fin L → Fin p, (Pθ.real {θ} * Pθ.real {θ'}) *
            (W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂)) ∂DMeas) =
          ∑ θ : Fin L → Fin p, ∑ θ' : Fin L → Fin p,
            ∫ D, (Pθ.real {θ} * Pθ.real {θ'}) *
              (W zStar D θ i₁ * W zStar D θ' i₂ * Δ (D i₁) * Δ (D i₂)) ∂DMeas :=
      Finset.sum_congr rfl fun θ _ ↦
        integral_finsetSum Finset.univ fun θ' _ ↦ (hint_θ θ θ').const_mul _
    rw [hinner_swap]
    exact (Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun θ' _ ↦ hθθ' θ θ').trans hsum_θ
  have hdiag_term : ∀ i₀ : Fin n,
      ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas ≤
        (8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 *
          (1 - 3 * (prob j : ℝ) / 4) ^ L := by
    intro i₀
    have hcs_w : ∀ D, w D i₀ ^ 2 ≤ ∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ := fun D ↦ by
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
    have hexp_sqW : ∀ D,
        (∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ) * Δ (D i₀) ^ 2 =
          ∑ θ : Fin L → Fin p, Pθ.real {θ} * (W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2) := fun D ↦ by
      rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ _ ↦ by rw [smul_eq_mul]; ring
    have hint_θ_sq : ∀ θ : Fin L → Fin p,
        Integrable (fun D ↦ W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2) DMeas := fun θ ↦
      integrable_W_sq_mul_Δ_sq (hW_measD θ i₀) hΔ_meas (fun D ↦ hW_le1 θ D i₀) hD_bdd
    have hint_rhs : Integrable (fun D ↦ ∑ θ : Fin L → Fin p,
        Pθ.real {θ} * (W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2)) DMeas :=
      integrable_finsetSum Finset.univ fun θ _ ↦ (hint_θ_sq θ).const_mul _
    have hint_diag_lhs : Integrable (fun D ↦ w D i₀ ^ 2 * Δ (D i₀) ^ 2) DMeas :=
      (hint_prod i₀ i₀).congr (ae_of_all _ fun D ↦ by ring)
    have hdiag_mono :
        ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas ≤
          ∑ θ : Fin L → Fin p, Pθ.real {θ} *
            ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas := by
      have h1 : ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas ≤
          ∫ D, (∫ θ : Fin L → Fin p, W zStar D θ i₀ ^ 2 ∂Pθ) * Δ (D i₀) ^ 2 ∂DMeas := by
        refine integral_mono hint_diag_lhs (by simpa only [hexp_sqW] using hint_rhs) fun D ↦
          mul_le_mul_of_nonneg_right (hcs_w D) (sq_nonneg _)
      refine h1.trans_eq ?_
      simp_rw [hexp_sqW]
      rw [integral_finsetSum Finset.univ fun θ _ ↦ (hint_θ_sq θ).const_mul _]
      refine Finset.sum_congr rfl fun θ _ ↦ integral_const_mul _ _
    have hθ_diag : ∀ θ : Fin L → Fin p,
        ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas ≤
          (8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 *
            (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := fun θ ↦ by
      have hpow : ((2 : ℝ) ^ (-(splitCount θ j : ℤ))) ^ 2 =
          (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      have hcall := integral_diag_theta_le hab (by omega) i₀ zStar j (fun D ↦ W zStar D θ)
        (E θ zStar) (hW_eq θ) (hE_meas θ) (M_x := M_x) hZ_bdd hD_bdd
        (hW_measD θ i₀) (fun D ↦ hW_le1 θ D i₀) hpmin hCw (by positivity)
        (hp_lb θ) (hL2 θ)
      exact hcall.trans_eq (by rw [hpow])
    refine hdiag_mono.trans ?_
    calc
      ∑ θ : Fin L → Fin p, Pθ.real {θ} * ∫ D, W zStar D θ i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas
          ≤ ∑ θ : Fin L → Fin p, Pθ.real {θ} *
              ((8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 *
                (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ)))) :=
            Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hθ_diag θ) measureReal_nonneg
      _ = (8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 *
            ∑ θ : Fin L → Fin p, Pθ.real {θ} * (2 : ℝ) ^ (-(2 * (splitCount θ j : ℤ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ by ring
      _ = (8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
          rw [hint_splitCount]
  have hoff_sum :
      (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) ≤
        Cw ^ 2 * (1 + 3 / (((n : ℝ) + 1) * pmin)) * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
    have hpt :
        (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) ≤
          ∑ i₁ : Fin n, ∑ _i₂ ∈ Finset.univ.erase i₁,
            ((1 + 3 / (((n : ℝ) + 1) * pmin)) / (((n : ℝ) - 1) * (n : ℝ)) *
              Cw ^ 2 * (1 - 3 * (prob j : ℝ) / 4) ^ L) :=
      Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ hi₂ ↦
        hoff_term (Finset.ne_of_mem_erase hi₂).symm
    refine hpt.trans_eq ?_
    have hcard : ∀ i₁ : Fin n, ((Finset.univ.erase i₁).card : ℝ) = (n : ℝ) - 1 := fun i₁ ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn_ne, hnm1_ne]
  have hdiag_sum :
      (∑ i₀ : Fin n, ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) ≤
        Cw ^ 2 * (8 / (((n : ℝ) + 1) * pmin)) * (1 - 3 * (prob j : ℝ) / 4) ^ L := by
    have hpt :
        (∑ i₀ : Fin n, ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas) ≤
          ∑ _i₀ : Fin n,
            ((8 / ((n : ℝ) * ((n : ℝ) + 1) * pmin)) * Cw ^ 2 *
              (1 - 3 * (prob j : ℝ) / 4) ^ L) :=
      Finset.sum_le_sum fun i₀ _ ↦ hdiag_term i₀
    refine hpt.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  calc
    (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∫ D, w D i₁ * w D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas) +
      (∑ i₀ : Fin n, ∫ D, w D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas)
        ≤ Cw ^ 2 * (1 + 3 / (((n : ℝ) + 1) * pmin)) * (1 - 3 * (prob j : ℝ) / 4) ^ L +
          Cw ^ 2 * (8 / (((n : ℝ) + 1) * pmin)) * (1 - 3 * (prob j : ℝ) / 4) ^ L :=
          add_le_add hoff_sum hdiag_sum
    _ = Cw ^ 2 * (1 + 11 / (((n : ℝ) + 1) * pmin)) * (1 - 3 * (prob j : ℝ) / 4) ^ L := by ring

private lemma integral_training_empty_coord_le {K n p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (zStar : Fin K × (Fin p → ℝ)) (j : Fin p)
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z})
    {pmin : ℝ} (_hpmin : 0 ≤ pmin)
    (hp_lb : ∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z}) :
    ∫ D : Fin n → Fin K × (Fin p → ℝ),
        ((1 - ∑ i : Fin n,
          ∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) *
          zStar.2 j) ^ 2
        ∂(trainingDataMeasure K n p a b) ≤
      zStar.2 j ^ 2 * Real.exp (-(n : ℝ) * pmin) := by
  classical
  let ZMeas := clusterPointMeasure K p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  let DMeas := trainingDataMeasure K n p a b
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n p hab
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  have hW_ite : ∀ θ D i, W zStar D θ i =
      if E θ zStar (D i)
      then ((Finset.univ.filter fun k : Fin n ↦ E θ zStar (D k)).card : ℝ)⁻¹
      else 0 := fun θ D i ↦ (hW_eq θ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  have h1_sub : ∀ D,
      (1 - ∑ i : Fin n, ∫ θ, W zStar D θ i ∂Pθ) =
        ∫ θ, (1 - ∑ i : Fin n, W zStar D θ i) ∂Pθ := fun D ↦
    (one_sub_sum_avg_weight_bounds (Pθ := Pθ) hW_eq D).1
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
    have h01 := (one_sub_sum_avg_weight_bounds (Pθ := Pθ) hW_eq D).2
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
    have hprod :
        (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
          if ∀ i : Fin n, ¬ E θ zStar (D i) then (1 : ℝ) else 0) =
        fun D ↦ ∏ i : Fin n, if ¬ E θ zStar (D i) then (1 : ℝ) else 0 := by
      ext D
      by_cases h : ∀ i : Fin n, ¬ E θ zStar (D i)
      · simp [h]
      · simp only [h, ↓reduceIte]
        push Not at h
        rcases h with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    have hpi :
        ∫ D : Fin n → Fin K × (Fin p → ℝ),
            (∏ i : Fin n, if ¬ E θ zStar (D i) then (1 : ℝ) else 0) ∂DMeas =
          ∏ _i : Fin n, ∫ z : Fin K × (Fin p → ℝ),
            (if ¬ E θ zStar z then (1 : ℝ) else 0) ∂ZMeas := by
      dsimp only [DMeas]
      rw [trainingDataMeasure_def]
      exact integral_fin_nat_prod_eq_prod
        (fun (_ : Fin n) z ↦ if ¬ E θ zStar z then (1 : ℝ) else 0)
    have hsingle :
        ∫ z : Fin K × (Fin p → ℝ), (if ¬ E θ zStar z then (1 : ℝ) else 0) ∂ZMeas =
          1 - ZMeas.real {z | E θ zStar z} := by
      have heq_ind : (fun z : Fin K × (Fin p → ℝ) ↦ if ¬ E θ zStar z then (1 : ℝ) else 0) =
          ({z | E θ zStar z}ᶜ : Set (Fin K × (Fin p → ℝ))).indicator 1 := by
        ext z; simp [Set.indicator]
      rw [heq_ind, integral_indicator_one (hE_meas θ).compl,
        measureReal_compl (hE_meas θ), probReal_univ]
    rw [hprod, hpi, hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle_exp : 1 - ZMeas.real {z | E θ zStar z} ≤ Real.exp (-pmin) :=
      (sub_le_sub_left (hp_lb θ) 1).trans (by linarith [Real.add_one_le_exp (-pmin)])
    have h01 : 0 ≤ 1 - ZMeas.real {z | E θ zStar z} := sub_nonneg.mpr measureReal_le_one
    calc
      (1 - ZMeas.real {z | E θ zStar z}) ^ n
          ≤ (Real.exp (-pmin)) ^ n := pow_le_pow_left₀ h01 hle_exp n
      _ = Real.exp (-(n : ℝ) * pmin) := by rw [← Real.exp_nat_mul]; congr 1; ring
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

/-! ### Section 3: Unified Cell-Level Non-Empty and Full Squared Bias Bounds -/

section UnifiedBiasBounds

private def rfBiasNonemptyTerm {K n p L : ℕ} (Pθ : Measure (Fin L → Fin p)) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ)) : ℝ :=
  ∑ j ∈ S, (∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2

private def rfBiasTotTerm {K n p L : ℕ} (Pθ : Measure (Fin L → Fin p)) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ)) : ℝ :=
  ∑ j ∈ S,
    ((∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) -
      (1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * zStar.2 j) ^ 2

private lemma rfBiasNonemptyTerm_nonneg {K n p L : ℕ} (Pθ : Measure (Fin L → Fin p))
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ)) :
    0 ≤ rfBiasNonemptyTerm Pθ S W zStar D :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma rfBiasTotTerm_nonneg {K n p L : ℕ} (Pθ : Measure (Fin L → Fin p))
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ)) :
    0 ≤ rfBiasTotTerm Pθ S W zStar D :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma measurable_rfBiasNonemptyTerm {K n p L : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsFiniteMeasure Pθ] (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfBiasNonemptyTerm Pθ S W q.1 q.2 := by
  have hw := measurable_avg_weight (Pθ := Pθ) hW_meas
  refine Finset.measurable_sum S fun j _ ↦ ?_
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (hw i).mul (measurable_coord_diff i j)).pow_const 2

private lemma measurable_rfBiasTotTerm {K n p L : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsFiniteMeasure Pθ] (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfBiasTotTerm Pθ S W q.1 q.2 := by
  have hw := measurable_avg_weight (Pθ := Pθ) hW_meas
  refine Finset.measurable_sum S fun j _ ↦ ?_
  have hdiff : Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      ∑ i : Fin n, (∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ) * ((q.2 i).2 j - q.1.2 j) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hw i).mul (measurable_coord_diff i j)
  have hrem : Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      (1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ) * q.1.2 j :=
    (measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hw i)).mul
      (((measurable_pi_apply j).comp measurable_snd).comp measurable_fst)
  exact (hdiff.sub hrem).pow_const 2

private lemma ae_rfBiasTotTerm_le {K n p L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (prob : Fin p → unitInterval)
    (hprob : ∑ j : Fin p, (prob j : ℝ) = 1) (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1) :
    let M_base := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
    ∀ᵐ zStar ∂clusterPointMeasure K p a b,
      ∀ᵐ D ∂trainingDataMeasure K n p a b,
        rfBiasTotTerm (forestSplitMeasure L prob) S W zStar D ≤
          (S.card : ℝ) * ((n : ℝ) * (2 * M_base) + (1 + (n : ℝ)) * M_base) ^ 2 := by
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let M_base := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  have hM_nn : 0 ≤ M_base :=
    (le_max_of_le_left (abs_nonneg _)).trans
      (Finset.le_sup' (fun t : Fin K ↦ max |a t| |b t|) (Finset.mem_univ (0 : Fin K)))
  filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab] with zStar hzStar
  filter_upwards [trainingDataMeasure_ae_mem_Ioo (n := n) (p := p) hab] with D hD
  have hterm : ∀ j ∈ S,
      ((∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) -
        (1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * zStar.2 j) ^ 2 ≤
        ((n : ℝ) * (2 * M_base) + (1 + (n : ℝ)) * M_base) ^ 2 := fun j _ ↦ by
    have hA := abs_sum_weight_mul_sub_sq_le (Pθ := Pθ) hW_bdd hzStar hD j
    have hA' : |∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) *
          ((D i).2 j - zStar.2 j)| ≤ (n : ℝ) * (2 * M_base) := by
      have hsq : |∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) *
            ((D i).2 j - zStar.2 j)| ^ 2 ≤ ((n : ℝ) * (2 * M_base)) ^ 2 := by
        rw [sq_abs]; exact hA.trans_eq (by dsimp only [M_base]; ring)
      exact (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg zero_le_two hM_nn))).mp hsq
    have hw_sum : |1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ| ≤ 1 + (n : ℝ) := by
      have hs : |∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ| ≤ (n : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hi : ∀ i : Fin n, |∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ| ≤ 1 := fun i ↦ by
          rw [abs_of_nonneg (integral_nonneg fun θ ↦ (hW_bdd θ zStar D i).1)]
          exact (integral_mono (Integrable.of_finite : Integrable _ Pθ)
            (integrable_const (1 : ℝ)) fun θ ↦ (hW_bdd θ zStar D i).2).trans_eq
            (by simp only [integral_const, probReal_univ, smul_eq_mul, mul_one])
        exact (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (by simp)
      linarith [abs_sub (1 : ℝ) (∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ),
        hs, abs_one (α := ℝ)]
    have hB' : |(1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * zStar.2 j| ≤
        (1 + (n : ℝ)) * M_base := by
      rw [abs_mul]
      exact mul_le_mul hw_sum (abs_coord_le_sup_of_mem_Ioo hzStar j) (abs_nonneg _) (by positivity)
    have hdiff :
        |(∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) -
          (1 - ∑ i : Fin n, ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * zStar.2 j| ≤
        (n : ℝ) * (2 * M_base) + (1 + (n : ℝ)) * M_base :=
      (abs_sub _ _).trans (add_le_add hA' hB')
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

private lemma young_sq_sub_le {δ A B : ℝ} (hδ : 0 < δ) :
    (A - B) ^ 2 ≤ (1 + δ) * A ^ 2 + (1 + δ⁻¹) * B ^ 2 := by
  have h1 : 0 ≤ (δ * A + B) ^ 2 := sq_nonneg _
  have h2 : δ * ((1 + δ) * A ^ 2 + (1 + δ⁻¹) * B ^ 2 - (A - B) ^ 2) = (δ * A + B) ^ 2 := by
    field_simp [hδ.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (h2.symm ▸ h1) hδ]

private lemma inner_tot_le_young_of_cell {K n p L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (prob : Fin p → unitInterval)
    (hprob : ∑ j : Fin p, (prob j : ℝ) = 1) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (zStar : Fin K × (Fin p → ℝ))
    (hzStar : ∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1))
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_eq : ∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i)
    (hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z})
    {pmin δ M_base B_tot B_ne : ℝ} (hpmin : 0 < pmin) (hδ : 0 < δ)
    (hM_base : M_base = Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|)
    (hp_lb : ∀ θ, pmin ≤ (clusterPointMeasure K p a b).real {z | E θ zStar z})
    (hDtot : ∀ᵐ D ∂trainingDataMeasure K n p a b,
      rfBiasTotTerm (forestSplitMeasure L prob) S W zStar D ≤ B_tot)
    (hDne : ∀ᵐ D ∂trainingDataMeasure K n p a b,
      rfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D ≤ B_ne) :
    ∫ D, rfBiasTotTerm (forestSplitMeasure L prob) S W zStar D ∂trainingDataMeasure K n p a b ≤
      (1 + δ) * (∫ D, rfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D
        ∂trainingDataMeasure K n p a b) +
      (1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-(n : ℝ) * pmin)) := by
  have : IsProbabilityMeasure (trainingDataMeasure K n p a b) :=
    isProbabilityMeasure_trainingDataMeasure K n p hab
  have : IsProbabilityMeasure (forestSplitMeasure L prob) :=
    isProbabilityMeasure_forestSplitMeasure L prob hprob
  have hw_meas_joint := measurable_avg_weight (Pθ := forestSplitMeasure L prob) hW_meas
  have hmk : Measurable fun D : Fin n → Fin K × (Fin p → ℝ) ↦ (zStar, D) :=
    measurable_const.prodMk measurable_id
  have hFtot_m : Measurable (rfBiasTotTerm (forestSplitMeasure L prob) S W zStar) := by
    change Measurable ((fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfBiasTotTerm (forestSplitMeasure L prob) S W q.1 q.2) ∘ fun D ↦ (zStar, D))
    exact (measurable_rfBiasTotTerm (Pθ := forestSplitMeasure L prob) S hW_meas).comp hmk
  have hFtot_intD := integrable_nonneg_of_ae_le hFtot_m (rfBiasTotTerm_nonneg _ _ _ _) hDtot
  have hFne_m : Measurable (rfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar) := by
    change Measurable ((fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfBiasNonemptyTerm (forestSplitMeasure L prob) S W q.1 q.2) ∘ fun D ↦ (zStar, D))
    exact (measurable_rfBiasNonemptyTerm (Pθ := forestSplitMeasure L prob) S hW_meas).comp hmk
  have hFne_intD := integrable_nonneg_of_ae_le hFne_m (rfBiasNonemptyTerm_nonneg _ _ _ _) hDne
  let F_em : (Fin n → Fin K × (Fin p → ℝ)) → ℝ := fun D ↦ ∑ j ∈ S, ((1 - ∑ i : Fin n,
    ∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2
  have hFem_j_int : ∀ j ∈ S, Integrable (fun D : Fin n → Fin K × (Fin p → ℝ) ↦ ((1 - ∑ i : Fin n,
      ∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2)
      (trainingDataMeasure K n p a b) := fun j _ ↦ by
    have hm : Measurable fun D : Fin n → Fin K × (Fin p → ℝ) ↦ ((1 - ∑ i : Fin n,
        ∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2 :=
      ((measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦
        (hw_meas_joint i).comp hmk)).mul_const (zStar.2 j)).pow_const 2
    refine integrable_nonneg_of_ae_le (B := zStar.2 j ^ 2) hm (fun _ ↦ sq_nonneg _)
      (ae_of_all (trainingDataMeasure K n p a b) fun D ↦ ?_)
    have h01 := (one_sub_sum_avg_weight_bounds (Pθ := forestSplitMeasure L prob) hW_eq D).2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      ((pow_le_pow_left₀ h01.1 h01.2 2).trans_eq (one_pow 2))
  have hFem_intD := integrable_finsetSum S hFem_j_int
  have hpt_young : ∀ D, rfBiasTotTerm (forestSplitMeasure L prob) S W zStar D ≤
      (1 + δ) * rfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D +
        (1 + δ⁻¹) * F_em D := fun D ↦ by
    dsimp only [rfBiasTotTerm, rfBiasNonemptyTerm, F_em]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ young_sq_sub_le hδ
  have hFne_scaled := hFne_intD.const_mul (1 + δ)
  have hFem_scaled := hFem_intD.const_mul (1 + δ⁻¹)
  have hD_step1 : ∫ D, rfBiasTotTerm (forestSplitMeasure L prob) S W zStar D
        ∂trainingDataMeasure K n p a b ≤
      (1 + δ) * ∫ D, rfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D
          ∂trainingDataMeasure K n p a b +
        (1 + δ⁻¹) * ∫ D, F_em D ∂trainingDataMeasure K n p a b := by
    have hsum_int : Integrable (fun D ↦
        (1 + δ) * rfBiasNonemptyTerm (forestSplitMeasure L prob) S W zStar D +
          (1 + δ⁻¹) * F_em D) (trainingDataMeasure K n p a b) :=
      (hFne_scaled.add hFem_scaled).congr (ae_of_all _ fun _ ↦ rfl)
    have hm := integral_mono hFtot_intD hsum_int hpt_young
    rwa [integral_add hFne_scaled hFem_scaled, integral_const_mul, integral_const_mul] at hm
  have hFem_le : ∫ D, F_em D ∂trainingDataMeasure K n p a b ≤
      (S.card : ℝ) * M_base ^ 2 * Real.exp (-(n : ℝ) * pmin) := by
    dsimp only [F_em]
    rw [integral_finsetSum S hFem_j_int]
    have hj_le : ∀ j ∈ S, ∫ D, ((1 - ∑ i : Fin n,
          ∫ θ, W zStar D θ i ∂forestSplitMeasure L prob) * zStar.2 j) ^ 2
          ∂trainingDataMeasure K n p a b ≤ M_base ^ 2 * Real.exp (-(n : ℝ) * pmin) := fun j _ ↦ by
      have h1 := integral_training_empty_coord_le hab prob hprob W E zStar j hW_eq hE_meas
        hpmin.le hp_lb
      have hz : zStar.2 j ^ 2 ≤ M_base ^ 2 := by
        rw [← sq_abs, hM_base]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_sup_of_mem_Ioo hzStar j) 2
      exact h1.trans (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)
    exact (Finset.sum_le_sum hj_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have h1inv : 0 ≤ 1 + δ⁻¹ := by positivity
  exact hD_step1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFem_le h1inv))

/-- Unified cell-level upper bound on the leading + diagonal non-empty-cell squared bias
`rfNonemptySquaredBias`. -/
theorem rfNonemptySquaredBias_le_of_cell_bounds {K n p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t) (hn : 2 ≤ n)
    {k_n p_n : ℝ} (hk : 1 < k_n) (hp_pos : 0 < p_n) (_hp_le_one : p_n ≤ 1)
    (hL : L = treeDepth k_n)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ j ∈ S, p_n ≤ (prob j : ℝ))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1)
    {pmin Cw : ℝ} (hpmin : 0 < pmin) (hCw : 0 ≤ Cw)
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
    rfNonemptySquaredBias K n p L a b prob S W ≤
      (S.card : ℝ) * Cw ^ 2 * (1 + 11 / (((n : ℝ) + 1) * pmin)) *
        k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let ZMeas := clusterPointMeasure K p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  let DMeas := trainingDataMeasure K n p a b
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n p hab
  have hrw : rfNonemptySquaredBias K n p L a b prob S W =
      ∫ zStar, ∫ D, rfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ∂ZMeas := by
    rw [rfNonemptySquaredBias_def]
    exact integral_congr_ae (ae_of_all _ fun zStar ↦
      integral_congr_ae (ae_of_all _ fun D ↦ integral_beta_rfNonempty_eq S _ _ _))
  rw [hrw]
  let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  have hw_meas_joint := measurable_avg_weight (Pθ := Pθ) hW_meas
  have hFne_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas,
      rfBiasNonemptyTerm Pθ S W zStar D ≤ (S.card : ℝ) * (n : ℝ) ^ 2 * (2 * M_base) ^ 2 :=
    ae_Fne_le hab hprob S hW_bdd
  have houter_int := integrable_outer_integral_of_ae_le hab
    (measurable_rfBiasNonemptyTerm (Pθ := Pθ) S hW_meas) (rfBiasNonemptyTerm_nonneg Pθ S W) hFne_bd
  have hae_le : ∀ᵐ zStar ∂ZMeas, ∫ D, rfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ≤
      (S.card : ℝ) * Cw ^ 2 * (1 + 11 / (((n : ℝ) + 1) * pmin)) *
        k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab] with zStar hzStar
    rcases hcell zStar hzStar with ⟨hW_eq, hE_meas, hp_lb, hL1, hL2⟩
    have hD_j_int : ∀ j ∈ S, Integrable (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
        (∑ i : Fin n,
          (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2) DMeas := by
      intro j _
      have hmj : Measurable fun D : Fin n → Fin K × (Fin p → ℝ) ↦
          (∑ i : Fin n,
            (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2 :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((hw_meas_joint i).comp (measurable_const.prodMk measurable_id)).mul
            (((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply i))).sub_const
              _)).pow_const 2
      refine integrable_nonneg_of_ae_le (B := (n : ℝ) ^ 2 * (2 * M_base) ^ 2) hmj
        (fun _ ↦ sq_nonneg _) ?_
      filter_upwards [trainingDataMeasure_ae_mem_Ioo (n := n) (p := p) hab] with D hD
      exact abs_sum_weight_mul_sub_sq_le (Pθ := Pθ) hW_bdd hzStar hD j
    dsimp only [rfBiasNonemptyTerm]
    rw [integral_finsetSum S hD_j_int]
    have hcoord_le : ∀ j ∈ S, ∫ D, (∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) *
          ((D i).2 j - zStar.2 j)) ^ 2 ∂DMeas ≤
        Cw ^ 2 * (1 + 11 / (((n : ℝ) + 1) * pmin)) *
          k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := fun j hj ↦ by
      have h1 := integral_training_nonempty_coord_le hab hn prob hprob W E zStar j hW_eq hE_meas
        hpmin hCw hp_lb (hL1 j hj) (hL2 j hj)
      have h2 := integral_two_pow_neg_two_mul_binomial_le hk hp_pos (hp_le j hj)
      rw [integral_two_pow_neg_two_mul_binomial_eq, ← hL] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact (Finset.sum_le_sum hcoord_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  calc
    ∫ zStar, ∫ D, rfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ∂ZMeas
        ≤ ∫ _zStar : Fin K × (Fin p → ℝ), (S.card : ℝ) * Cw ^ 2 *
            (1 + 11 / (((n : ℝ) + 1) * pmin)) * k_n ^ Real.logb 2 (1 - 3 * p_n / 4) ∂ZMeas :=
          integral_mono_ae houter_int (integrable_const _) hae_le
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- Unified cell-level upper bound on the full squared bias `rfSquaredBias` (combining the
non-empty-cell bias and the empty-cell decay term via Young's inequality). -/
theorem rfSquaredBias_le_of_cell_bounds {K n p L : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t) (hn : 2 ≤ n)
    {k_n p_n : ℝ} (hk : 1 < k_n) (hp_pos : 0 < p_n) (_hp_le_one : p_n ≤ 1)
    (hL : L = treeDepth k_n)
    (prob : Fin p → unitInterval) (hprob : ∑ j : Fin p, (prob j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ j ∈ S, p_n ≤ (prob j : ℝ))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i)
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1)
    {pmin Cw δ : ℝ} (hpmin : 0 < pmin) (hCw : 0 < Cw) (hδ : 0 < δ)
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
    let err_full := δ + (1 + δ) * (11 / (((n : ℝ) + 1) * pmin)) +
      (1 + δ⁻¹) * (M_base ^ 2 / Cw ^ 2) *
        (Real.exp (-(n : ℝ) * pmin) / k_n ^ Real.logb 2 (1 - 3 * p_n / 4))
    rfSquaredBias K n p L a b prob S W ≤
      (S.card : ℝ) * Cw ^ 2 * (1 + err_full) * k_n ^ Real.logb 2 (1 - 3 * p_n / 4) := by
  dsimp only
  let DMeas := trainingDataMeasure K n p a b
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure K n p hab
  let ZMeas := clusterPointMeasure K p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  let B_ne : ℝ := (S.card : ℝ) * (n : ℝ) ^ 2 * (2 * M_base) ^ 2
  let B_tot : ℝ := (S.card : ℝ) * ((n : ℝ) * (2 * M_base) + (1 + (n : ℝ)) * M_base) ^ 2
  have hFne_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas, rfBiasNonemptyTerm Pθ S W zStar D ≤ B_ne :=
    ae_Fne_le hab hprob S hW_bdd
  have hFtot_bd : ∀ᵐ zStar ∂ZMeas, ∀ᵐ D ∂DMeas, rfBiasTotTerm Pθ S W zStar D ≤ B_tot :=
    ae_rfBiasTotTerm_le hab prob hprob S hW_bdd
  have hFne_int_outer := integrable_outer_integral_of_ae_le hab
    (measurable_rfBiasNonemptyTerm (Pθ := Pθ) S hW_meas) (rfBiasNonemptyTerm_nonneg Pθ S W) hFne_bd
  have hFtot_int_outer := integrable_outer_integral_of_ae_le hab
    (measurable_rfBiasTotTerm (Pθ := Pθ) S hW_meas) (rfBiasTotTerm_nonneg Pθ S W) hFtot_bd
  have hae_zStar : ∀ᵐ zStar ∂ZMeas, ∫ D, rfBiasTotTerm Pθ S W zStar D ∂DMeas ≤
      (1 + δ) * (∫ D, rfBiasNonemptyTerm Pθ S W zStar D ∂DMeas) +
        (1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-(n : ℝ) * pmin)) := by
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab, hFtot_bd, hFne_bd] with
      zStar hzStar hDtot hDne
    rcases hcell zStar hzStar with ⟨hW_eq, hE_meas, hp_lb, _, _⟩
    exact inner_tot_le_young_of_cell hab prob hprob S W E zStar hzStar hW_meas hW_eq hE_meas
      hpmin hδ rfl hp_lb hDtot hDne
  have houter_step : ∫ zStar, ∫ D, rfBiasTotTerm Pθ S W zStar D ∂DMeas ∂ZMeas ≤
      (1 + δ) * rfNonemptySquaredBias K n p L a b prob S W +
        (1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-(n : ℝ) * pmin)) := by
    have hne_eq : ∫ zStar, ∫ D, rfBiasNonemptyTerm Pθ S W zStar D ∂DMeas ∂ZMeas =
        rfNonemptySquaredBias K n p L a b prob S W := by
      rw [rfNonemptySquaredBias_def]
      exact integral_congr_ae (ae_of_all _ fun zStar ↦
        integral_congr_ae (ae_of_all _ fun D ↦ (integral_beta_rfNonempty_eq S _ _ _).symm))
    have hFne_scaled := hFne_int_outer.const_mul (1 + δ)
    have hConst := integrable_const
      ((1 + δ⁻¹) * ((S.card : ℝ) * M_base ^ 2 * Real.exp (-(n : ℝ) * pmin))) (μ := ZMeas)
    have hm := integral_mono_ae hFtot_int_outer (hFne_scaled.add hConst) hae_zStar
    simp only [Pi.add_apply] at hm
    rwa [integral_add hFne_scaled hConst, integral_const_mul, integral_const,
      probReal_univ, one_smul, hne_eq] at hm
  have hne_bound := rfNonemptySquaredBias_le_of_cell_bounds hab hn hk hp_pos _hp_le_one hL prob
    hprob S hp_le W E hW_meas hW_bdd hpmin hCw.le hcell
  have hrate_pos : 0 < k_n ^ Real.logb 2 (1 - 3 * p_n / 4) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hk) _
  have hrw : rfSquaredBias K n p L a b prob S W =
      ∫ zStar, ∫ D, rfBiasTotTerm Pθ S W zStar D ∂DMeas ∂ZMeas := by
    rw [rfSquaredBias_def]
    exact integral_congr_ae (ae_of_all _ fun zStar ↦ integral_congr_ae (ae_of_all _ fun D ↦ by
      simp only [rfForestPrediction_def]
      exact integral_beta_rfTotal_eq S _ (fun i ↦ (D i).2) zStar.2))
  rw [hrw]
  refine houter_step.trans ((add_le_add (mul_le_mul_of_nonneg_left hne_bound
    (by linarith : 0 ≤ 1 + δ)) le_rfl).trans_eq ?_)
  field_simp [hCw.ne', hrate_pos.ne']; ring

end UnifiedBiasBounds

end Papers.arxiv_2106_02589
