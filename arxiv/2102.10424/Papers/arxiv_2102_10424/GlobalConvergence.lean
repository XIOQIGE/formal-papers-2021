module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10424.GlobalEvents
public import Papers.arxiv_2102_10424.ErrataCounterexamples

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Repaired Global Convergence of GIST (Theorems 1 & 2, Lemma 2)

Establishes the `1 - δ` probability bound for `gistGoodEvent`, the integral contraction unrolling
over `gistPrefixGoodEvent`, repaired Lemma 2 (`local_converge`), repaired global convergence
Theorems 1 & 2 (`main_gist_conv_of_width`, `main_gist_conv`, `main_gist_conv_of_nontrivial`), and
joint non-vacuity on `K_3` (`main_gist_conv_nonvacuous`).

## Main declarations

- **Probability bound**: `gistMeasure_gistGoodEvent_compl_le`.
- **Global & local convergence**: `main_gist_conv_of_width`, `main_gist_conv`,
  `main_gist_conv_of_nontrivial`, `local_converge`, `main_gist_conv_nonvacuous`.

## Source correspondence & errata

Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14),
Theorems 1 & 2 (`418-434, 1191-1200, 1279-1402`) and Lemma 2 (`1231-1251`). Repairs `T^2 -> T^3`
in `gistWidthThreshold`, `\|\mathbf{A}^2\|_{1,1}` to `\|\bar{\mathbf{A}}^2\|_{1,1}`
(`aggSquaredL11 G`), restricts expected loss to the `1 - δ` measurable event `gistGoodEvent`,
bypasses false Lemma 5 via NTK Duhamel contraction, and keeps factor `(m - 1) / m^2` (`= 0` at
`m = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10424

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal

/-! ### 1. Conditional Mask Variance Integral and `1 - δ` Good-Event Probability Bound -/

section GoodEventProbability

private lemma integrableOn_of_mem_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : ∀ x ∈ s, ‖f x‖ ≤ K) : IntegrableOn f s μ :=
  (integrable_const K).mono' hf.aestronglyMeasurable
    ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall hK))

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := by rwa [hf.map_eq]
  rw [← integral_map hf.measurable.aemeasurable hg', hf.map_eq]

private lemma ae_abs_eq_one_gistMeasure (d d₁ m T : ℕ) (hm : 0 < m) :
    ∀ᵐ ω ∂gistMeasure d d₁ m T, ∀ r : Fin d₁, |ω.2.1 r| = 1 := by
  have ha_ae : ∀ᵐ a ∂initRademacherMeasure d₁, ∀ r : Fin d₁, |a r| = 1 := by
    rw [Filter.eventually_all]; intro r
    have hmap : (initRademacherMeasure d₁).map (Function.eval r) =
        TauCeti.Probability.rademacherMeasure := by
      rw [initRademacherMeasure_def]; exact (measurePreserving_eval _ r).map_eq
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap]
      with a ha; rcases ha with h | h <;> simp [h]
  exact (measurePreserving_gistMeasure_rademacher hm).quasiMeasurePreserving.ae ha_ae

private lemma integrable_sq_norm_sub_gcnOneLayerPred_gist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) :
    Integrable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
        (Fin T → Fin d₁ → Fin m) ↦ ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2)
      (gistMeasure d d₁ m T) := by
  have : NeZero m := ⟨hm.ne'⟩
  have h2 : Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) := continuous_norm.pow 2
    rw [← map_pi_eq_stdGaussian, integrable_map_measure hcont.aestronglyMeasurable
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable,
      show ((fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) ∘ WithLp.toLp 2) = fun x : Fin d → ℝ ↦
        ∑ k : Fin d, x k ^ 2 from funext fun _ ↦ EuclideanSpace.real_norm_sq_eq _]
    exact integrable_finsetSum _ fun k _ ↦ (measurePreserving_eval (fun _ : Fin d ↦
      gaussianReal 0 1) k).integrable_comp_of_integrable
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hfrob_int : Integrable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
      (Fin T → Fin d₁ → Fin m) ↦ initWeightFrobSq ω.1) (gistMeasure d d₁ m T) := by
    simp_rw [initWeightFrobSq_def]; exact integrable_finsetSum _ fun r _ ↦
      ((measurePreserving_eval (fun _ : Fin d₁ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) r).comp
        (initThetaMeasure_def d d₁ ▸ measurePreserving_gistMeasure_theta
          hm)).integrable_comp_of_integrable h2
  have hmeas : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
      (Fin T → Fin d₁ → Fin m) ↦ ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2) :=
    ((continuous_const.sub ((continuous_gcnOneLayerPred G m X).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).norm.pow 2).measurable
  refine ((integrable_const (2 * ‖y‖ ^ 2)).add (hfrob_int.const_mul
    (2 * (m : ℝ)⁻¹ ^ 2 * aggSquaredL11 G))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_abs_eq_one_gistMeasure d d₁ m T hm] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hpred_sq : ‖gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ≤
      (m : ℝ)⁻¹ ^ 2 * aggSquaredL11 G * initWeightFrobSq ω.1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : V, (gcnOneLayerPred G m X ω.2.1 ω.1 i) ^ 2
        ≤ ∑ i : V, (m : ℝ)⁻¹ ^ 2 * (∑ i' : V, aggMatrix G i i') ^ 2 * initWeightFrobSq ω.1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsum : |∑ i' : V, ∑ r : Fin d₁, aggMatrix G i i' * ω.2.1 r *
              Real.relu ⟪transformedFeature G X i', ω.1 r⟫_ℝ| ≤
              (∑ i' : V, aggMatrix G i i') * ∑ r : Fin d₁, ‖ω.1 r‖ := by
            calc |∑ i' : V, ∑ r : Fin d₁, aggMatrix G i i' * ω.2.1 r *
                  Real.relu ⟪transformedFeature G X i', ω.1 r⟫_ℝ|
                ≤ ∑ i' : V, ∑ r : Fin d₁, |aggMatrix G i i' * ω.2.1 r *
                    Real.relu ⟪transformedFeature G X i', ω.1 r⟫_ℝ| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                    Finset.abs_sum_le_sum_abs _ _)
              _ ≤ ∑ i' : V, ∑ r : Fin d₁, aggMatrix G i i' * ‖ω.1 r‖ :=
                  Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun r _ ↦ by
                    have hA := aggMatrix_nonneg G i i'
                    rw [abs_mul, abs_mul, abs_of_nonneg hA, hω r, mul_one,
                      abs_of_nonneg (Real.relu_nonneg _)]
                    exact mul_le_mul_of_nonneg_left ((Real.relu_le_abs _).trans
                      ((abs_real_inner_le_norm _ _).trans
                        (mul_le_of_le_one_left (norm_nonneg _) (hxhat_le i')))) hA
              _ = (∑ i' : V, aggMatrix G i i') * ∑ r : Fin d₁, ‖ω.1 r‖ := by
                  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have habs : |gcnOneLayerPred G m X ω.2.1 ω.1 i| ≤ (m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ *
              (∑ i' : V, aggMatrix G i i') * ∑ r : Fin d₁, ‖ω.1 r‖ := by
            rw [gcnOneLayerPred_apply, abs_mul, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg (by positivity), ← mul_assoc]
            exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
          have hcs : (∑ r : Fin d₁, ‖ω.1 r‖) ^ 2 ≤ (d₁ : ℝ) * initWeightFrobSq ω.1 := by
            rw [initWeightFrobSq_def]; simpa using Finset.sum_mul_sq_le_sq_mul_sq
              (Finset.univ : Finset (Fin d₁)) (fun _ ↦ (1 : ℝ)) (fun r ↦ ‖ω.1 r‖)
          calc (gcnOneLayerPred G m X ω.2.1 ω.1 i) ^ 2 =
                |gcnOneLayerPred G m X ω.2.1 ω.1 i| ^ 2 := (sq_abs _).symm
            _ ≤ ((m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ * (∑ i' : V, aggMatrix G i i') *
                  ∑ r : Fin d₁, ‖ω.1 r‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ ≤ (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ * (∑ i' : V, aggMatrix G i i') ^ 2 *
                  ((d₁ : ℝ) * initWeightFrobSq ω.1) := by
                rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hd1_pos.le]
                exact mul_le_mul_of_nonneg_left hcs (by positivity)
            _ = _ := by field_simp [hd1_pos.ne']
      _ = _ := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sq_sum_aggMatrix_eq]
  change ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ≤
    2 * ‖y‖ ^ 2 + 2 * (m : ℝ)⁻¹ ^ 2 * aggSquaredL11 G * initWeightFrobSq ω.1
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y (gcnOneLayerPred G m X ω.2.1 ω.1)) 2,
    sq_nonneg (‖y‖ - ‖gcnOneLayerPred G m X ω.2.1 ω.1‖)]

private lemma measurePreserving_gistMeasure_update (d d₁ m T : ℕ) (hm : 0 < m) (t : Fin T) :
    MeasurePreserving (fun p : ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
        (Fin T → Fin d₁ → Fin m)) × (Fin d₁ → Fin m) ↦
        (p.1.1, p.1.2.1, Function.update p.1.2.2 t p.2))
      ((gistMeasure d d₁ m T).prod (Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m))
      (gistMeasure d d₁ m T) := by
  have : NeZero m := ⟨hm.ne'⟩
  have mp_upd : MeasurePreserving
      (fun q : (Fin T → Fin d₁ → Fin m) × (Fin d₁ → Fin m) ↦ Function.update q.1 t q.2)
      ((maskSeqMeasure m d₁ T).prod (Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m))
      (maskSeqMeasure m d₁ T) :=
    maskSeqMeasure_def m d₁ T ▸ TauCeti.measurePreserving_update_prod_pi
      (fun _ : Fin T ↦ Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) t
  rw [gistMeasure_def]; exact ((MeasurePreserving.id (initThetaMeasure d d₁)).prod
    (((MeasurePreserving.id (initRademacherMeasure d₁)).prod mp_upd).comp
      (measurePreserving_prodAssoc _ _ _))).comp (measurePreserving_prodAssoc _ _ _)

private lemma setIntegral_gistPrefixGoodEvent_subGcnPred_dev_sq_le {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hT : 0 < T) {ζ : ℕ} (hζ : 0 < ζ)
    (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V)
    {C η γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (hd₁_width : gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ)) (t : Fin T) (j : Fin m) :
    ∫ ω in {ω | gistPrefixGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
          (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) t.val ω},
        ‖gcnOneLayerPred G m X ω.2.1
            (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val) -
          subGcnPred G X ω.2.1 (ω.2.2 t) j
            (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val)‖ ^ 2
        ∂gistMeasure d d₁ m T ≤
      ((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (5 * (d : ℝ)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hd₁, _, _⟩ := width_kernel_and_traj_bounds G hd hm hT X hxhat_ne hxhat_le hagg hnp hδ0
    hδ1 hγ0 hγ1 hη0 hd₁_width
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have htraj := gistPrefixGoodEvent_traj_of_width G hd hm hT hζ X hagg hnp hxhat_ne hxhat_le y hδ0
    hδ1 hγ0 hγ1 hη0 hη hd₁_width t.val t.isLt.le
  let μ := gistMeasure d d₁ m T; let ν := Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m
  let Ω := (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)
  let A_t := {ω : Ω | gistPrefixGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
    (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) t.val ω}
  let θ_t := fun ω : Ω ↦ gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val
  let f := fun ω : Ω ↦ ‖gcnOneLayerPred G m X ω.2.1 (θ_t ω) -
    subGcnPred G X ω.2.1 (ω.2.2 t) j (θ_t ω)‖ ^ 2
  have hA_meas : MeasurableSet A_t := measurableSet_gistPrefixGoodEvent G hT X y η ζ _ _ _ _ t.val
  have hAf_meas := (measurable_gistIterDev G hT X y η ζ t j).indicator hA_meas
  let u := fun p : Ω × (Fin d₁ → Fin m) ↦ (p.1.1, p.1.2.1, Function.update p.1.2.2 t p.2)
  have hmp := measurePreserving_gistMeasure_update d d₁ m T hm t; let g := (A_t.indicator f) ∘ u
  have hg_eq : ∀ p : Ω × (Fin d₁ → Fin m), g p = if p.1 ∈ A_t then
      ‖gcnOneLayerPred G m X p.1.2.1 (θ_t p.1) - subGcnPred G X p.1.2.1 p.2 j (θ_t p.1)‖ ^ 2
      else 0 := fun ⟨ω, m_t⟩ ↦ by
    dsimp only [g, Function.comp_apply, u, f, θ_t]; by_cases hA : ω ∈ A_t
    · rw [Set.indicator_of_mem ((gistPrefixGoodEvent_update_iff G hT X y η ζ _ _ _ _ t m_t ω).mpr
        hA), ite_eq_left_iff.mpr fun h ↦ absurd hA h]; dsimp only
      rw [gistGlobalIter_extend_update G hT X y ω.2.1 η ζ ω.2.2 ω.1 t m_t le_rfl,
        Function.update_self]
    · rw [Set.indicator_of_notMem fun h ↦ hA ((gistPrefixGoodEvent_update_iff G hT X y η ζ _ _ _ _
        t m_t ω).mp h), ite_eq_right_iff.mpr fun h ↦ absurd h hA]
  have hg_int : Integrable g (μ.prod ν) := Integrable.of_bound
    (hAf_meas.comp hmp.measurable).aestronglyMeasurable
    (aggSquaredL11 G * (5 * (d₁ : ℝ) * (d : ℝ))) (Filter.Eventually.of_forall fun p ↦ by
      rw [hg_eq]; split_ifs with hp
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (norm_sq_gcnOneLayerPred_sub_subGcnPred_le G hm hd₁ X hxhat_le
          (fun r ↦ (hp.1.2.1 r).le) p.2 j (θ_t p.1)).trans
          (mul_le_mul_of_nonneg_left (htraj p.1 hp).2.2.2 (aggSquaredL11_nonneg G))
      · simp only [norm_zero]; exact mul_nonneg (aggSquaredL11_nonneg G) (by positivity))
  change ∫ ω in A_t, f ω ∂μ ≤ _
  rw [← integral_indicator hA_meas, ← integral_comp_mp hmp hAf_meas.aestronglyMeasurable]
  change ∫ p, g p ∂(μ.prod ν) ≤ _; rw [integral_prod g hg_int]
  refine (integral_mono hg_int.integral_prod_left (integrable_const _) fun ω ↦ ?_).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  simp_rw [hg_eq]; split_ifs with hω
  · have hvar_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hm)) (sq_nonneg _))
        (aggSquaredL11_nonneg G)
    have hfrob_le : (d₁ : ℝ)⁻¹ * initWeightFrobSq (θ_t ω) ≤ 5 * (d : ℝ) :=
      (mul_le_mul_of_nonneg_left (htraj ω hω).2.2.2 (inv_nonneg.mpr hd1_pos.le)).trans_eq
        (by field_simp [hd1_pos.ne'])
    exact (integral_singleMask_subGcnPred_sub_sq_le G hm hd₁ X hxhat_le
      (fun r ↦ (hω.1.2.1 r).le) (θ_t ω) j).trans ((mul_le_mul_of_nonneg_left hfrob_le
        hvar_nn).trans_eq (by ring))
  · rw [integral_zero]; have : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hm)
    have := aggSquaredL11_nonneg G; positivity

/-- High-probability bound (`≥ 1 - δ`, i.e., complement probability `≤ δ`) for the full
`T`-round good event `gistGoodEvent`. -/
theorem gistMeasure_gistGoodEvent_compl_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hT : 0 < T) {ζ : ℕ} (hζ : 0 < ζ) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) {ε C η γ δ : ℝ} (hdata : DataBounded X y ε C)
    (hagg : AggMatrixNonzeroMinEig G) (hnp : TransformedNonParallel G X)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (hd₁_width : gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ)) :
    (gistMeasure d d₁ m T).real {ω | ¬gistGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
      (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) ω} ≤ δ := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hd₁, h2_div, hs0_nn, hr_nn, hthr1, hthr2, hthr3, _, _, _, _, _, _⟩ :=
    width_kernel_and_traj_bounds G hd hm hT X hxhat_ne hxhat_le hagg hnp hδ0 hδ1 hγ0 hγ1 hη0
      hd₁_width
  have htraj := gistPrefixGoodEvent_traj_of_width G hd hm hT hζ X hagg hnp hxhat_ne hxhat_le y hδ0
    hδ1 hγ0 hγ1 hη0 hη hd₁_width
  let μ := gistMeasure d d₁ m T; let s₀ := gistS0 (V := V) m T d₁ δ
  let rTraj := gistRTraj G d m T ζ d₁ C η δ; let B₀ := gistB0 G d m C δ
  let B_dev := gistBDev G d m T δ
  let Ω := (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)
  let E_kern : Set Ω := {ω | ¬KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2}
  let E_rad : Set Ω := {ω | ¬∀ r : Fin d₁, |ω.2.1 r| = 1}
  let E_frob : Set Ω := {ω | 2 * (d₁ : ℝ) * (d : ℝ) < initWeightFrobSq ω.1}
  let E_init : Set Ω := {ω | B₀ < ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2}
  let E_dev : Fin T → Fin m → Set Ω := fun t j ↦
    {ω | gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t.val ω ∧ B_dev <
      ‖gcnOneLayerPred G m X ω.2.1 (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1
        t.val) - subGcnPred G X ω.2.1 (ω.2.2 t) j (gistGlobalIter G X y ω.2.1 η ζ
          (extendMaskSeq hT ω.2.2) ω.1 t.val)‖ ^ 2}
  have hsub : {ω : Ω | ¬gistGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev ω} ⊆
      E_kern ∪ E_rad ∪ E_frob ∪ E_init ∪ (⋃ t : Fin T, ⋃ j : Fin m, E_dev t j) := by
    intro ω hnot; by_contra hmem
    simp only [E_kern, E_rad, E_frob, E_init, E_dev, mem_union, mem_iUnion, mem_ofPred_eq, not_or,
      not_exists, not_and, not_not, not_lt] at hmem
    obtain ⟨⟨⟨⟨hkern, hrad⟩, hfrob⟩, hinit⟩, hdev⟩ := hmem
    have hkg := (kernelGoodEvent_iff_global_step G X s₀ rTraj ω.1 ω.2.2).mp hkern
    have hpref : ∀ k ≤ T, gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev k ω := by
      intro k; induction k with
      | zero => exact fun _ ↦
          ⟨⟨hkg.1, hrad, hfrob, hinit⟩, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
      | succ k ih =>
          intro hk; have hpre := ih (Nat.le_of_lt hk)
          exact ⟨hpre.1, fun s hs ↦ (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (hpre.2 s)
            fun heq ↦ (Fin.ext heq : s = ⟨k, hk⟩) ▸ ⟨hkg.2 _, fun j ↦ hdev ⟨k, hk⟩ j hpre⟩⟩
    exact hnot (hpref T le_rfl)
  have h1 : μ.real E_kern ≤ δ / 4 :=
    gistMeasure_kernelGoodEvent_compl_le_of_thresholds G hd₁ hm hT X hxhat_le hxhat_ne hs0_nn
      hr_nn (by positivity) hthr1 hthr2 hthr3
  have h2 : μ.real E_rad = 0 := by
    rw [Measure.real, show μ E_rad = 0 from ae_iff.mp (ae_abs_eq_one_gistMeasure d d₁ m T hm),
      ENNReal.toReal_zero]
  have h3 : μ.real E_frob ≤ δ / 4 := (gistMeasure_initWeightFrobSq_gt_le hd hd₁).trans h2_div
  have h4 : μ.real E_init ≤ δ / 4 := by
    have hagg_pos := (Nat.cast_pos.mpr Fintype.card_pos).trans_le (aggSquaredL11_ge_card G)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnum : 0 < C ^ 2 * (Fintype.card V : ℝ) + (d : ℝ) / (m : ℝ) ^ 2 * aggSquaredL11 G :=
      by positivity
    have hB0_pos : 0 < B₀ := by dsimp only [B₀]; rw [gistB0_def]; positivity
    have hbd := (mul_le_mul_of_nonneg_left (measureReal_mono fun _ (hω : _ ∈ E_init) ↦
      (mem_ofPred_eq.mp hω).le) hB0_pos.le).trans ((mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_sq_norm_sub_gcnOneLayerPred_gist G hd₁ hm (T := T) X y hxhat_le) B₀).trans
      (init_error_bound G hm hd₁ X y hdata hxhat_le))
    refine ((le_div_iff₀' hB0_pos).mpr hbd).trans_eq ?_
    dsimp only [B₀]; rw [gistB0_def]; field_simp [hnum.ne', hδ0.ne']
  have h5_term : ∀ (t : Fin T) (j : Fin m), μ.real (E_dev t j) ≤ δ / (4 * (T : ℝ) * m) := by
    intro t j; rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · have hm_eq : m = 1 := by omega
      rw [show E_dev t j = ∅ from eq_empty_iff_forall_notMem.mpr fun ω ⟨_, hgt⟩ ↦ by
        have heq_pred : gcnOneLayerPred G m X ω.2.1 (gistGlobalIter G X y ω.2.1 η ζ
            (extendMaskSeq hT ω.2.2) ω.1 t.val) = subGcnPred G X ω.2.1 (ω.2.2 t) j
            (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val) := by
          rw [← inv_card_smul_sum_subGcnPred G X ω.2.1 (ω.2.2 t)]; subst hm_eq
          rw [Fintype.sum_subsingleton _ j]; simp
        rw [heq_pred, sub_self, norm_zero, zero_pow two_ne_zero] at hgt
        have hB0 : B_dev = 0 := by dsimp only [B_dev]; rw [gistBDev_def, hm_eq]; norm_num
        linarith only [hgt, hB0], measureReal_empty]; positivity
    · have hagg_pos := (Nat.cast_pos.mpr Fintype.card_pos).trans_le (aggSquaredL11_ge_card G)
      have hm1_pos : 0 < (m : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hm2]
      have hBdev_pos : 0 < B_dev := by dsimp only [B_dev]; rw [gistBDev_def]; positivity
      let A_t := {ω : Ω | gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t.val ω}
      have hA_meas : MeasurableSet A_t :=
        measurableSet_gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t.val
      let dev_sq := fun ω : Ω ↦ ‖gcnOneLayerPred G m X ω.2.1
          (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val) - subGcnPred G X
          ω.2.1 (ω.2.2 t) j (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1
            t.val)‖ ^ 2
      have hint_ind : Integrable (A_t.indicator dev_sq) μ := (integrableOn_of_mem_bound hA_meas
        (measurable_gistIterDev G hT X y η ζ t j) fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (norm_sq_gcnOneLayerPred_sub_subGcnPred_le G hm hd₁ X hxhat_le
            (fun r ↦ (hω.1.2.1 r).le) (ω.2.2 t) j _).trans (mul_le_mul_of_nonneg_left
              (htraj t.val t.isLt.le ω hω).2.2.2 (aggSquaredL11_nonneg G))).integrable_indicator
        hA_meas
      have hmk : B_dev * μ.real (E_dev t j) ≤
          ((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (5 * (d : ℝ)) := by
        have hsub_dev : E_dev t j ⊆ {ω | B_dev ≤ A_t.indicator dev_sq ω} := fun ω ⟨hA, hgt⟩ ↦ by
          change B_dev ≤ A_t.indicator dev_sq ω; rw [Set.indicator_of_mem hA]; exact hgt.le
        refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub_dev) hBdev_pos.le).trans ?_
        refine (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
          fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω) hint_ind B_dev).trans ?_
        rw [integral_indicator hA_meas]
        exact setIntegral_gistPrefixGoodEvent_subGcnPred_dev_sq_le G hd hm hT hζ X hagg hnp
          hxhat_ne hxhat_le y hδ0 hδ1 hγ0 hγ1 hη0 hη hd₁_width t j
      refine ((le_div_iff₀' hBdev_pos).mpr hmk).trans_eq ?_; dsimp only [B_dev]; rw [gistBDev_def]
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      field_simp [hT_pos.ne', hm_pos.ne', hd_pos.ne', hm1_pos.ne', hagg_pos.ne', hδ0.ne']
  have h5 : μ.real (⋃ t : Fin T, ⋃ j : Fin m, E_dev t j) ≤ δ / 4 :=
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ ↦
      measureReal_iUnion_fintype_le _)).trans ((Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum
      fun j _ ↦ h5_term t j).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [(Nat.cast_pos.mpr hT).ne', (Nat.cast_pos.mpr hm).ne']))
  linarith [h1, h2, h3, h4, h5, measureReal_mono (μ := μ) hsub,
    measureReal_union_le (μ := μ) (E_kern ∪ E_rad ∪ E_frob ∪ E_init)
      (⋃ t : Fin T, ⋃ j : Fin m, E_dev t j),
    measureReal_union_le (μ := μ) (E_kern ∪ E_rad ∪ E_frob) E_init,
    measureReal_union_le (μ := μ) (E_kern ∪ E_rad) E_frob,
    measureReal_union_le (μ := μ) E_kern E_rad]

end GoodEventProbability

/-! ### 2. Integral Contraction, Repaired Theorems 1 & 2, Lemma 2, and `K_3` Non-Vacuity -/

section GlobalConvergenceMain

private lemma gistPrefixGoodEvent_integral_unroll {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd : 0 < d)
    (hm : 0 < m) (hT : 0 < T) {ζ : ℕ} (hζ : 0 < ζ) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) {C η γ δ : ℝ} (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (hd₁_width : gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ)) :
    ∀ t : ℕ, t ≤ T →
      ∫ ω in {ω | gistPrefixGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
            (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) t ω},
          ‖y - gcnOneLayerPred G m X ω.2.1
            (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t)‖ ^ 2
          ∂gistMeasure d d₁ m T ≤
        (γ + (1 - γ) * (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ) ^ t *
            (∫ ω, ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ∂gistMeasure d d₁ m T) +
          gistSteadyConst G X m T ζ C η γ δ *
            (((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (d : ℝ) / (d₁ : ℝ)) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hd₁, _, _, _, _, _, _, hr_96, _, hpert, hc_gap, hsteady, hK_le⟩ :=
    width_kernel_and_traj_bounds G hd hm hT X hxhat_ne hxhat_le hagg hnp hδ0 hδ1 hγ0 hγ1 hη0
      hd₁_width
  have htraj := gistPrefixGoodEvent_traj_of_width G hd hm hT hζ X hagg hnp hxhat_ne hxhat_le y hδ0
    hδ1 hγ0 hγ1 hη0 hη hd₁_width
  let μ := gistMeasure d d₁ m T; let s₀ := gistS0 (V := V) m T d₁ δ
  let rTraj := gistRTraj G d m T ζ d₁ C η δ; let B₀ := gistB0 G d m C δ
  let B_dev := gistBDev G d m T δ
  let Ω := (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)
  let A : ℕ → Set Ω := fun k ↦ {ω | gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev k ω}
  let loss : ℕ → Ω → ℝ := fun k ω ↦ ‖y - gcnOneLayerPred G m X ω.2.1
    (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 k)‖ ^ 2
  let p := (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ; let qg := γ + (1 - γ) * p
  have hq0 := one_sub_step_eig_nonneg G hm X hxhat_ne hxhat_le hη0 hη
  have hp1 : p ≤ 1 := pow_le_one₀ hq0 (one_sub_step_eig_le_one G m X hη0)
  have hqg0 : 0 ≤ qg := by have : 0 ≤ p := pow_nonneg hq0 ζ; dsimp [qg]; positivity
  let Cst := gistSteadyConst G X m T ζ C η γ δ
  let Vm := ((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (d : ℝ); let err := Cst * (Vm / d₁)
  have hstep : ∀ t : Fin T, ∫ ω in A (t.val + 1), loss (t.val + 1) ω ∂μ ≤
      qg * (∫ ω in A t.val, loss t.val ω ∂μ) + (1 - qg) * err := fun t ↦ by
    let dev : Ω → Fin m → ℝ := fun ω j ↦ ‖gcnOneLayerPred G m X ω.2.1
      (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val) - subGcnPred G X ω.2.1
      (ω.2.2 t) j (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val)‖ ^ 2
    let c := 3 * (4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / m) /
      (isHermitian_gistKInf G m X).minEigenvalue
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    have hc_le : c ≤ 1 / 4 :=
      hc_gap.trans (div_le_div_of_nonneg_right (sub_le_self 1 hγ0.le) (by norm_num))
    have h1mq_eq : 1 - qg = (1 - γ) * (1 - p) := by dsimp [qg]; ring
    have hAm : ∀ k, MeasurableSet (A k) := fun k ↦
      measurableSet_gistPrefixGoodEvent (d₁ := d₁) (m := m) G hT X y η ζ s₀ rTraj B₀ B_dev k
    have hsub : A (t.val + 1) ⊆ A t.val := fun _ hω ↦
      gistPrefixGoodEvent_mono G hT X y η ζ s₀ rTraj B₀ B_dev (Nat.le_succ _) hω
    have hloss_int : ∀ k (hk : k ≤ T), IntegrableOn (loss k) (A k) μ := fun k hk ↦
      integrableOn_of_mem_bound (hAm k) (measurable_gistIterLoss G hT X y η ζ k) fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (htraj k hk ω hω).1
    have hdev_int_t : ∀ j : Fin m, IntegrableOn (fun ω ↦ dev ω j) (A t.val) μ := fun j ↦
      integrableOn_of_mem_bound (hAm t.val) (measurable_gistIterDev G hT X y η ζ t j)
        fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (norm_sq_gcnOneLayerPred_sub_subGcnPred_le G hm hd₁ X hxhat_le
            (fun r ↦ (hω.1.2.1 r).le) (ω.2.2 t) j _).trans (mul_le_mul_of_nonneg_left
              (htraj t.val t.isLt.le ω hω).2.2.2 (aggSquaredL11_nonneg G))
    have hpt : ∀ ω ∈ A (t.val + 1), loss (t.val + 1) ω ≤ qg * loss t.val ω +
        ((3 / (1 - γ)) * c ^ 2 * (1 - p) * (m : ℝ)⁻¹) * ∑ j : Fin m, dev ω j := fun ω hω ↦ by
      obtain ⟨hloss_t, hdisp_t, _, _⟩ := htraj t.val t.isLt.le ω (hsub hω)
      obtain ⟨hkg_patch, _, hbudget⟩ := gistPrefixGoodEvent_step_budget G hT X y η hη0 ζ
        s₀ rTraj B₀ B_dev hK_le t hω hloss_t hdisp_t
      obtain ⟨hstep_loss, _, _⟩ := norm_sq_gcnOneLayerPred_succ_sub_le G hd₁ hm hT X hagg hnp
        hxhat_ne hxhat_le y hω.1.2.1 hη0 hη hγ0 hγ1 hkg_patch t hζ hpert hr_96 hc_le hbudget
      rw [gistGlobalIter_extend_patchMaskSeq G hT X y ω.2.1 η ζ ω.2.2 ω.1 t (Nat.le_refl _),
        gistGlobalIter_extend_patchMaskSeq G hT X y ω.2.1 η ζ ω.2.2 ω.1 t (Nat.le_succ _),
        patchMaskSeq_def] at hstep_loss
      simp only [le_refl, ↓reduceIte] at hstep_loss; exact hstep_loss.trans_eq (by ring)
    let K_dev := (3 / (1 - γ)) * c ^ 2 * (1 - p) * (m : ℝ)⁻¹
    have hloss_m := (hloss_int t.val t.isLt.le).mono_set hsub
    have hdev_m := fun j ↦ (hdev_int_t j).mono_set hsub
    have hint_mono : ∫ ω in A (t.val + 1), loss (t.val + 1) ω ∂μ ≤ qg *
        (∫ ω in A (t.val + 1), loss t.val ω ∂μ) + (3 / (1 - γ)) * c ^ 2 * (1 - p) *
          ((m : ℝ)⁻¹ * ∑ j : Fin m, ∫ ω in A (t.val + 1), dev ω j ∂μ) := by
      refine (setIntegral_mono_on (hloss_int _ t.isLt) ((hloss_m.const_mul qg).add
        ((integrable_finsetSum _ fun j _ ↦ hdev_m j).const_mul K_dev)) (hAm _) hpt).trans_eq ?_
      change ∫ ω, qg * loss t.val ω + K_dev * ∑ j : Fin m, dev ω j
        ∂(μ.restrict (A (t.val + 1))) = _
      rw [integral_add (hloss_m.const_mul qg) ((integrable_finsetSum _ fun j _ ↦
          hdev_m j).const_mul K_dev), integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun j _ ↦ hdev_m j]; dsimp only [K_dev]; ring
    have hdev_avg : (m : ℝ)⁻¹ * ∑ j : Fin m, ∫ ω in A (t.val + 1), dev ω j ∂μ ≤
        ((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (5 * (d : ℝ)) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (setIntegral_mono_set
        (hdev_int_t j) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hsub.eventuallySubset).trans
          (setIntegral_gistPrefixGoodEvent_subGcnPred_dev_sq_le G hd hm hT hζ
            X hagg hnp hxhat_ne hxhat_le y hδ0 hδ1 hγ0 hγ1 hη0 hη hd₁_width t j))
        (inv_nonneg.mpr hm_pos.le)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne'])
    have hsteady_term : (3 / (1 - γ)) * c ^ 2 * (1 - p) *
        (((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (5 * (d : ℝ))) ≤ (1 - qg) * err := by
      have hVm_nn : 0 ≤ Vm := mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr
        (Nat.one_le_cast.mpr hm)) (sq_nonneg _)) (aggSquaredL11_nonneg G)) (Nat.cast_nonneg _)
      rw [show (3 / (1 - γ)) * c ^ 2 * (1 - p) * (((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G *
          (5 * (d : ℝ))) = (1 - qg) * ((3 / (1 - γ) ^ 2) * c ^ 2 * 5 * Vm) by
          rw [h1mq_eq]; dsimp only [Vm]; field_simp [h1mγ_pos.ne'],
        show err = (Cst / (d₁ : ℝ)) * Vm by dsimp only [err]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsteady hVm_nn)
        (h1mq_eq ▸ mul_nonneg h1mγ_pos.le (sub_nonneg.mpr hp1))
    exact hint_mono.trans (add_le_add (mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (hloss_int t.val t.isLt.le) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hsub.eventuallySubset) hqg0) ((mul_le_mul_of_nonneg_left hdev_avg (mul_nonneg (mul_nonneg
      (by positivity) (sq_nonneg _)) (sub_nonneg.mpr hp1))).trans hsteady_term))
  intro t; induction t with
  | zero =>
      intro _; simp only [pow_zero, one_mul, gistGlobalIter_zero]
      have : 0 ≤ err := by
        have := gistSteadyConst_nonneg G X m T ζ C η γ δ; have := aggSquaredL11_nonneg G
        have : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hm); positivity
      exact le_add_of_le_of_nonneg (setIntegral_le_integral
        (integrable_sq_norm_sub_gcnOneLayerPred_gist G hd₁ hm (T := T) X y hxhat_le)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)) this
  | succ t ih =>
      intro ht; exact ((hstep ⟨t, ht⟩).trans (add_le_add (mul_le_mul_of_nonneg_left
        (ih (Nat.le_of_lt ht)) hqg0) le_rfl)).trans_eq (by rw [pow_succ']; dsimp only [err]; ring)

/-- Repaired global convergence theorem for fixed width `d₁` satisfying `gistWidthThreshold`,
exhibiting the explicit `1 - δ` good event `gistGoodEvent` and `O(1 / d₁)` steady-state error
(vanishing identically when `m = 1`). -/
theorem main_gist_conv_of_width {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T ζ : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hT : 0 < T) (hζ : 0 < ζ) (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    {ε : ℝ} {p : ℕ} {C η γ δ : ℝ} (hagg : AggMatrixNonzeroMinEig G)
    (hbal : BalancedDegree G ε p) (hdata : DataBounded X y ε C)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (hd₁_width : gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ)) :
    MeasurableSet {ω | gistGoodEvent (d₁ := d₁) (m := m) G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
        (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) ω} ∧
      1 - δ ≤ (gistMeasure d d₁ m T).real {ω | gistGoodEvent G hT X y η ζ
        (gistS0 (V := V) m T d₁ δ) (gistRTraj G d m T ζ d₁ C η δ)
        (gistB0 G d m C δ) (gistBDev G d m T δ) ω} ∧
      (gistMeasure d d₁ m T).real {ω | gistGoodEvent G hT X y η ζ
        (gistS0 (V := V) m T d₁ δ) (gistRTraj G d m T ζ d₁ C η δ)
        (gistB0 G d m C δ) (gistBDev G d m T δ) ω}ᶜ ≤ δ ∧
      ∀ t : ℕ, t ≤ T →
        ∫ ω in {ω | gistGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
              (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) ω},
            ‖y - gcnOneLayerPred G m X ω.2.1
              (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t)‖ ^ 2
            ∂gistMeasure d d₁ m T ≤
          (γ + (1 - γ) * (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ) ^ t *
              (∫ ω, ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ∂gistMeasure d d₁ m T) +
            gistSteadyConst G X m T ζ C η γ δ *
              (((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (d : ℝ) / (d₁ : ℝ)) := by
  have : NeZero m := ⟨hm.ne'⟩; have hxhat_le := transformedFeature_norm_le_one G X y hbal hdata
  let E := {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
    gistGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ) (gistRTraj G d m T ζ d₁ C η δ)
      (gistB0 G d m C δ) (gistBDev G d m T δ) ω}
  have hE_meas : MeasurableSet E := measurableSet_gistGoodEvent G hT X y η ζ _ _ _ _
  have hcompl : (gistMeasure d d₁ m T).real Eᶜ ≤ δ :=
    gistMeasure_gistGoodEvent_compl_le G hd hm hT hζ X y hdata hagg hnp hxhat_ne hxhat_le hδ0 hδ1
      hγ0 hγ1 hη0 hη hd₁_width
  have hprob : 1 - δ ≤ (gistMeasure d d₁ m T).real E := by
    have := measureReal_compl (μ := gistMeasure d d₁ m T) hE_meas; rw [probReal_univ] at this
    linarith
  refine ⟨hE_meas, hprob, hcompl, fun t ht ↦ ?_⟩
  have htraj := gistPrefixGoodEvent_traj_of_width G hd hm hT hζ X hagg hnp hxhat_ne hxhat_le y hδ0
    hδ1 hγ0 hγ1 hη0 hη hd₁_width t ht
  have hsub_E : E ⊆ {ω | gistPrefixGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
      (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) t ω} :=
    fun _ hω ↦ gistPrefixGoodEvent_mono G hT X y η ζ _ _ _ _ ht hω
  exact (setIntegral_mono_set (integrableOn_of_mem_bound (μ := gistMeasure d d₁ m T)
    (measurableSet_gistPrefixGoodEvent (d₁ := d₁) (m := m) G hT X y η ζ _ _ _ _ t)
    (measurable_gistIterLoss G hT X y η ζ t) fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (htraj ω hω).1)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub_E.eventuallySubset).trans
      (gistPrefixGoodEvent_integral_unroll G hd hm hT hζ X y hagg hnp hxhat_ne hxhat_le hδ0 hδ1
        hγ0 hγ1 hη0 hη hd₁_width t ht)

/-- Repaired global convergence theorem under `[Nonempty V]`: there exists an explicit
`(t, d₁)`-independent constant `C_err ≥ 0` such that for every width `d₁` satisfying
`gistWidthThreshold ... ≤ d₁`, on a measurable `1 - δ` high-probability event `E`, the global
expected squared regression error contracts geometrically up to the `O((m - 1) / (m² d₁))`
steady-state error. -/
theorem main_gist_conv {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d m T ζ : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hT : 0 < T) (hζ : 0 < ζ) (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    {ε : ℝ} {p : ℕ} {C η γ δ : ℝ} (hagg : AggMatrixNonzeroMinEig G)
    (hbal : BalancedDegree G ε p) (hdata : DataBounded X y ε C)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G)) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ d₁ : ℕ, gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ) →
        ∃ E : Set ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
            (Fin T → Fin d₁ → Fin m)),
          MeasurableSet E ∧ 1 - δ ≤ (gistMeasure d d₁ m T).real E ∧
          ∀ t : ℕ, t ≤ T →
            ∫ ω in E, ‖y - gcnOneLayerPred G m X ω.2.1
                (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t)‖ ^ 2
                ∂gistMeasure d d₁ m T ≤
              (γ + (1 - γ) * (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ) ^ t *
                  (∫ ω, ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ∂gistMeasure d d₁ m T) +
                C_err *
                  (((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (d : ℝ) /
                    (d₁ : ℝ)) := by
  refine ⟨gistSteadyConst G X m T ζ C η γ δ, gistSteadyConst_nonneg G X m T ζ C η γ δ,
    fun d₁ hd₁ ↦ ?_⟩
  obtain ⟨hmeas, hprob, _, hconv⟩ := main_gist_conv_of_width G hd hm hT hζ X y hagg hbal hdata hnp
    hxhat_ne hδ0 hδ1 hγ0 hγ1 hη0 hη hd₁
  exact ⟨_, hmeas, hprob, hconv⟩

/-- Repaired global convergence theorem under `[Nontrivial V]`, deriving nonzero transformed
features automatically from `TransformedNonParallel G X`. -/
theorem main_gist_conv_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d m T ζ : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hT : 0 < T) (hζ : 0 < ζ) (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    {ε : ℝ} {p : ℕ} {C η γ δ : ℝ} (hagg : AggMatrixNonzeroMinEig G)
    (hbal : BalancedDegree G ε p) (hdata : DataBounded X y ε C)
    (hnp : TransformedNonParallel G X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G)) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ d₁ : ℕ, gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ) →
        ∃ E : Set ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
            (Fin T → Fin d₁ → Fin m)),
          MeasurableSet E ∧ 1 - δ ≤ (gistMeasure d d₁ m T).real E ∧
          ∀ t : ℕ, t ≤ T →
            ∫ ω in E, ‖y - gcnOneLayerPred G m X ω.2.1
                (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t)‖ ^ 2
                ∂gistMeasure d d₁ m T ≤
              (γ + (1 - γ) * (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ) ^ t *
                  (∫ ω, ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ∂gistMeasure d d₁ m T) +
                C_err * (((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * (d : ℝ) / (d₁ : ℝ)) :=
  main_gist_conv G hd hm hT hζ X y hagg hbal hdata hnp
    (transformedFeature_ne_zero_of_nonParallel G hnp) hδ0 hδ1 hγ0 hγ1 hη0 hη

/-- Probabilistic local convergence bound: on the `1 - δ` measurable good event `gistGoodEvent`,
for every outer round `t : Fin T` and worker `j : Fin m`, the local loss `gistLoss` contracts
geometrically by `1 - η λ₀ / 2` for all `k < ζ` and the local parameter drift remains bounded
throughout `k ≤ ζ`. -/
theorem local_converge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T ζ : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hT : 0 < T) (hζ : 0 < ζ) (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    {ε : ℝ} {p : ℕ} {C η γ δ : ℝ} (hagg : AggMatrixNonzeroMinEig G)
    (hbal : BalancedDegree G ε p) (hdata : DataBounded X y ε C)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (hd₁_width : gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ)) :
    MeasurableSet {ω | gistGoodEvent (d₁ := d₁) (m := m) G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
        (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) ω} ∧
      1 - δ ≤ (gistMeasure d d₁ m T).real {ω | gistGoodEvent G hT X y η ζ
        (gistS0 (V := V) m T d₁ δ) (gistRTraj G d m T ζ d₁ C η δ)
        (gistB0 G d m C δ) (gistBDev G d m T δ) ω} ∧
      (gistMeasure d d₁ m T).real {ω | gistGoodEvent G hT X y η ζ
        (gistS0 (V := V) m T d₁ δ) (gistRTraj G d m T ζ d₁ C η δ)
        (gistB0 G d m C δ) (gistBDev G d m T δ) ω}ᶜ ≤ δ ∧
      ∀ ω, gistGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
            (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) ω →
          ∀ (t : Fin T) (j : Fin m),
            (∀ k : ℕ, k < ζ →
              gistLoss G X y ω.2.1 (ω.2.2 t) j
                  (gistLocalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val (k + 1) j) ≤
                (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) *
                  gistLoss G X y ω.2.1 (ω.2.2 t) j
                    (gistLocalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val k j)) ∧
            (∀ k : ℕ, k ≤ ζ →
              gistLoss G X y ω.2.1 (ω.2.2 t) j
                  (gistLocalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val k j) ≤
                (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ k *
                  gistLoss G X y ω.2.1 (ω.2.2 t) j
                    (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val)) ∧
            (∀ k : ℕ, k ≤ ζ → ∀ r : Fin d₁,
              ‖gistLocalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val k j r -
                  gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val r‖ ≤
                2 * η * (k : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
                  ‖y - subGcnPred G X ω.2.1 (ω.2.2 t) j
                    (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val)‖) ∧
            (∀ r : Fin d₁,
              ‖gistLocalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val ζ j r -
                  gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val r‖ ≤
                2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
                  (Real.sqrt (gistB0 G d m C δ + gistBDev G d m T δ) +
                    Real.sqrt (gistBDev G d m T δ))) := by
  have hxhat_le := transformedFeature_norm_le_one G X y hbal hdata
  obtain ⟨hd₁, _, _, _, _, _, _, hr_96, _, hpert, _, _, hK_le⟩ := width_kernel_and_traj_bounds
    G hd hm hT X hxhat_ne hxhat_le hagg hnp hδ0 hδ1 hγ0 hγ1 hη0 hd₁_width
  obtain ⟨hmeas, hprob, hcompl, _⟩ := main_gist_conv_of_width G hd hm hT hζ X y hagg hbal hdata
    hnp hxhat_ne hδ0 hδ1 hγ0 hγ1 hη0 hη hd₁_width
  refine ⟨hmeas, hprob, hcompl, fun ω hω t j ↦ ?_⟩
  obtain ⟨hloss_t, hdisp_t, _, _⟩ := gistPrefixGoodEvent_traj_of_width G hd hm hT hζ X hagg hnp
    hxhat_ne hxhat_le y hδ0 hδ1 hγ0 hγ1 hη0 hη hd₁_width t.val t.isLt.le ω
    (gistPrefixGoodEvent_mono G hT X y η ζ _ _ _ _ t.isLt.le hω)
  obtain ⟨hkg_patch, he_sub, hbudget⟩ := gistPrefixGoodEvent_step_budget G hT X y η hη0 ζ
    _ _ _ _ hK_le t (gistPrefixGoodEvent_mono G hT X y η ζ _ _ _ _ (Nat.succ_le_of_lt t.isLt) hω)
    hloss_t hdisp_t
  let θ_t := gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val
  have hθ_eq := gistGlobalIter_extend_patchMaskSeq G hT X y ω.2.1 η ζ ω.2.2 ω.1 t (Nat.le_succ _)
  have hpatch_t : patchMaskSeq ω.2.2 t t = ω.2.2 t := by rw [patchMaskSeq_def]; simp
  have hconv := gistLocalTrajectory_converge G hd₁ hm X hagg hnp hxhat_ne hxhat_le y hω.1.2.1
    hη0 hkg_patch t j θ_t ζ hpert hr_96 hη (by simpa only [hθ_eq, hpatch_t] using hbudget j)
  have hloc_eq : ∀ k : ℕ, gistLocalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val k j =
      gistLocalTrajectory G X y ω.2.1 η (patchMaskSeq ω.2.2 t t) j θ_t k := fun k ↦ by
    rw [gistLocalIter_def, extendMaskSeq_val, hpatch_t]
  exact ⟨fun k hk ↦ by simpa only [hloc_eq, hpatch_t] using (hconv k hk.le).2.2.2 hk,
    fun k hk ↦ by simpa only [hloc_eq, hpatch_t] using (hconv k hk).2.2.1,
    fun k hk r ↦ by simpa only [hloc_eq, hpatch_t] using (hconv k hk).1 r,
    fun r ↦ (by simpa only [hloc_eq, hpatch_t] using (hconv ζ le_rfl).1 r :
      ‖gistLocalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val ζ j r - θ_t r‖ ≤
        2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
          ‖y - subGcnPred G X ω.2.1 (ω.2.2 t) j θ_t‖).trans
      (mul_le_mul_of_nonneg_left (he_sub j) (by positivity))⟩

/-- Concrete joint non-vacuity witness on `k3Graph` (`K_3`, `k3X`, `y = 0`, `ε = 1/2`, `p = 2`,
`C = 1`, `d = 3`, `m = 2`, `T = 1`, `ζ = 1`, `δ = 1/2`, `γ = 1/2`): all hypotheses of
`main_gist_conv` and `main_gist_conv_of_width` hold simultaneously and produce a width `d₁` and a
`1 - δ` good event on which the convergence bound holds. -/
theorem main_gist_conv_nonvacuous :
    let y : EuclideanSpace ℝ (Fin 3) := 0
    let η : ℝ := (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue / (16 * 3 * 12)
    AggMatrixNonzeroMinEig k3Graph ∧ BalancedDegree k3Graph (1 / 2) 2 ∧
      DataBounded k3X y (1 / 2) 1 ∧ TransformedNonParallel k3Graph k3X ∧
      (∀ i : Fin 3, transformedFeature k3Graph k3X i ≠ 0) ∧ 0 < η ∧
      η ≤ (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue /
        (16 * (Fintype.card (Fin 3) : ℝ) * aggSquaredL11 k3Graph) ∧
      (∃ C_err : ℝ, 0 ≤ C_err ∧ ∃ d₁ : ℕ,
        gistWidthThreshold k3Graph k3X 2 1 1 1 η (1 / 2) (1 / 2) ≤ (d₁ : ℝ) ∧
        ∃ E : Set ((Fin d₁ → EuclideanSpace ℝ (Fin 3)) × (Fin d₁ → ℝ) ×
            (Fin 1 → Fin d₁ → Fin 2)),
          MeasurableSet E ∧ 1 - (1 / 2 : ℝ) ≤ (gistMeasure 3 d₁ 2 1).real E ∧
          ∀ t : ℕ, t ≤ 1 →
            ∫ ω in E, ‖y - gcnOneLayerPred k3Graph 2 k3X ω.2.1
                (gistGlobalIter k3Graph k3X y ω.2.1 η 1
                  (extendMaskSeq (by norm_num : 0 < 1) ω.2.2) ω.1 t)‖ ^ 2
                ∂gistMeasure 3 d₁ 2 1 ≤
              ((1 / 2 : ℝ) + (1 - 1 / 2) *
                  (1 - η * (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue / 2) ^ 1) ^ t *
                  (∫ ω, ‖y - gcnOneLayerPred k3Graph 2 k3X ω.2.1 ω.1‖ ^ 2
                    ∂gistMeasure 3 d₁ 2 1) +
                C_err * (((2 : ℝ) - 1) / (2 : ℝ) ^ 2 * aggSquaredL11 k3Graph *
                  (3 : ℝ) / (d₁ : ℝ))) := by
  dsimp only; obtain ⟨hagg, _, hbal, hdata, hnp, hxhat_ne, _⟩ := k3_standing_assumptions_hold
  let y : EuclideanSpace ℝ (Fin 3) := 0
  let η : ℝ := (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue / (16 * 3 * 12)
  have hη_pos : 0 < η := by
    have := minEigenvalue_gistKInf_pos k3Graph (by norm_num : 0 < 2) k3X hagg hnp hxhat_ne
    dsimp [η]; positivity
  have hη_le : η ≤ (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue /
      (16 * (Fintype.card (Fin 3) : ℝ) * aggSquaredL11 k3Graph) := by
    dsimp [η]; rw [Fintype.card_fin, aggSquaredL11_k3Graph]; norm_num
  obtain ⟨d₁, hd₁_width⟩ :=
    exists_nat_ge (gistWidthThreshold k3Graph k3X 2 1 1 1 η (1 / 2) (1 / 2))
  obtain ⟨hmeas, hprob, _, hconv⟩ := main_gist_conv_of_width k3Graph (by norm_num : 0 < 3)
    (by norm_num : 0 < 2) (by norm_num : 0 < 1) (by norm_num : 0 < 1) k3X y hagg hbal hdata hnp
    hxhat_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη_pos.le hη_le hd₁_width
  exact ⟨hagg, hbal, hdata, hnp, hxhat_ne, hη_pos, hη_le, ⟨gistSteadyConst k3Graph k3X 2 1 1 1 η
    (1 / 2) (1 / 2), gistSteadyConst_nonneg .., d₁, hd₁_width, _, hmeas, hprob, hconv⟩⟩

end GlobalConvergenceMain

end Papers.arxiv_2102_10424

end
