module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2104_10837.Defs
public import Papers.arxiv_2104_10837.SampleSpace

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2104_10837.ContinuumOperator
import Papers.arxiv_2104_10837.KernelEstimates

/-!
# Local Ball-Count Concentration on Geometric Graphs

High-probability concentration estimates for empirical labeled and unlabeled ball counts on
random geometric graphs drawn from an admissible density $\rho$ on $\Omega \subseteq \mathbb{R}^d$
(`arXiv:2104.10837v1`, Appendix A).

## Main declarations

* `Papers.arxiv_2104_10837.lemma_app_BallBound`:
  two-sided relative ball-count concentration (`\label{lem:app:BallBound}`).
* `Papers.arxiv_2104_10837.lemma_app_BallBound_uniform`:
  uniform polynomial scaling $\Theta(N \alpha \tau^d)$ for $\tau \in (0, \tau_0)$.
* `Papers.arxiv_2104_10837.lemma_app_BallBound_univ_uniform`,
  `Papers.arxiv_2104_10837.lemma_app_BallBound_univ_indicator`:
  unlabeled counterparts used in unperturbed and adversarial concentration bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.10837v1`), Appendix A:
`\label{lem:app:BallBound}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 3. Ball-Count Concentration (`lem:app:BallBound`) -/

section BallBound

private lemma ball_inter_ae_eq_closedBall_inter {d : ℕ} (hd : 0 < d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Metric.ball x₀ τ ∩ Ω =ᵐ[volume] Metric.closedBall x₀ τ ∩ Ω := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hdiff_sub : {y | ¬ (y ∈ Metric.ball x₀ τ ∩ Ω ↔ y ∈ Metric.closedBall x₀ τ ∩ Ω)} ⊆
      Metric.sphere x₀ τ := by
    intro y hy
    by_cases hyb : y ∈ Metric.ball x₀ τ ∩ Ω
    · exact absurd ⟨Metric.ball_subset_closedBall hyb.1, hyb.2⟩ (fun h ↦ hy (iff_of_true hyb h))
    · have hyc : y ∈ Metric.closedBall x₀ τ ∩ Ω := by
        by_contra hnc; exact hy (iff_of_false hyb hnc)
      rw [Metric.mem_sphere]
      exact le_antisymm (Metric.mem_closedBall.mp hyc.1) (not_lt.mp fun h ↦ hyb ⟨h, hyc.2⟩)
  exact Filter.eventuallyEqSet_iff.mpr
    (ae_iff.mpr (measure_mono_null hdiff_sub (Measure.addHaar_sphere volume x₀ τ)))


private lemma measurable_indicator_ballDensityVolume {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsAdmissibleDensity Ω ρ) (τ : ℝ) :
    Measurable fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      Ω.indicator (ballDensityVolume Ω ρ τ) x₀ := by
  have hvol_meas : Measurable fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      volume.real (Metric.ball x₀ τ ∩ Ω) := by
    have hs1 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        dist p.1 p.2 < τ} :=
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
    have hs2 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.2 ∈ Ω} := hΩ.measurableSet.preimage measurable_snd
    have hslice : ∀ x₀, Prod.mk x₀ ⁻¹' ({p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) | dist p.1 p.2 < τ} ∩ {p | p.2 ∈ Ω}) =
        Metric.ball x₀ τ ∩ Ω := fun x₀ ↦ by ext y; simp [Metric.mem_ball, dist_comm]
    simpa only [measureReal_def, hslice] using
      (measurable_measure_prodMk_left (hs1.inter hs2)).ennreal_toReal
  have hind_ρ : Measurable (Ω.indicator ρ) :=
    measurable_indicator_of_continuousOn hΩ.measurableSet hρ.contDiffOn.continuousOn
  rw [show (fun x₀ ↦ Ω.indicator (ballDensityVolume Ω ρ τ) x₀) =
      fun x₀ ↦ Ω.indicator ρ x₀ * volume.real (Metric.ball x₀ τ ∩ Ω) from by
    ext x₀; by_cases hx₀ : x₀ ∈ Ω <;> simp [hx₀, ballDensityVolume_apply]]
  exact hind_ρ.mul hvol_meas

/-- High-probability two-sided concentration of the labeled ball count around
$\alpha N C_\tau(x_i) = \alpha N \rho(x_i)\,\mathrm{Vol}(B(x_i,\tau) \cap \Omega)$,
with constants $a, C, c > 0$ ($c < C$) independent of $\alpha, N, \tau, \vartheta$. -/
theorem lemma_app_BallBound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ a > 0, ∃ C > 0, ∃ c > 0, c < C ∧ ∀ (N : ℕ) {α τ ϑ : ℝ},
      α ∈ Set.Icc (0 : ℝ) 1 → τ ∈ Set.Ioc (0 : ℝ) 1 → ϑ ∈ Set.Ioc (0 : ℝ) 1 →
        (sampleMeasure (densityMeasure Ω ρ) α N).real
          {ω | ∀ i : Fin N,
            (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * α ≤
              ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
            ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
              (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * α} ≥
          1 - C * N * Real.exp (-c * N * α * τ ^ d * ϑ ^ 2) := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨ρmin, hρmin_pos, hρmin⟩ := hρ.exists_lowerBound
  obtain ⟨M_raw, hbd_raw, hlip_raw⟩ := hρ.exists_upperBound
  let M : ℝ := max M_raw 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ x ∈ Ω, |ρ x| ≤ M := fun x hx ↦ (hbd_raw x hx).1.trans (le_max_left _ _)
  have hM_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |ρ x - ρ y| ≤ M * ‖x - y‖ := fun x hx y hy ↦
    (hlip_raw x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨c_vol, C_vol, hc_vol, hC_vol, hvol_lo, hvol_hi⟩ :=
    hΩ.isBoundedLipschitzDomain.exists_interiorBall_volumeReal_bounds
  let a : ℝ := M / ρmin
  let v₀ : ℝ := ρmin * c_vol
  let V₀ : ℝ := M * C_vol
  have ha_pos : 0 < a := div_pos hM_pos hρmin_pos
  have hv₀_pos : 0 < v₀ := mul_pos hρmin_pos hc_vol
  have hV₀_pos : 0 < V₀ := mul_pos hM_pos hC_vol
  let c : ℝ := 3 * v₀ ^ 2 / (28 * V₀)
  let M₀ : ℝ := 2 / v₀
  let C : ℝ := max (c + 1) (max 2 (Real.exp (c * M₀)))
  have hc_pos : 0 < c := by positivity
  have hC_ge_two : (2 : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_exp : Real.exp (c * M₀) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_two hC_ge_two
  have hc_lt_C : c < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨a, ha_pos, C, hC_pos, c, hc_pos, hc_lt_C, fun N {α τ ϑ} hα hτ hϑ ↦ ?_⟩
  let μ := densityMeasure Ω ρ
  have : IsProbabilityMeasure (bernoulliMeasure α) := isProbabilityMeasure_bernoulliMeasure hα
  have : IsProbabilityMeasure (sampleMeasure μ α N) := isProbabilityMeasure_sampleMeasure μ hα N
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have huniv : {ω : SampleSpace d 0 | ∀ i : Fin 0,
        (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * (0 : ℕ) * α ≤
          ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
        ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
          (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * (0 : ℕ) * α} =
        Set.univ := by ext ω; simp
    rw [huniv, probReal_univ]; simp
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · have hsub_ae : (Set.univ : Set (SampleSpace d N)) =ᵐ[sampleMeasure μ 0 N]
        {ω | ∀ i : Fin N,
          (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 0 ≤
            ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
          ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
            (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 0} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ae_sampleLabels_empty_of_zero μ] with ω hω
      refine ⟨fun _ i ↦ ?_, fun _ ↦ Set.mem_univ ω⟩
      have hcnt0 : ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i = 0 := by
        rw [ballSubsetCount_def, hω, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj; exact Finset.notMem_empty j (Finset.mem_filter.mp hj).1
      rw [hcnt0]; simp
    rw [← measureReal_congr hsub_ae, probReal_univ]
    linarith [show 0 ≤ C * (N : ℝ) * Real.exp (-c * (N : ℝ) * 0 * τ ^ d * ϑ ^ 2) by positivity]
  by_cases hsmall : (N : ℝ) * α * τ ^ d * ϑ ^ 2 < M₀
  · have hexp_ge : Real.exp (-c * M₀) ≤ Real.exp (-c * (N : ℝ) * α * τ ^ d * ϑ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hc_pos])
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
    have hCexp : 1 ≤ C * (N : ℝ) * Real.exp (-c * (N : ℝ) * α * τ ^ d * ϑ ^ 2) :=
      calc (1 : ℝ) = Real.exp (c * M₀) * Real.exp (-c * M₀) := by rw [← Real.exp_add]; simp
        _ ≤ C * Real.exp (-c * (N : ℝ) * α * τ ^ d * ϑ ^ 2) :=
            mul_le_mul hC_ge_exp hexp_ge (Real.exp_pos _).le hC_pos.le
        _ ≤ C * (N : ℝ) * Real.exp (-c * (N : ℝ) * α * τ ^ d * ϑ ^ 2) := by
            nlinarith [mul_nonneg hC_pos.le (Real.exp_pos (-c * (N : ℝ) * α * τ ^ d * ϑ ^ 2)).le]
    exact le_trans (by linarith) measureReal_nonneg
  push Not at hsmall
  have hτ_pos : 0 < τ := hτ.1
  have hϑ_pos : 0 < ϑ := hϑ.1
  let g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × Bool) → ℝ :=
    fun x₀ z ↦ if z.2 = true ∧ dist x₀ z.1 ≤ τ then 1 else 0
  let K : Set (EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × Bool)) :=
    {p | p.2.2 = true} ∩ {p | dist p.1 p.2.1 ≤ τ}
  have hg_meas : Measurable (Function.uncurry g) := by
    have hK : MeasurableSet K :=
      ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_snd)).inter
        (isClosed_le (continuous_fst.dist (continuous_fst.comp continuous_snd))
          continuous_const).measurableSet
    rw [show Function.uncurry g = K.indicator (fun _ ↦ (1 : ℝ)) from by
      ext ⟨x₀, ⟨y, b⟩⟩; by_cases hb : b = true <;> by_cases hd : dist x₀ y ≤ τ <;>
        simp [g, K, hb, hd]]
    exact measurable_const.indicator hK
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x₀ ↦ ∫ w, g x₀ w ∂(μ.prod (bernoulliMeasure α))
  have hm_eq : ∀ x₀, m x₀ = α * (μ.real (Metric.closedBall x₀ τ)) := fun x₀ ↦ by
    have hg_ind : g x₀ = (Metric.closedBall x₀ τ ×ˢ ({true} : Set Bool)).indicator (fun _ ↦ 1) := by
      ext ⟨y, b⟩; by_cases hb : b = true <;> by_cases hd : dist x₀ y ≤ τ <;>
        simp [g, Metric.mem_closedBall, dist_comm, hb, hd]
    rw [show m x₀ = ∫ w, (Metric.closedBall x₀ τ ×ˢ ({true} : Set Bool)).indicator
        (fun _ ↦ 1) w ∂(μ.prod (bernoulliMeasure α)) by simp [m, hg_ind],
      integral_indicator (isClosed_closedBall.measurableSet.prod (measurableSet_singleton _)),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def (μ := μ),
      ← measureReal_def (μ := bernoulliMeasure α),
      bernoulliMeasure_real_singleton_true hα, mul_comm]
  have hμ_ball : ∀ x₀, μ.real (Metric.closedBall x₀ τ) = ∫ y in Metric.ball x₀ τ ∩ Ω, ρ y :=
    fun x₀ ↦ by
      rw [measureReal_densityMeasure_eq_integral hΩ.measurableSet (fun _ hy ↦ hρ.nonneg hy)
        (hρ.integrableOn hΩ)]
      exact setIntegral_congr_set (ball_inter_ae_eq_closedBall_inter hd Ω x₀ τ).symm
  have hm_approx : ∀ x₀ ∈ Ω,
      |m x₀ - α * ballDensityVolume Ω ρ τ x₀| ≤ a * τ * ballDensityVolume Ω ρ τ x₀ * α := by
    intro x₀ hx₀
    rw [hm_eq x₀, hμ_ball x₀, ballDensityVolume_apply]
    have hs_lt : volume (Metric.ball x₀ τ ∩ Ω) < ⊤ :=
      hΩ.volume_lt_top.trans_le' (measure_mono Set.inter_subset_right)
    have hρ_int : IntegrableOn ρ (Metric.ball x₀ τ ∩ Ω) :=
      (hρ.integrableOn hΩ).mono_set Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ ↦ ρ x₀) (Metric.ball x₀ τ ∩ Ω) :=
      integrableOn_const (hs := hs_lt.ne)
    have hconst : ∫ _y in Metric.ball x₀ τ ∩ Ω, ρ x₀ = ρ x₀ * volume.real (Metric.ball x₀ τ ∩ Ω) :=
      by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [show α * (∫ y in Metric.ball x₀ τ ∩ Ω, ρ y) -
        α * (ρ x₀ * volume.real (Metric.ball x₀ τ ∩ Ω)) =
        α * ∫ y in Metric.ball x₀ τ ∩ Ω, (ρ y - ρ x₀) by
      rw [← hconst, ← mul_sub, ← integral_sub hρ_int hc_int], abs_mul, abs_of_nonneg hα.1]
    have hint_bd : |∫ y in Metric.ball x₀ τ ∩ Ω, (ρ y - ρ x₀)| ≤
        a * τ * (ρ x₀ * volume.real (Metric.ball x₀ τ ∩ Ω)) :=
      calc |∫ y in Metric.ball x₀ τ ∩ Ω, (ρ y - ρ x₀)|
          ≤ ∫ y in Metric.ball x₀ τ ∩ Ω, |ρ y - ρ x₀| := abs_integral_le_integral_abs
        _ ≤ ∫ _y in Metric.ball x₀ τ ∩ Ω, (a * τ * ρ x₀) := by
            refine setIntegral_mono_on (hρ_int.sub hc_int).abs
              (integrableOn_const (hs := hs_lt.ne)) (measurableSet_ball.inter hΩ.measurableSet)
              fun y hy ↦ ?_
            have hdist : ‖y - x₀‖ ≤ τ := by
              simpa [dist_eq_norm] using (Metric.mem_ball.mp hy.1).le
            have hMa : M ≤ a * ρ x₀ :=
              (show M = a * ρmin by dsimp [a]; rw [div_mul_cancel₀ _ hρmin_pos.ne']).le.trans
                (mul_le_mul_of_nonneg_left (hρmin x₀ hx₀) ha_pos.le)
            calc |ρ y - ρ x₀| ≤ M * ‖y - x₀‖ := hM_lip y hy.2 x₀ hx₀
              _ ≤ M * τ := mul_le_mul_of_nonneg_left hdist hM_pos.le
              _ ≤ a * ρ x₀ * τ := mul_le_mul_of_nonneg_right hMa hτ_pos.le
              _ = a * τ * ρ x₀ := by ring
        _ = a * τ * (ρ x₀ * volume.real (Metric.ball x₀ τ ∩ Ω)) := by
            rw [setIntegral_const, smul_eq_mul]; ring
    exact (mul_le_mul_of_nonneg_left hint_bd hα.1).trans_eq (by ring)
  let t : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x₀ ↦ ϑ * Ω.indicator (ballDensityVolume Ω ρ τ) x₀ * (N : ℝ) * α
  have ht_meas : Measurable t :=
    ((measurable_const.mul (measurable_indicator_ballDensityVolume hΩ hρ τ)).mul
      measurable_const).mul measurable_const
  let V : ℝ := V₀ * α * τ ^ d
  let q : ℝ := c * (N : ℝ) * α * τ ^ d * ϑ ^ 2
  have hbd : ∀ x₀ ∈ Ω, ∀ z, |g x₀ z - m x₀| ≤ 1 := fun x₀ _ z ↦ by
    have hm0 : 0 ≤ m x₀ := by rw [hm_eq x₀]; positivity
    have hm1 : m x₀ ≤ 1 := by
      rw [hm_eq x₀]
      exact (mul_le_mul hα.2 ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
        measureReal_nonneg zero_le_one).trans_eq (one_mul 1)
    have hg0 : 0 ≤ g x₀ z := by dsimp [g]; split_ifs <;> norm_num
    have hg1 : g x₀ z ≤ 1 := by dsimp [g]; split_ifs <;> norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hvar : ∀ x₀ ∈ Ω, ∫ z, (g x₀ z - m x₀) ^ 2 ∂(μ.prod (bernoulliMeasure α)) ≤ V := by
    intro x₀ _
    refine (integral_sub_integral_sq_le (M := 1)
      (hg_meas.comp (measurable_const.prodMk measurable_id))
      (fun z ↦ by dsimp [g]; split_ifs <;> norm_num)).trans ?_
    have hg_sq : ∀ z, g x₀ z ^ 2 = g x₀ z := fun z ↦ by dsimp [g]; split_ifs <;> norm_num
    change ∫ z, g x₀ z ^ 2 ∂(μ.prod (bernoulliMeasure α)) ≤ V
    rw [integral_congr_ae (ae_of_all _ hg_sq)]
    change m x₀ ≤ V
    rw [hm_eq x₀, hμ_ball x₀]
    have hs_lt : volume (Metric.ball x₀ τ ∩ Ω) < ⊤ :=
      hΩ.volume_lt_top.trans_le' (measure_mono Set.inter_subset_right)
    have hμ_le : ∫ y in Metric.ball x₀ τ ∩ Ω, ρ y ≤ M * (C_vol * τ ^ d) :=
      (setIntegral_mono_on ((hρ.integrableOn hΩ).mono_set Set.inter_subset_right)
        (integrableOn_const (hs := hs_lt.ne)) (measurableSet_ball.inter hΩ.measurableSet)
        fun y hy ↦ (le_abs_self _).trans (hM_bd y hy.2)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_comm]) |>.trans
          (mul_le_mul_of_nonneg_left (hvol_hi τ hτ_pos.le x₀) hM_pos.le)
    exact (mul_le_mul_of_nonneg_left hμ_le hα.1).trans_eq (by dsimp [V, V₀]; ring)
  have hbv_lo : ∀ x₀ ∈ Ω, v₀ * τ ^ d ≤ ballDensityVolume Ω ρ τ x₀ := fun x₀ hx₀ ↦ by
    rw [ballDensityVolume_apply, show v₀ * τ ^ d = ρmin * (c_vol * τ ^ d) by dsimp [v₀]; ring]
    exact mul_le_mul (hρmin x₀ hx₀) (hvol_lo τ hτ x₀ hx₀)
      (mul_nonneg hc_vol.le (pow_nonneg hτ_pos.le d)) (hρ.nonneg hx₀)
  have hbv_hi : ∀ x₀ ∈ Ω, ballDensityVolume Ω ρ τ x₀ ≤ V₀ * τ ^ d := fun x₀ hx₀ ↦ by
    rw [ballDensityVolume_apply, show V₀ * τ ^ d = M * (C_vol * τ ^ d) by dsimp [V₀]; ring]
    exact mul_le_mul ((le_abs_self _).trans (hM_bd x₀ hx₀)) (hvol_hi τ hτ_pos.le x₀)
      measureReal_nonneg hM_pos.le
  have ht_lo : ∀ x₀ ∈ Ω, 2 * (1 : ℝ) ≤ t x₀ := fun x₀ hx₀ ↦ by
    rw [show t x₀ = ϑ * ballDensityVolume Ω ρ τ x₀ * (N : ℝ) * α by simp [t, hx₀]]
    have hϑ2 : ϑ ^ 2 ≤ ϑ := by nlinarith [hϑ.1, hϑ.2]
    have hNατ : 0 ≤ (N : ℝ) * α * τ ^ d := by positivity
    calc 2 * (1 : ℝ) = v₀ * M₀ := by dsimp [M₀]; field_simp [hv₀_pos.ne']
      _ ≤ v₀ * ((N : ℝ) * α * τ ^ d * ϑ ^ 2) := mul_le_mul_of_nonneg_left hsmall hv₀_pos.le
      _ ≤ v₀ * ((N : ℝ) * α * τ ^ d * ϑ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hϑ2 hNατ) hv₀_pos.le
      _ = ϑ * (v₀ * τ ^ d) * (N : ℝ) * α := by ring
      _ ≤ ϑ * ballDensityVolume Ω ρ τ x₀ * (N : ℝ) * α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbv_lo x₀ hx₀) hϑ_pos.le) (Nat.cast_nonneg N)) hα.1
  have hq_bd : ∀ x₀ ∈ Ω, q ≤ (t x₀ / 2) ^ 2 / (2 * ((N : ℝ) * V + 1 * (t x₀ / 2) / 3)) := by
    intro x₀ hx₀
    have ht_eq : t x₀ = ϑ * ballDensityVolume Ω ρ τ x₀ * (N : ℝ) * α := by simp [t, hx₀]
    have ht_ge : v₀ * (N : ℝ) * α * τ ^ d * ϑ ≤ t x₀ := by
      rw [ht_eq]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbv_lo x₀ hx₀) hϑ_pos.le)
        (by positivity : 0 ≤ (N : ℝ) * α)).trans_eq' (by ring) |>.trans_eq (by ring)
    have ht_le : t x₀ ≤ V₀ * (N : ℝ) * α * τ ^ d := by
      rw [ht_eq]
      have h1 : ϑ * ballDensityVolume Ω ρ τ x₀ ≤ 1 * (V₀ * τ ^ d) :=
        mul_le_mul hϑ.2 (hbv_hi x₀ hx₀) (mul_nonneg (hρ.nonneg hx₀) measureReal_nonneg) zero_le_one
      exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (N : ℝ) * α)).trans_eq'
        (by ring) |>.trans_eq (by ring)
    have hnum_ge : (1 / 4 : ℝ) * v₀ ^ 2 * (N : ℝ) ^ 2 * α ^ 2 * (τ ^ d) ^ 2 * ϑ ^ 2 ≤
        (t x₀ / 2) ^ 2 := by
      have hhalf : (v₀ * (N : ℝ) * α * τ ^ d * ϑ) / 2 ≤ t x₀ / 2 := by linarith
      have hnn0 : 0 ≤ (v₀ * (N : ℝ) * α * τ ^ d * ϑ) / 2 := by positivity
      exact (by ring : (1 / 4 : ℝ) * v₀ ^ 2 * (N : ℝ) ^ 2 * α ^ 2 * (τ ^ d) ^ 2 * ϑ ^ 2 =
        ((v₀ * (N : ℝ) * α * τ ^ d * ϑ) / 2) ^ 2) ▸
        (sq_le_sq₀ hnn0 (hnn0.trans hhalf)).mpr hhalf
    have hden_pos : 0 < 2 * ((N : ℝ) * V + 1 * (t x₀ / 2) / 3) := by
      have hNV : 0 < (N : ℝ) * V := by positivity
      linarith [ht_lo x₀ hx₀]
    have hden_le : 2 * ((N : ℝ) * V + 1 * (t x₀ / 2) / 3) ≤
        (7 / 3 : ℝ) * V₀ * (N : ℝ) * α * τ ^ d := by
      have hV_eq : (N : ℝ) * V = V₀ * (N : ℝ) * α * τ ^ d := by dsimp [V]; ring
      linarith
    calc q = ((1 / 4 : ℝ) * v₀ ^ 2 * (N : ℝ) ^ 2 * α ^ 2 * (τ ^ d) ^ 2 * ϑ ^ 2) /
          ((7 / 3 : ℝ) * V₀ * (N : ℝ) * α * τ ^ d) := by dsimp [q, c]; field_simp; ring
      _ ≤ (t x₀ / 2) ^ 2 / ((7 / 3 : ℝ) * V₀ * (N : ℝ) * α * τ ^ d) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (t x₀ / 2) ^ 2 / (2 * ((N : ℝ) * V + 1 * (t x₀ / 2) / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := exists_badSet_abs_sum_sub_le μ (bernoulliMeasure α)
    hΩ.measurableSet hg_meas ht_meas zero_lt_one (by positivity) (by positivity)
    hbd hvar (fun x₀ hx₀ b₀ ↦ hbd x₀ hx₀ (x₀, b₀)) ht_lo hq_bd
  have hC_prob : (sampleMeasure μ α N).real E_bad ≤ C * (N : ℝ) * Real.exp (-q) :=
    hE_prob.trans (by gcongr)
  have htarget : {ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_badᶜ ⊆
      {ω : SampleSpace d N | ∀ i : Fin N,
        (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * α ≤
          ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
        ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
          (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * α} := by
    intro ω ⟨hmem, hnot_bad⟩ i
    have hxi : (ω i).1 ∈ Ω := hmem i
    have hlt := hE_good ω hnot_bad i hxi
    have hcnt := ballSubsetCount_sampleLabels_eq_sum ω τ i
    have ht_eq : t (ω i).1 = ϑ * ballDensityVolume Ω ρ τ (samplePoints ω i) * (N : ℝ) * α := by
      simp [t, hxi]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← hcnt,
      ht_eq] at hlt
    have hN_m : |(N : ℝ) * m (samplePoints ω i) -
        ballDensityVolume Ω ρ τ (samplePoints ω i) * (N : ℝ) * α| ≤
        a * τ * ballDensityVolume Ω ρ τ (samplePoints ω i) * (N : ℝ) * α := by
      rw [show (N : ℝ) * m (samplePoints ω i) -
          ballDensityVolume Ω ρ τ (samplePoints ω i) * (N : ℝ) * α =
          (N : ℝ) * (m (samplePoints ω i) - α * ballDensityVolume Ω ρ τ (samplePoints ω i)) by
        ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      simpa only [samplePoints_apply] using
        (mul_le_mul_of_nonneg_left (hm_approx _ hxi) (Nat.cast_nonneg N)).trans_eq (by ring)
    have hlt' : |((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) -
        (N : ℝ) * m (samplePoints ω i)| <
        ϑ * ballDensityVolume Ω ρ τ (samplePoints ω i) * (N : ℝ) * α := hlt
    have hbdv := abs_le.mp ((abs_sub_le ((ballSubsetCount (samplePoints ω)
      (sampleLabels ω) τ i : ℕ) : ℝ) ((N : ℝ) * m (samplePoints ω i))
      (ballDensityVolume Ω ρ τ (samplePoints ω i) * (N : ℝ) * α)).trans
      (add_le_add hlt'.le hN_m))
    constructor <;> linarith
  have hge := ae_event_to_measureReal_ge hE_meas (ae_samplePoints_mem hΩ ρ hα) htarget hC_prob
  rwa [show -q = -c * (N : ℝ) * α * τ ^ d * ϑ ^ 2 by dsimp [q]; ring] at hge

/-- Uniform polynomial scaling $C_1 N \alpha \tau^d \le
\#\{y \in A_N : |x - y| \le \tau\} \le C_2 N \alpha \tau^d$ for all $\tau \in (0, \tau_0)$,
with constants $\tau_0, C_1, C_2, C, c > 0$ ($c < C$) independent of $\alpha$ and $N$. -/
theorem lemma_app_BallBound_uniform {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ τ₀ > 0, ∃ C₁ > 0, ∃ C₂ > C₁, ∃ C > 0, ∃ c > 0, c < C ∧ ∀ (N : ℕ) {α τ : ℝ},
      α ∈ Set.Icc (0 : ℝ) 1 → τ ∈ Set.Ioo (0 : ℝ) τ₀ →
        (sampleMeasure (densityMeasure Ω ρ) α N).real
          {ω | ∀ i : Fin N,
            C₁ * N * α * τ ^ d ≤
              ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
            ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
              C₂ * N * α * τ ^ d} ≥
          1 - C * N * Real.exp (-c * N * α * τ ^ d) := by
  obtain ⟨a, ha, C, hC, c₀, hc₀, hc₀C, hball⟩ := lemma_app_BallBound hΩ hρ
  obtain ⟨ρmin, hρmin_pos, hρmin⟩ := hρ.exists_lowerBound
  obtain ⟨M_raw, hbd_raw, _⟩ := hρ.exists_upperBound
  let M : ℝ := max M_raw 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨c_vol, C_vol, hc_vol, hC_vol, hvol_lo, hvol_hi⟩ :=
    hΩ.isBoundedLipschitzDomain.exists_interiorBall_volumeReal_bounds
  let τ₀ : ℝ := min 1 (1 / (2 * a))
  let C₁ : ℝ := (1 / 4 : ℝ) * ρmin * c_vol
  let C₂ : ℝ := max ((7 / 4 : ℝ) * M * C_vol) (C₁ + 1)
  let c : ℝ := c₀ * (1 / 4 : ℝ) ^ 2
  have hc_lt_C : c < C := by dsimp [c]; linarith
  refine ⟨τ₀, lt_min one_pos (div_pos one_pos (by positivity)), C₁, by positivity, C₂,
    lt_of_lt_of_le (by linarith) (le_max_right _ _), C, hC, c, by positivity, hc_lt_C,
    fun N {α τ} hα hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ.1
  have hτ_Ioc : τ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hτ_pos, hτ.2.le.trans (min_le_left _ _)⟩
  have hϑ_Ioc : (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have haτ : a * τ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hτ.2.le.trans (min_le_right _ _))
    ha.le).trans_eq (by field_simp [ha.ne'])
  let P := sampleMeasure (densityMeasure Ω ρ) α N
  have : IsProbabilityMeasure P := isProbabilityMeasure_sampleMeasure (densityMeasure Ω ρ) hα N
  have hprob := hball N hα hτ_Ioc hϑ_Ioc
  rw [show -c₀ * (N : ℝ) * α * τ ^ d * (1 / 4 : ℝ) ^ 2 = -c * (N : ℝ) * α * τ ^ d by
    dsimp [c]; ring] at hprob
  let E_ball : Set (SampleSpace d N) :=
    {ω | ∀ i : Fin N,
      (1 - 1 / 4 - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * α ≤
        ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
      ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
        (1 + 1 / 4 + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * α}
  have hsub : {ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_ball ⊆
      {ω : SampleSpace d N | ∀ i : Fin N,
        C₁ * N * α * τ ^ d ≤ ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
        ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
          C₂ * N * α * τ ^ d} := by
    intro ω ⟨hmem, hω⟩ i
    obtain ⟨hlo, hhi⟩ := hω i
    have hNα : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) hα.1
    have hbv_lo : ρmin * c_vol * τ ^ d ≤ ballDensityVolume Ω ρ τ (samplePoints ω i) := by
      rw [ballDensityVolume_apply, mul_assoc]
      exact mul_le_mul (hρmin _ (hmem i)) (hvol_lo τ hτ_Ioc _ (hmem i))
        (mul_nonneg hc_vol.le (pow_nonneg hτ_pos.le d)) (hρ.nonneg (hmem i))
    have hbv_hi : ballDensityVolume Ω ρ τ (samplePoints ω i) ≤ M * C_vol * τ ^ d := by
      rw [ballDensityVolume_apply, mul_assoc]
      exact mul_le_mul ((le_abs_self _).trans ((hbd_raw _ (hmem i)).1.trans (le_max_left _ _)))
        (hvol_hi τ hτ_pos.le _) measureReal_nonneg hM_pos.le
    constructor
    · have h1 := mul_le_mul (by linarith : (1 / 4 : ℝ) ≤ 1 - 1 / 4 - a * τ) hbv_lo
        (mul_nonneg (mul_nonneg hρmin_pos.le hc_vol.le) (pow_nonneg hτ_pos.le d)) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hNα
      calc C₁ * (N : ℝ) * α * τ ^ d =
            ((1 / 4 : ℝ) * (ρmin * c_vol * τ ^ d)) * ((N : ℝ) * α) := by dsimp [C₁]; ring
        _ ≤ ((1 - 1 / 4 - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i)) *
              ((N : ℝ) * α) := h2
        _ = (1 - 1 / 4 - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * (N : ℝ) * α := by
            ring
        _ ≤ _ := hlo
    · refine hhi.trans ?_
      have h1 := mul_le_mul (by linarith : 1 + 1 / 4 + a * τ ≤ 7 / 4) hbv_hi
        (mul_nonneg (hρ.nonneg (hmem i)) measureReal_nonneg) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 hNα
      have h3 : (7 / 4 : ℝ) * (M * C_vol * τ ^ d) * ((N : ℝ) * α) ≤
          C₂ * ((N : ℝ) * α * τ ^ d) :=
        (mul_le_mul_of_nonneg_right (le_max_left ((7 / 4 : ℝ) * M * C_vol) (C₁ + 1))
          (by positivity : 0 ≤ (N : ℝ) * α * τ ^ d)).trans_eq' (by ring)
      linarith [show (1 + 1 / 4 + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) *
        (N : ℝ) * α = ((1 + 1 / 4 + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i)) *
        ((N : ℝ) * α) by ring,
        show C₂ * (N : ℝ) * α * τ ^ d = C₂ * ((N : ℝ) * α * τ ^ d) by ring]
  have hinter : P.real ({ω | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_ball) = P.real E_ball := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_samplePoints_mem hΩ ρ hα] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  exact hprob.trans (by rw [← hinter]; exact measureReal_mono hsub (measure_ne_top P _))

private lemma measureReal_samplePoints_eq_of_one {d N : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {E : Set (Fin N → EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (sampleMeasure μ α N).real (samplePoints ⁻¹' E) =
      (sampleMeasure μ 1 N).real (samplePoints ⁻¹' E) := by
  rw [measureReal_def, (measurePreserving_samplePoints (N := N) μ hα).measure_preimage
      hE.nullMeasurableSet, measureReal_def,
    (measurePreserving_samplePoints (N := N) μ ⟨zero_le_one, le_rfl⟩).measure_preimage
      hE.nullMeasurableSet]


lemma lemma_app_BallBound_univ_uniform {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ τ₀ > 0, ∃ C₁ > 0, ∃ C₂ > C₁, ∃ C > 0, ∃ c > 0, ∀ (N : ℕ) {α τ : ℝ},
      α ∈ Set.Icc (0 : ℝ) 1 → τ ∈ Set.Ioo (0 : ℝ) τ₀ →
        ∃ E_good : Set (SampleSpace d N), MeasurableSet E_good ∧
          (sampleMeasure (densityMeasure Ω ρ) α N).real E_good ≥
            1 - C * N * Real.exp (-c * N * τ ^ d) ∧
          ∀ ω ∈ E_good, ∀ i : Fin N,
            C₁ * N * τ ^ d ≤ ((ballSubsetCount (samplePoints ω) Finset.univ τ i : ℕ) : ℝ) ∧
            ((ballSubsetCount (samplePoints ω) Finset.univ τ i : ℕ) : ℝ) ≤ C₂ * N * τ ^ d := by
  obtain ⟨τ₀, hτ₀, C₁, hC₁, C₂, hC₂, C, hC, c, hc, _, hball⟩ :=
    lemma_app_BallBound_uniform hΩ hρ
  refine ⟨τ₀, hτ₀, C₁, hC₁, C₂, hC₂, C, hC, c, hc, fun N {α τ} hα hτ ↦ ?_⟩
  let μ := densityMeasure Ω ρ
  have : IsProbabilityMeasure (sampleMeasure μ 1 N) :=
    isProbabilityMeasure_sampleMeasure μ ⟨zero_le_one, le_rfl⟩ N
  let E_x := {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ i : Fin N,
    C₁ * N * τ ^ d ≤ ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ∧
    ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ≤ C₂ * N * τ ^ d}
  have hmeas_E := measurableSet_ballSubsetCount_univ_bounds (d := d) (N := N) τ
    (C₁ * N * τ ^ d) (C₂ * N * τ ^ d)
  refine ⟨samplePoints ⁻¹' E_x, hmeas_E.preimage measurable_samplePoints, ?_, fun ω hω ↦ hω⟩
  have heq_ae : {ω : SampleSpace d N | ∀ i : Fin N,
      C₁ * N * 1 * τ ^ d ≤ ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
      ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
        C₂ * N * 1 * τ ^ d} =ᵐ[sampleMeasure μ 1 N] (samplePoints ⁻¹' E_x) := by
    filter_upwards [ae_sampleLabels_univ_of_one μ] with ω hω
    simp [E_x, hω]
  rw [measureReal_samplePoints_eq_of_one μ hα hmeas_E, ← measureReal_congr heq_ae]
  simpa using hball N ⟨zero_le_one, le_rfl⟩ hτ

lemma lemma_app_BallBound_univ_indicator {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ a > 0, ∃ C > 0, ∃ c > 0, ∀ (N : ℕ) {α τ ϑ : ℝ},
      α ∈ Set.Icc (0 : ℝ) 1 → τ ∈ Set.Ioc (0 : ℝ) 1 → ϑ ∈ Set.Ioc (0 : ℝ) 1 →
        ∃ E_good : Set (SampleSpace d N), MeasurableSet E_good ∧
          (sampleMeasure (densityMeasure Ω ρ) α N).real E_good ≥
            1 - C * N * Real.exp (-c * N * τ ^ d * ϑ ^ 2) ∧
          ∀ ω ∈ E_good, ∀ i : Fin N, samplePoints ω i ∈ Ω →
            (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N ≤
              ((ballSubsetCount (samplePoints ω) Finset.univ τ i : ℕ) : ℝ) ∧
            ((ballSubsetCount (samplePoints ω) Finset.univ τ i : ℕ) : ℝ) ≤
              (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N := by
  obtain ⟨a, ha, C, hC, c, hc, _, hball⟩ := lemma_app_BallBound hΩ hρ
  refine ⟨a, ha, C, hC, c, hc, fun N {α τ ϑ} hα hτ hϑ ↦ ?_⟩
  let μ := densityMeasure Ω ρ
  have : IsProbabilityMeasure (sampleMeasure μ 1 N) :=
    isProbabilityMeasure_sampleMeasure μ ⟨zero_le_one, le_rfl⟩ N
  let bv : EuclideanSpace ℝ (Fin d) → ℝ := Ω.indicator (ballDensityVolume Ω ρ τ)
  let E_x : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin N, x i ∈ Ω →
      (1 - ϑ - a * τ) * bv (x i) * N ≤ ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ∧
      ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ≤ (1 + ϑ + a * τ) * bv (x i) * N}
  have hbv_meas : Measurable bv := measurable_indicator_ballDensityVolume hΩ hρ τ
  have hE_x_meas : MeasurableSet E_x := by
    rw [show E_x = ⋂ i : Fin N, ({x | x i ∈ Ω}ᶜ ∪
        ({x | (1 - ϑ - a * τ) * bv (x i) * N ≤ ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ)} ∩
        {x | ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ≤
          (1 + ϑ + a * τ) * bv (x i) * N})) from by ext x; simp [E_x, imp_iff_not_or]]
    refine MeasurableSet.iInter fun i ↦
      (hΩ.measurableSet.preimage (measurable_pi_apply i)).compl.union
        ((measurableSet_le ((measurable_const.mul (hbv_meas.comp (measurable_pi_apply i))).mul
            measurable_const) (measurable_ballSubsetCount_univ τ i)).inter
          (measurableSet_le (measurable_ballSubsetCount_univ τ i)
            ((measurable_const.mul (hbv_meas.comp (measurable_pi_apply i))).mul
              measurable_const)))
  refine ⟨samplePoints ⁻¹' E_x, hE_x_meas.preimage measurable_samplePoints, ?_, fun ω hω i hi ↦ ?_⟩
  · have hsub : {ω : SampleSpace d N | sampleLabels ω = Finset.univ} ∩
        {ω | ∀ i : Fin N,
          (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 1 ≤
            ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
          ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
            (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 1} ⊆
        samplePoints ⁻¹' E_x := by
      intro ω ⟨hlab, hω⟩ i hi
      have hωi := hω i; rw [hlab] at hωi
      simpa only [E_x, Set.mem_preimage, Set.mem_ofPred_eq, bv, Set.indicator_of_mem hi,
        mul_one] using hωi
    have hinter_eq : (sampleMeasure μ 1 N).real ({ω | sampleLabels ω = Finset.univ} ∩
        {ω | ∀ i : Fin N,
          (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 1 ≤
            ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
          ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
            (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 1}) =
        (sampleMeasure μ 1 N).real {ω | ∀ i : Fin N,
          (1 - ϑ - a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 1 ≤
            ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
          ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤
            (1 + ϑ + a * τ) * ballDensityVolume Ω ρ τ (samplePoints ω i) * N * 1} := by
      refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [ae_sampleLabels_univ_of_one μ] with ω hω
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
    rw [measureReal_samplePoints_eq_of_one μ hα hE_x_meas]
    have hmono := measureReal_mono hsub (measure_ne_top (sampleMeasure μ 1 N) _)
    rw [hinter_eq] at hmono
    simpa using (hball N ⟨zero_le_one, le_rfl⟩ hτ hϑ).trans hmono
  · simpa only [E_x, Set.mem_preimage, Set.mem_ofPred_eq, bv, Set.indicator_of_mem hi] using
      hω i hi

end BallBound


end Papers.arxiv_2104_10837
