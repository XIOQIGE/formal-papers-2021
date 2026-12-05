module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyan Ding, Qin Li, "Constrained Ensemble
   Langevin Monte Carlo", arXiv:2102.04279 (v4), https://arxiv.org/abs/2102.04279, DOI:
   https://doi.org/10.3934/fods.2021034. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04279.CEnLMCDiscError
public import Papers.arxiv_2102_04279.Defs
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import PaperLib.Probability.Diffusion.LogConcaveGibbs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Independence.CondExp

/-!
# CEnLMC Neighbor-Refined Ensemble and Discretization Fluctuation Variance

Variance bounds retaining `1 / N^m_i` for the ensemble gradient approximation error
`G^m_i - ∇f(x^m_i)` and the centered discretization fluctuation `(G^m_i - F^m_i) - bias`.

## Source correspondence (`arXiv:2102.04279v4`, `submit_revision.tex`)

* `lem:E^m_i`, `eqn:conerror2` -> `cEnLMC_ensembleError_sq_integral_le_inv_neighbors`,
  `cEnLMC_discFluct_sq_integral_le`.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (condExp_comp_prodMk_ae_eq_integral_of_indep)
open scoped ENNReal RealInnerProductSpace

private lemma core2_integral_stdGaussian_le {d : ℕ} {h η R1 R2 M : ℝ}
    (hh : 0 < h) (hηR2 : η ≤ R2) (hM : 0 ≤ M)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ c q.1 q.2))
    {mean : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmean_eq : ∀ wj xi, ∫ y, pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = mean xi)
    {wi wj xi : EuclideanSpace ℝ (Fin d)} (hxi : ‖xi - wi‖ ≤ R1) (hw : ‖wj - wi‖ ≤ R2)
    (hc_bound : ∀ xj, ‖xj - xi‖ ≤ η → |c xj xi| ≤ M * ‖xj - xi‖) :
    ∫ y, ‖pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y) - mean xi‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ((alphaConst d η * M) ^ 2 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        η)).toReal * Real.exp (R2 * (R2 + R1) / h)) *
        ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (‖xi - wi‖ ^ 2 / (4 * h))) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)
  have hc_xi : Measurable (fun xj ↦ c xj xi) := hc_meas.comp (measurable_id.prodMk measurable_const)
  have hφ := integrable_stdGaussian_pairCore (c := c) hh hM wj xi hc_xi hc_bound
  have hφ_meas : Measurable φ := measurable_pairCore hc_meas
    ((measurable_const (a := wj)).add (measurable_id.const_smul √(2 * h)))
    (measurable_const (a := xi)) (measurable_gaussianStepDensity d h)
  let C_pair : ℝ := alphaConst d η * M *
    ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp ((η + R1 + R2) ^ 2 / (2 * h)))
  have hφ2 : Integrable (fun y ↦ ‖φ y‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    Integrable.of_bound (hφ_meas.norm.pow_const 2).aestronglyMeasurable (C_pair ^ 2)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_pairCore_le_const_of_ball hh hM y hxi hw
          (hc_bound _)) 2)
  have hstep1 : ∫ y, ‖φ y - mean xi‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ y, ‖φ y‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [φ, hmean_eq wj xi] using integral_norm_sub_integral_sq_le hφ hφ2
  have hpt_sq : ∀ y, ‖φ y‖ ^ 2 ≤ ((alphaConst d η * M) ^ 2 * Real.exp (R2 * (R2 + R1) / h) *
      ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (‖xi - wi‖ ^ 2 / (4 * h)))) *
      (if ‖(wj + √(2 * h) • y) - xi‖ ≤ η then (gaussianStepDensity d h y)⁻¹ else 0) := fun y ↦ by
    have hnp := norm_pairCore_le (c := c) (η := η) hM (gaussianStepDensity_pos hh y)
      (hc_bound (wj + √(2 * h) • y))
    by_cases hy : ‖(wj + √(2 * h) • y) - xi‖ ≤ η
    · rw [ite_eq_left hy] at hnp ⊢
      have hp_nn : 0 ≤ (gaussianStepDensity d h y)⁻¹ :=
        inv_nonneg.2 (gaussianStepDensity_pos hh y).le
      have hsq : ‖φ y‖ ^ 2 ≤ ((alphaConst d η * M) ^ 2 * (gaussianStepDensity d h y)⁻¹) *
          (gaussianStepDensity d h y)⁻¹ := by
        dsimp only [φ]; rw [div_eq_mul_inv] at hnp
        exact (pow_le_pow_left₀ (norm_nonneg _) hnp 2).trans_eq (by ring)
      have hinv2 : (gaussianStepDensity d h y)⁻¹ ≤ Real.exp (R2 * (R2 + R1) / h) *
          ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (‖xi - wi‖ ^ 2 / (4 * h))) := by
        rw [gaussianStepDensity_inv_eq hh wj y]
        have hexp_le : Real.exp (‖(wj + √(2 * h) • y) - wj‖ ^ 2 / (4 * h)) ≤
            Real.exp (R2 * (R2 + R1) / h) * Real.exp (‖xi - wi‖ ^ 2 / (4 * h)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hdiff : ‖(wj + √(2 * h) • y) - wj‖ ^ 2 - ‖xi - wi‖ ^ 2 ≤ 4 * R2 * (R2 + R1) := by
            rw [show (wj + √(2 * h) • y) - wj = xi + ((wj + √(2 * h) • y) - xi) - wj by abel]
            exact norm_sub_sq_add_sub_le hxi hy hw hηR2
          have hdiv := div_le_div_of_nonneg_right hdiff (by positivity : (0 : ℝ) ≤ 4 * h)
          have h4 : (4 * R2 * (R2 + R1)) / (4 * h) = R2 * (R2 + R1) / h := by field_simp [hh.ne']
          rw [sub_div] at hdiv; linarith
        nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 4 * Real.pi * h) ((d : ℝ) / 2)]
      calc ‖φ y‖ ^ 2 ≤ ((alphaConst d η * M) ^ 2 * (gaussianStepDensity d h y)⁻¹) *
            (gaussianStepDensity d h y)⁻¹ := hsq
        _ ≤ ((alphaConst d η * M) ^ 2 * (Real.exp (R2 * (R2 + R1) / h) *
            ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (‖xi - wi‖ ^ 2 / (4 * h))))) *
            (gaussianStepDensity d h y)⁻¹ := by
          rw [mul_assoc, mul_comm (gaussianStepDensity d h y)⁻¹, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv2 (sq_nonneg _)) hp_nn
        _ = _ := by ring
    · rw [ite_eq_right hy] at hnp ⊢
      dsimp only [φ]; rw [norm_le_zero_iff.mp hnp, norm_zero, sq, mul_zero, mul_zero]
  refine hstep1.trans ((integral_mono hφ2 ((integrable_inv_gaussianStepDensity_closedBall η hh wj
    xi).const_mul _) hpt_sq).trans_eq ?_)
  rw [integral_const_mul, integral_inv_gaussianStepDensity_closedBall η hh wj xi]; ring

private lemma measurable_bool_ite {Ω : Type*} [mα : MeasurableSpace Ω] (S : Set Ω)
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    Measurable (fun ω ↦ if ω ∈ S then (true : Bool) else false) :=
  Measurable.ite hS measurable_const measurable_const

private lemma measurable_pairTerm_on {d N : ℕ} {Ω : Type*} [mα : MeasurableSpace Ω]
    (η R2 h : ℝ) {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ c q.1 q.2))
    {mean : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hm : Measurable mean)
    {S : Set Ω} (hS : MeasurableSet S) {w : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    (hw : Measurable w) {xi ξkj : Ω → EuclideanSpace ℝ (Fin d)} (hxi : Measurable xi)
    (hξkj : Measurable ξkj) {coeff : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hcoeff : Measurable coeff) (i j : Fin N) :
    Measurable (fun ω ↦ ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator (fun ω' ↦
      coeff (w ω') • (pairCore η c (w ω' j + √(2 * h) • ξkj ω') (xi ω')
        (gaussianStepDensity d h (ξkj ω')) - mean (xi ω'))) ω) :=
  ((hcoeff.comp hw).smul ((measurable_pairCore hc (((measurable_pi_apply j).comp hw).add
    (hξkj.const_smul √(2 * h))) hxi ((measurable_gaussianStepDensity d h).comp hξkj)).sub
    (hm.comp hxi))).indicator (hS.inter (measurableSet_le
      (((measurable_pi_apply j).comp hw).sub ((measurable_pi_apply i).comp hw)).norm
      measurable_const))

private lemma centeredTerm_cross_integral_zero {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {h η R2 M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ c q.1 q.2))
    {mean : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hmean_meas : Measurable mean)
    (hmean_eq : ∀ wj xi, ∫ y, pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = mean xi)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (k : ℕ) {i j₁ j₂ : Fin N}
    (hij2 : j₂ ≠ i) (h12 : j₁ ≠ j₂)
    {S : Set Ω} (hS_m1 : MeasurableSet[pastPlusSigma x0 ξ k i] S)
    {w : Ω → Fin N → EuclideanSpace ℝ (Fin d)} (hw_m1 : Measurable[pastPlusSigma x0 ξ k i] w)
    {xi : Ω → EuclideanSpace ℝ (Fin d)} (hxi_m1 : Measurable[pastPlusSigma x0 ξ k i] xi)
    (hxi_bd : ∀ ω ∈ S, ∀ xj, ‖xj - xi ω‖ ≤ η → |c xj (xi ω)| ≤ M * ‖xj - xi ω‖)
    {T1 T2 : Ω → EuclideanSpace ℝ (Fin d)}
    (hT1 : Measurable[pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j₁) inferInstance] T1)
    (hT2_eq : ∀ ω, T2 ω = ({ω' | ω' ∈ S ∧ ‖w ω' j₂ - w ω' i‖ ≤ R2}).indicator (fun ω' ↦
      (cEnLMCNeighbors R2 (w ω') i : ℝ)⁻¹ • (pairCore η c (w ω' j₂ + √(2 * h) • ξ k j₂ ω')
        (xi ω') (gaussianStepDensity d h (ξ k j₂ ω')) - mean (xi ω'))) ω)
    (hint : Integrable (fun ω ↦ ⟪T1 ω, T2 ω⟫) P) :
    ∫ ω, ⟪T1 ω, T2 ω⟫ ∂P = 0 := by
  classical
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  let coeff : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun w' ↦ (cEnLMCNeighbors R2 w' i : ℝ)⁻¹
  have hcoeff_meas : Measurable coeff := by
    simpa only [Function.comp_def] using
      measurable_inv.comp (measurable_from_top.comp (measurable_cEnLMCNeighbors R2 i))
  let Q := (EuclideanSpace ℝ (Fin d) × ((Fin N → EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin d)) × Bool) × EuclideanSpace ℝ (Fin d)
  let B : Ω → EuclideanSpace ℝ (Fin d) × ((Fin N → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) × Bool :=
    fun ω ↦ (T1 ω, (w ω, xi ω), if ω ∈ S then true else false)
  have hS12 : MeasurableSet[pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j₁) inferInstance]
      S := (@le_sup_left (MeasurableSpace Ω) _ (pastPlusSigma x0 ξ k i) _) S hS_m1
  have hw12 : Measurable[pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j₁) inferInstance] w :=
    hw_m1.mono le_sup_left le_rfl
  have hxi12 : Measurable[pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j₁) inferInstance]
      xi := hxi_m1.mono le_sup_left le_rfl
  have hB : Measurable[pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j₁) inferInstance] B :=
    hT1.prodMk ((hw12.prodMk hxi12).prodMk (measurable_bool_ite
      (mα := pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j₁) inferInstance) S hS12))
  let Q_set : Set Q := {q | q.1.2.2 = true ∧ ‖q.1.2.1.1 j₂ - q.1.2.1.1 i‖ ≤ R2}
  let g2 : Q → EuclideanSpace ℝ (Fin d) := Q_set.indicator fun q ↦ coeff q.1.2.1.1 •
    (pairCore η c (q.1.2.1.1 j₂ + √(2 * h) • q.2) q.1.2.1.2 (gaussianStepDensity d h q.2) -
      mean q.1.2.1.2)
  let g : Q → ℝ := fun q ↦ ⟪q.1.1, g2 q⟫
  have hg : StronglyMeasurable g := by
    have hw' : Measurable (fun q : Q ↦ q.1.2.1.1) := measurable_fst.snd.fst.fst
    have hxi' : Measurable (fun q : Q ↦ q.1.2.1.2) := measurable_fst.snd.fst.snd
    have hg2 : Measurable g2 := ((hcoeff_meas.comp hw').smul ((measurable_pairCore hc_meas
      (((measurable_pi_apply j₂).comp hw').add (measurable_snd.const_smul √(2 * h))) hxi'
      ((measurable_gaussianStepDensity d h).comp measurable_snd)).sub
      (hmean_meas.comp hxi'))).indicator (((measurableSet_singleton true).preimage
      (measurable_fst.snd.snd : Measurable (fun q : Q ↦ q.1.2.2))).inter (measurableSet_le
      (((measurable_pi_apply j₂).comp hw').sub ((measurable_pi_apply i).comp hw')).norm
      measurable_const))
    exact ((continuous_inner (𝕜 := ℝ)).measurable.comp
      (measurable_fst.fst.prodMk hg2)).stronglyMeasurable
  have hg_eq : ∀ ω, g (B ω, ξ k j₂ ω) = ⟪T1 ω, T2 ω⟫ := fun ω ↦ by
    rw [hT2_eq]; dsimp only [g, g2, Q_set, B, coeff]; congr 1
    by_cases hω : ω ∈ S <;> by_cases hdw : ‖w ω j₂ - w ω i‖ ≤ R2 <;> simp [hω, hdw]
  have hm1_le : pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j₁) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) :=
    sup_le (hNoise.pastPlusSigma_le k i) (hNoise.measurable_xi k j₁).comap_le
  have hcond := condExp_comp_prodMk_ae_eq_integral_of_indep hm1_le hB (hNoise.measurable_xi k j₂)
    (hNoise.indep_xi_pastPlusSigma_pair hij2 h12) hg
    (hint.congr (ae_of_all _ fun ω ↦ (hg_eq ω).symm))
  rw [(hNoise.hasLaw_xi k j₂).map_eq] at hcond
  rw [← integral_congr_ae (ae_of_all _ hg_eq), ← integral_condExp hm1_le, integral_congr_ae hcond]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  change ∫ y, g (B ω, y) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0
  by_cases hc : ω ∈ S ∧ ‖w ω j₂ - w ω i‖ ≤ R2
  · have hy_int : Integrable (fun y ↦ pairCore η c (w ω j₂ + √(2 * h) • y) (xi ω)
        (gaussianStepDensity d h y)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integrable_stdGaussian_pairCore (c := c) hh hM (w ω j₂) (xi ω)
        (hc_meas.comp (measurable_id.prodMk measurable_const)) (hxi_bd ω hc.1)
    have hphi_eq : (fun y ↦ g (B ω, y)) = fun y ↦ (innerSL ℝ (T1 ω)) (coeff (w ω) •
        (pairCore η c (w ω j₂ + √(2 * h) • y) (xi ω) (gaussianStepDensity d h y) -
          mean (xi ω))) := funext fun y ↦ by
      dsimp only [g, g2, Q_set, B, innerSL_apply_apply]
      rw [Set.indicator_of_mem]; simp [hc.1, hc.2]
    calc ∫ y, g (B ω, y) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∫ y, (innerSL ℝ (T1 ω)) (coeff (w ω) • (pairCore η c (w ω j₂ + √(2 * h) • y) (xi ω)
            (gaussianStepDensity d h y) - mean (xi ω)))
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by rw [hphi_eq]
      _ = (innerSL ℝ (T1 ω)) (∫ y, coeff (w ω) • (pairCore η c (w ω j₂ + √(2 * h) • y) (xi ω)
            (gaussianStepDensity d h y) - mean (xi ω))
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := (innerSL ℝ (T1 ω)).integral_comp_comm
          ((hy_int.sub (integrable_const _)).smul (coeff (w ω)))
      _ = 0 := by
          rw [integral_smul, integral_sub hy_int (integrable_const _), integral_const,
            probReal_univ, one_smul, hmean_eq, sub_self, smul_zero, map_zero]
  · have hzero : (fun y ↦ g (B ω, y)) = fun _ ↦ 0 := funext fun y ↦ by
      dsimp only [g, g2, Q_set, B]; rw [Set.indicator_of_notMem]
      · simp
      · rintro ⟨h1, h2⟩; apply hc; refine ⟨?_, h2⟩; by_contra hnot; simp [hnot] at h1
    simp [hzero]

private lemma centeredSum_sq_integral_le_abstract {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {h η R1 R2 Nstar M : ℝ} (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1)
    (hηR2 : η ≤ R2) (hNstar : 0 < Nstar) (hM : 0 ≤ M)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ c q.1 q.2))
    {mean : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hmean_meas : Measurable mean)
    (hmean_eq : ∀ wj xi, ∫ y, pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = mean xi)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (k : ℕ) (i : Fin N)
    (w : Ω → Fin N → EuclideanSpace ℝ (Fin d)) (hw_p : Measurable[pastSigma x0 ξ k] w)
    (S : Set Ω) (hS_m1 : MeasurableSet[pastPlusSigma x0 ξ k i] S)
    (hS_R1 : ∀ ω ∈ S, ‖(w ω i + √(2 * h) • ξ k i ω) - w ω i‖ ≤ R1)
    (hS_N : ∀ ω ∈ S, Nstar ≤ (cEnLMCNeighbors R2 (w ω) i : ℝ))
    (hxi_bd : ∀ ω ∈ S, ∀ xj, ‖xj - (w ω i + √(2 * h) • ξ k i ω)‖ ≤ η →
      |c xj (w ω i + √(2 * h) • ξ k i ω)| ≤ M * ‖xj - (w ω i + √(2 * h) • ξ k i ω)‖)
    {target : Ω → EuclideanSpace ℝ (Fin d)} (htarget_meas : Measurable target)
    (htarget_acc : ∀ ω ∈ S, target ω = (cEnLMCNeighbors R2 (w ω) i : ℝ)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, (if ‖w ω j - w ω i‖ ≤ R2 then
        pairCore η c (w ω j + √(2 * h) • ξ k j ω) (w ω i + √(2 * h) • ξ k i ω)
          (gaussianStepDensity d h (ξ k j ω)) -
          mean (w ω i + √(2 * h) • ξ k i ω) else 0))
    (htarget_not_acc : ∀ ω, ω ∉ S → target ω = 0) :
    Integrable (fun ω ↦ ‖target ω‖) P ∧ Integrable (fun ω ↦ ‖target ω‖ ^ 2) P ∧
      ∫ ω, ‖target ω‖ ^ 2 ∂P ≤ (R1 ^ d * (d : ℝ) ^ 2 * M ^ 2 / η ^ d) *
        Real.exp (R2 * (R2 + R1) / h) * ∫ ω, (if Nstar ≤ (cEnLMCNeighbors R2 (w ω) i : ℝ)
          then (cEnLMCNeighbors R2 (w ω) i : ℝ)⁻¹ else 0) ∂P := by
  classical
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  let xi : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ w ω i + √(2 * h) • ξ k i ω
  have hm1 := hNoise.pastPlusSigma_le k i
  have hw_m1 := hw_p.mono (pastSigma_le_pastPlusSigma x0 ξ k i) le_rfl
  have hxi_m1 : Measurable[pastPlusSigma x0 ξ k i] xi :=
    ((measurable_pi_apply i).comp hw_m1).add
      ((measurable_xi_pastPlusSigma x0 ξ k i).const_smul √(2 * h))
  let coeff : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun w' ↦ (cEnLMCNeighbors R2 w' i : ℝ)⁻¹
  have hcoeff_meas : Measurable coeff :=
    (measurable_from_top.comp (measurable_cEnLMCNeighbors R2 i)).inv
  let T : Fin N → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦
    ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator (fun ω' ↦ coeff (w ω') •
      (pairCore η c (w ω' j + √(2 * h) • ξ k j ω') (xi ω')
        (gaussianStepDensity d h (ξ k j ω')) - mean (xi ω'))) ω
  have htarget_eq : ∀ ω, target ω = ∑ j ∈ Finset.univ.erase i, T j ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [htarget_acc ω hω, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [T, coeff, xi, Set.indicator_apply, Set.mem_ofPred_eq, hω, true_and]
      split_ifs <;> simp
    · rw [htarget_not_acc ω hω, Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
        (fun (h' : ω ∈ S ∧ ‖w ω j - w ω i‖ ≤ R2) ↦ hω h'.1) _]
  let C_pair : ℝ := alphaConst d η * M *
    ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp ((η + R1 + R2) ^ 2 / (2 * h)))
  let C_mean : ℝ :=
    alphaConst d η * M * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal
  let C_T : ℝ := C_pair + C_mean
  have hC_T_nn : 0 ≤ C_T := add_nonneg
    (mul_nonneg (mul_nonneg (alphaConst_nonneg d η) hM) (by positivity))
    (mul_nonneg (mul_nonneg (alphaConst_nonneg d η) hM) ENNReal.toReal_nonneg)
  have hT_bd : ∀ j ω, ‖T j ω‖ ≤ C_T := fun j ω ↦ by
    by_cases hc : ω ∈ S ∧ ‖w ω j - w ω i‖ ≤ R2
    · dsimp only [T, coeff]; rw [Set.indicator_of_mem hc, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      have h1 := norm_pairCore_le_const_of_ball hh hM (ξ k j ω)
        (hS_R1 ω hc.1) hc.2 (hxi_bd ω hc.1 _)
      have h2 : ‖mean (xi ω)‖ ≤ C_mean := by
        rw [← hmean_eq (w ω j) (xi ω)]
        exact (norm_integral_le_integral_norm _).trans (integral_stdGaussian_norm_pairCore_le
          (c := c) hh hM (w ω j) (xi ω) (hc_meas.comp (measurable_id.prodMk measurable_const))
          (hxi_bd ω hc.1))
      exact (mul_le_mul (cEnLMCNeighbors_inv_le_one R2 (w ω) i)
        ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · dsimp only [T]; rw [Set.indicator_of_notMem hc, norm_zero]; exact hC_T_nn
  have hT_meas_m1 : ∀ j,
      Measurable[pastPlusSigma x0 ξ k i ⊔ MeasurableSpace.comap (ξ k j) inferInstance] (T j) :=
    fun j ↦ measurable_pairTerm_on (mα := pastPlusSigma x0 ξ k i ⊔
        MeasurableSpace.comap (ξ k j) inferInstance) η R2 h hc_meas hmean_meas
      ((@le_sup_left (MeasurableSpace Ω) _ (pastPlusSigma x0 ξ k i) _) S hS_m1)
      (hw_m1.mono le_sup_left le_rfl) (hxi_m1.mono le_sup_left le_rfl)
      ((measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl) hcoeff_meas i j
  have hT_meas : ∀ j, Measurable (T j) := fun j ↦
    (hT_meas_m1 j).mono (sup_le hm1 (hNoise.measurable_xi k j).comap_le) le_rfl
  have hcross_int : ∀ j₁ j₂, Integrable (fun ω ↦ ⟪T j₁ ω, T j₂ ω⟫) P := fun j₁ j₂ ↦
    Integrable.of_bound ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hT_meas j₁).prodMk (hT_meas j₂))).aestronglyMeasurable (C_T * C_T)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hT_bd j₁ ω) (hT_bd j₂ ω) (norm_nonneg _) hC_T_nn))
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
  have htarget_le : ∀ ω, ‖target ω‖ ≤ N * C_T := fun ω ↦ by
    rw [htarget_eq]; exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C_T fun j _ ↦
      hT_bd j ω).trans (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hC_T_nn))
  have htarget_int : Integrable (fun ω ↦ ‖target ω‖) P := Integrable.of_bound
    htarget_meas.norm.aestronglyMeasurable (N * C_T)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact htarget_le ω)
  have htarget2_int : Integrable (fun ω ↦ ‖target ω‖ ^ 2) P := Integrable.of_bound
    (htarget_meas.norm.pow_const 2).aestronglyMeasurable ((N * C_T) ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (htarget_le ω) 2)
  have hL2_sum : ∫ ω, ‖target ω‖ ^ 2 ∂P = ∑ j ∈ Finset.univ.erase i, ∫ ω, ‖T j ω‖ ^ 2 ∂P := by
    have hsq_eq : (fun ω ↦ ‖target ω‖ ^ 2) = fun ω ↦
        ∑ j₁ ∈ Finset.univ.erase i, ∑ j₂ ∈ Finset.univ.erase i, ⟪T j₁ ω, T j₂ ω⟫ :=
      funext fun ω ↦ by
        rw [htarget_eq, ← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
    rw [hsq_eq, integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hcross_int j₁ j₂]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [integral_finsetSum _ fun j₂ _ ↦ hcross_int j₁ j₂,
      Finset.sum_eq_single j₁ (fun j₂ hj₂ hne ↦ centeredTerm_cross_integral_zero hh hM hc_meas
        hmean_meas hmean_eq hNoise k (Finset.mem_erase.mp hj₂).1 hne.symm hS_m1 hw_m1 hxi_m1
        hxi_bd (hT_meas_m1 j₁) (fun _ ↦ rfl) (hcross_int j₁ j₂)) (fun hnot ↦ absurd hj₁ hnot)]
    change ∫ ω, ⟪T j₁ ω, T j₁ ω⟫ ∂P = ∫ ω, ‖T j₁ ω‖ ^ 2 ∂P; simp_rw [real_inner_self_eq_norm_sq]
  let coeff2 : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun w' ↦ (coeff w') ^ 2
  have hcoeff2_meas : Measurable coeff2 := hcoeff_meas.pow_const 2
  let core2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun xj xi' pj ↦ ‖pairCore η c xj xi' pj - mean xi'‖ ^ 2
  have hcore2_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      core2 q.1 q.2.1 q.2.2) := ((measurable_pairCore hc_meas measurable_fst measurable_snd.fst
    measurable_snd.snd).sub (hmean_meas.comp measurable_snd.fst)).norm.pow_const 2
  let C_V : ℝ := (alphaConst d η * M) ^ 2 * (volume (Metric.closedBall
    (0 : EuclideanSpace ℝ (Fin d)) η)).toReal * Real.exp (R2 * (R2 + R1) / h)
  have hC_V_nn : 0 ≤ C_V := mul_nonneg
    (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) (by positivity)
  let bound2 : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w' xi' ↦ C_V * ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (‖xi' - w' i‖ ^ 2 / (4 * h)))
  let C_b2 : ℝ := C_V * ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (R1 ^ 2 / (4 * h)))
  have hC_b2_nn : 0 ≤ C_b2 := mul_nonneg hC_V_nn (by positivity)
  have hrhs_sq_int : ∀ j : Fin N, Integrable (fun ω ↦
      ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
        (fun ω' ↦ coeff2 (w ω') * bound2 (w ω') (xi ω')) ω) P := fun j ↦ Integrable.of_bound
    (((hcoeff2_meas.comp (hw_m1.mono hm1 le_rfl)).mul (measurable_const.mul (measurable_const.mul
      ((((hxi_m1.mono hm1 le_rfl).sub ((measurable_pi_apply i).comp
        (hw_m1.mono hm1 le_rfl))).norm.pow_const 2).div_const (4 * h)).exp))).indicator
      ((hm1 S hS_m1).inter (measurableSet_le (((measurable_pi_apply j).comp
        (hw_m1.mono hm1 le_rfl)).sub ((measurable_pi_apply i).comp (hw_m1.mono hm1 le_rfl))).norm
        measurable_const))).aestronglyMeasurable C_b2 (ae_of_all _ fun ω ↦ by
      by_cases hc : ω ∈ S ∧ ‖w ω j - w ω i‖ ≤ R2
      · rw [Set.indicator_of_mem hc, Real.norm_of_nonneg
          (mul_nonneg (sq_nonneg _) (mul_nonneg hC_V_nn (by positivity)))]
        have hbd : bound2 (w ω) (xi ω) ≤ C_b2 := by
          dsimp only [bound2, C_b2]; gcongr; exact hS_R1 ω hc.1
        exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans (mul_le_of_le_one_left hC_b2_nn
          (pow_le_one₀ (inv_nonneg.2 (Nat.cast_nonneg _)) (cEnLMCNeighbors_inv_le_one R2 (w ω) i)))
      · rw [Set.indicator_of_notMem hc, norm_zero]; exact hC_b2_nn)
  have hdiag_int : ∀ j : Fin N, Integrable (fun ω ↦
      ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
      (fun ω' ↦ coeff2 (w ω') * core2 (w ω' j + √(2 * h) • ξ k j ω') (xi ω')
        (gaussianStepDensity d h (ξ k j ω'))) ω) P := fun j ↦
    integrable_indicator_inv_neighbors_of_bound R2 h i j (hm1 S hS_m1) (hw_m1.mono hm1 le_rfl)
      (hxi_m1.mono hm1 le_rfl) (hNoise.measurable_xi k j) hcoeff2_meas hcore2_meas (C := C_T ^ 2)
      (sq_nonneg C_T) fun ω hω hdw ↦ by
        have hT_eq : coeff (w ω) • (pairCore η c (w ω j + √(2 * h) • ξ k j ω) (xi ω)
            (gaussianStepDensity d h (ξ k j ω)) - mean (xi ω)) = T j ω := by
          dsimp only [T]; rw [Set.indicator_of_mem (And.intro hω hdw)]
        rw [show coeff2 (w ω) * core2 (w ω j + √(2 * h) • ξ k j ω) (xi ω)
              (gaussianStepDensity d h (ξ k j ω)) = ‖T j ω‖ ^ 2 by
            rw [← hT_eq, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow],
          Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hT_bd j ω) 2
  have hdiag_eq : ∀ j ω, ‖T j ω‖ ^ 2 = ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
      (fun ω' ↦ coeff2 (w ω') * core2 (w ω' j + √(2 * h) • ξ k j ω') (xi ω')
        (gaussianStepDensity d h (ξ k j ω'))) ω := fun j ω ↦ by
    by_cases hc : ω ∈ S ∧ ‖w ω j - w ω i‖ ≤ R2
    · rw [Set.indicator_of_mem hc]; dsimp only [T, coeff2, core2, coeff]
      rw [Set.indicator_of_mem hc, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow]
    · rw [Set.indicator_of_notMem hc]; dsimp only [T]
      rw [Set.indicator_of_notMem hc, norm_zero, sq, mul_zero]
  let g_i : (Fin N → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    C_V * (if Nstar ≤ (cEnLMCNeighbors R2 q.1 i : ℝ) then (cEnLMCNeighbors R2 q.1 i : ℝ)⁻¹ else 0) *
      (if ‖(q.1 i + √(2 * h) • q.2) - q.1 i‖ ≤ R1 then (gaussianStepDensity d h q.2)⁻¹ else 0)
  have hg_i_meas : StronglyMeasurable g_i := by
    have hN' : Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        (cEnLMCNeighbors R2 q.1 i : ℝ)) :=
      (measurable_from_top.comp (measurable_cEnLMCNeighbors R2 i)).comp measurable_fst
    exact ((measurable_const.mul (Measurable.ite (measurableSet_le measurable_const hN')
      (measurable_inv.comp hN') measurable_const)).mul (Measurable.ite (measurableSet_le
        ((((measurable_pi_apply i).comp measurable_fst).add
          (measurable_snd.const_smul √(2 * h))).sub
          ((measurable_pi_apply i).comp measurable_fst)).norm measurable_const)
        ((measurable_gaussianStepDensity d h).inv.comp measurable_snd)
        measurable_const)).stronglyMeasurable
  have hg_i_nn : ∀ q, 0 ≤ g_i q := fun q ↦
    mul_nonneg (mul_nonneg hC_V_nn (by split_ifs <;> positivity))
    (by split_ifs <;> [exact inv_nonneg.2 (gaussianStepDensity_pos hh _).le; exact le_rfl])
  have hg_i_int : Integrable (fun ω ↦ g_i (w ω, ξ k i ω)) P := Integrable.of_bound
    (hg_i_meas.measurable.comp ((hw_p.mono (hNoise.pastSigma_le k) le_rfl).prodMk
      (hNoise.measurable_xi k i))).aestronglyMeasurable
    (C_V * Nstar⁻¹ * ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (R1 ^ 2 / (2 * h))))
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hg_i_nn _)]; dsimp only [g_i]
      have hinvN : (if Nstar ≤ (cEnLMCNeighbors R2 (w ω) i : ℝ) then
          (cEnLMCNeighbors R2 (w ω) i : ℝ)⁻¹ else 0) ≤ Nstar⁻¹ := by
        split_ifs with hN; · exact inv_anti₀ hNstar hN
        · exact inv_nonneg.2 hNstar.le
      have hinvG : (if ‖(w ω i + √(2 * h) • ξ k i ω) - w ω i‖ ≤ R1 then
          (gaussianStepDensity d h (ξ k i ω))⁻¹ else 0) ≤
          (4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (R1 ^ 2 / (2 * h)) := by
        split_ifs with hdx
        · simpa only [add_zero] using gaussianStepDensity_inv_le_of_ball (R1 := 0) (R2 := 0)
            (η := R1) (w_i := w ω i) (w_j := w ω i) (x_i := w ω i) hh (ξ k i ω)
            (by simp) (by simp) hdx
        · positivity
      refine mul_le_mul (mul_le_mul_of_nonneg_left hinvN hC_V_nn) hinvG ?_
        (mul_nonneg hC_V_nn (inv_nonneg.2 hNstar.le))
      split_ifs <;> [exact inv_nonneg.2 (gaussianStepDensity_pos hh _).le; exact le_rfl])
  have hsum_le_gi : ∀ ω, (∑ j ∈ Finset.univ.erase i,
      ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
        (fun ω' ↦ coeff2 (w ω') * bound2 (w ω') (xi ω')) ω) ≤ g_i (w ω, ξ k i ω) := fun ω ↦ by
    by_cases hω : ω ∈ S
    · have hN := hS_N ω hω
      have hsum_ind : ∑ j ∈ Finset.univ.erase i,
            ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
              (fun ω' ↦ coeff2 (w ω') * bound2 (w ω') (xi ω')) ω =
          (cEnLMCNeighbors R2 (w ω) i : ℝ)⁻¹ * bound2 (w ω) (xi ω) := by
        simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, hω, true_and]
        rw [show (∑ j ∈ Finset.univ.erase i, if ‖w ω j - w ω i‖ ≤ R2 then
              coeff2 (w ω) * bound2 (w ω) (xi ω) else 0) =
            (∑ j ∈ Finset.univ.erase i, if ‖w ω j - w ω i‖ ≤ R2 then (1 : ℝ) else 0) *
              (coeff2 (w ω) * bound2 (w ω) (xi ω)) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring,
          sum_neighbors_ind]
        dsimp only [coeff2, coeff]; field_simp [(hNstar.trans_le hN).ne']
      rw [hsum_ind]; dsimp only [bound2, g_i]
      rw [ite_eq_left hN, ite_eq_left (hS_R1 ω hω), gaussianStepDensity_inv_eq hh (w ω i) (ξ k i ω)]
      exact le_of_eq (by ring)
    · rw [Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
        (fun (h' : ω ∈ S ∧ ‖w ω j - w ω i‖ ≤ R2) ↦ hω h'.1) _]
      exact hg_i_nn _
  refine ⟨htarget_int, htarget2_int, ?_⟩
  calc ∫ ω, ‖target ω‖ ^ 2 ∂P = ∑ j ∈ Finset.univ.erase i, ∫ ω, ‖T j ω‖ ^ 2 ∂P := hL2_sum
    _ = ∑ j ∈ Finset.univ.erase i, ∫ ω, ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
          (fun ω' ↦ coeff2 (w ω') * core2 (w ω' j + √(2 * h) • ξ k j ω') (xi ω')
            (gaussianStepDensity d h (ξ k j ω'))) ω ∂P :=
        Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (ae_of_all _ (hdiag_eq j))
    _ ≤ ∑ j ∈ Finset.univ.erase i, ∫ ω, ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
          (fun ω' ↦ coeff2 (w ω') * bound2 (w ω') (xi ω')) ω ∂P :=
        Finset.sum_le_sum fun j hj ↦ integral_pastPlusSigma_pair_le hNoise k
          (Finset.mem_erase.mp hj).1 hw_m1 hxi_m1 hS_m1 hcoeff2_meas (fun _ ↦ sq_nonneg _)
          hcore2_meas R2 h bound2 (fun ω hω hdw ↦ core2_integral_stdGaussian_le hh hηR2 hM hc_meas
            hmean_eq (hS_R1 ω hω) hdw (hxi_bd ω hω)) (fun _ _ _ ↦ sq_nonneg _)
          (hdiag_int j) (hrhs_sq_int j)
    _ = ∫ ω, ∑ j ∈ Finset.univ.erase i, ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
          (fun ω' ↦ coeff2 (w ω') * bound2 (w ω') (xi ω')) ω ∂P :=
        (integral_finsetSum _ fun j _ ↦ hrhs_sq_int j).symm
    _ ≤ ∫ ω, g_i (w ω, ξ k i ω) ∂P :=
        integral_mono (integrable_finsetSum _ fun j _ ↦ hrhs_sq_int j) hg_i_int hsum_le_gi
    _ = ∫ ω, ∫ y, g_i (w ω, y) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P :=
        integral_comp_pastSigma hNoise hw_p hg_i_meas hg_i_int
    _ = ∫ ω, (C_V * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R1)).toReal) *
          (if Nstar ≤ (cEnLMCNeighbors R2 (w ω) i : ℝ) then
            (cEnLMCNeighbors R2 (w ω) i : ℝ)⁻¹ else 0) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [g_i]
        let αω : ℝ := C_V * (if Nstar ≤ (cEnLMCNeighbors R2 (w ω) i : ℝ) then
          (cEnLMCNeighbors R2 (w ω) i : ℝ)⁻¹ else 0)
        change ∫ y, αω * _ ∂_ = _
        rw [integral_const_mul, integral_inv_gaussianStepDensity_closedBall R1 hh (w ω i) (w ω i)]
        dsimp only [αω]; ring
    _ = (R1 ^ d * (d : ℝ) ^ 2 * M ^ 2 / η ^ d) * Real.exp (R2 * (R2 + R1) / h) *
          ∫ ω, (if Nstar ≤ (cEnLMCNeighbors R2 (w ω) i : ℝ)
            then (cEnLMCNeighbors R2 (w ω) i : ℝ)⁻¹ else 0) ∂P := by
        rw [integral_const_mul]; congr 1; dsimp only [C_V]
        have hvol := alphaConst_sq_mul_volumes hd hη hR1
        calc (alphaConst d η * M) ^ 2 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
              η)).toReal * Real.exp (R2 * (R2 + R1) / h) *
              (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R1)).toReal
            = ((alphaConst d η) ^ 2 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
                R1)).toReal * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal)
                * M ^ 2 * Real.exp (R2 * (R2 + R1) / h) := by ring
          _ = _ := by rw [hvol]; ring

theorem cEnLMC_ensembleError_integrable_and_sq_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2) (hMf : fStar ≤ Mf)
    (hNstar : 0 < Nstar) (hL : 0 < L) (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f)) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    Integrable (fun ω ↦ ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
        (fun k j ↦ ξ k j ω) m i - gradient f (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)‖) P ∧
      Integrable (fun ω ↦ ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
        (fun k j ↦ ξ k j ω) m i - gradient f (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)‖ ^ 2) P ∧
      ∫ ω, ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          gradient f (cEnLMCPos f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)‖ ^ 2 ∂P ≤
        (2 * R1 ^ d * (d : ℝ) ^ 2 * L * (Mf - fStar) / η ^ d) * Real.exp (R2 * (R2 + R1) / h) *
          ∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
            then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hf_m := hf_diff.continuous.measurable; have hgf_m := hf_lip.continuous.measurable
  have hc_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪gradient f q.2, q.1 - q.2⟫) := (continuous_inner (𝕜 := ℝ)).measurable.comp
    ((hgf_m.comp measurable_snd).prodMk (measurable_fst.sub measurable_snd))
  have ht_m : Measurable (fun ω ↦ cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
      (fun r j ↦ ξ r j ω) (k + 1) i - gradient f (cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i)) :=
    ((measurable_pi_apply i).comp (measurable_cEnLMCExactForceAt hf_m hgf_m h η R1 R2 Mf Nstar
      hNoise.measurable_x0 hNoise.measurable_xi (k + 1))).sub
        (hgf_m.comp ((measurable_pi_apply i).comp
        (measurable_cEnLMCPos hf_m hgf_m h η R1 R2 Mf Nstar hNoise.measurable_x0
          hNoise.measurable_xi (k + 1))))
  let w := fun ω ↦ cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1)
  let S : Set Ω :=
    {ω | cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i}
  have hres := centeredSum_sq_integral_le_abstract hd hh hη hR1 hηR2 hNstar
    (M := √(2 * L * (Mf - fStar))) (Real.sqrt_nonneg _) hc_m hgf_m
    (fun wj xi ↦ integral_stdGaussian_exactPair_eq hd hh hη wj xi) hNoise k i w
    (measurable_cEnLMCDrift_succ_pastSigma hf_m hgf_m h η R1 R2 Mf Nstar x0 ξ k) S
    (cEnLMCAcceptAt_succ_pastPlusSigma_measurableSet hf_m hgf_m h η R1 R2 Mf Nstar x0 ξ k i)
    (fun ω hω ↦ by simpa only [w, cEnLMCPos_succ_eq] using (acceptAt_succ_props hω).1)
    (fun ω hω ↦ (acceptAt_succ_props hω).2.2)
    (fun ω hω xj _ ↦ by
      have hle : f (w ω i + √(2 * h) • ξ k i ω) ≤ Mf := by
        simpa only [w, cEnLMCPos_succ_eq] using (acceptAt_succ_props hω).2.1
      have hg2 : ‖gradient f (w ω i + √(2 * h) • ξ k i ω)‖ ^ 2 ≤ 2 * L * (Mf - fStar) :=
        (norm_gradient_sq_le_two_mul_sub hL hf_diff hf_lip hf_min _).trans (by gcongr)
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hg2) (norm_nonneg _))) ht_m
    (fun ω hacc ↦ by
      rw [cEnLMCExactForceAt_succ]
      have hacc' := (cEnLMCAcceptAt_succ _ _ _ _ _ _ _ _ _ _ _).mp hacc
      rw [cEnLMCExactForce_of_accept hacc']
      conv_lhs =>
        rhs
        rw [← inv_neighbors_smul_sum_const hNstar (acceptAt_succ_props hacc).2.2 (gradient f
          (cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i))]
      rw [← smul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cEnLMCExactPair_eq_ite_core]
      simp only [w, ← cEnLMCPos_succ_eq, cEnLMCDens_succ]; split_ifs <;> simp)
    (fun ω hacc ↦ by
      rw [cEnLMCExactForceAt_succ, cEnLMCExactForce_of_not_accept
        (mt (cEnLMCAcceptAt_succ _ _ _ _ _ _ _ _ _ _ _).mpr hacc), sub_self])
  refine ⟨hres.1, hres.2.1, hres.2.2.trans_eq ?_⟩
  simp only [w, cEnLMCNeighborsAt_succ,
    Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hL.le) (sub_nonneg.2 hMf))]; ring_nf

/-- Neighbor-refined ensemble gradient variance bound (`eqn:conerror2` refined). -/
theorem cEnLMC_ensembleError_sq_integral_le_inv_neighbors {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η R1 R2 Mf fStar Nstar L : ℝ} (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1)
    (hηR2 : η ≤ R2) (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    ∫ ω, ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          gradient f (cEnLMCPos f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)‖ ^ 2 ∂P ≤
        (2 * R1 ^ d * (d : ℝ) ^ 2 * L * (Mf - fStar) / η ^ d) * Real.exp (R2 * (R2 + R1) / h) *
          ∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
            then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P :=
  (cEnLMC_ensembleError_integrable_and_sq_le hd hh hη hR1 hηR2 hMf hNstar hL hf_diff hf_lip
    hf_min hNoise hm i).2.2

theorem cEnLMC_discFluct_integrable_and_sq_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2) (hNstar : 0 < Nstar)
    {hL : 0 ≤ L} (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    Integrable (fun ω ↦ ‖(cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
        (fun k j ↦ ξ k j ω) m i - cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
          (fun k j ↦ ξ k j ω) m i) - cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω‖) P ∧
      Integrable (fun ω ↦ ‖(cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
        (fun k j ↦ ξ k j ω) m i - cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
          (fun k j ↦ ξ k j ω) m i) - cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω‖ ^ 2) P ∧
      ∫ ω, ‖(cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) -
          cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω‖ ^ 2 ∂P ≤
        (R1 ^ d * (d : ℝ) ^ 2 * L ^ 2 * η ^ 2 / η ^ d) * Real.exp (R2 * (R2 + R1) / h) *
          ∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
            then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hf_m := hf_diff.continuous.measurable; have hgf_m := hf_lip.continuous.measurable
  have hc_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪gradient f q.2, q.1 - q.2⟫ - (f q.1 - f q.2)) :=
    ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hgf_m.comp measurable_snd).prodMk (measurable_fst.sub measurable_snd))).sub
      ((hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd))
  have ht_m : Measurable (fun ω ↦ (cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
      (fun r j ↦ ξ r j ω) (k + 1) i - cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
        (fun r j ↦ ξ r j ω) (k + 1) i) - cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ (k + 1) i ω) :=
    (((measurable_pi_apply i).comp (measurable_cEnLMCExactForceAt hf_m hgf_m h η R1 R2 Mf Nstar
      hNoise.measurable_x0 hNoise.measurable_xi (k + 1))).sub ((measurable_pi_apply i).comp
        (measurable_cEnLMCForceAt hf_m hgf_m h η R1 R2 Mf Nstar hNoise.measurable_x0
          hNoise.measurable_xi (k + 1)))).sub (measurable_cEnLMCDiscBias hf_m hgf_m
            h η R1 R2 Mf Nstar hNoise.measurable_x0 hNoise.measurable_xi (k + 1) i)
  let w := fun ω ↦ cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1)
  let S : Set Ω :=
    {ω | cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i}
  have hres := centeredSum_sq_integral_le_abstract hd hh hη hR1 hηR2 hNstar
    (M := L * η) (mul_nonneg hL hη.le) hc_m (measurable_finiteDiffBiasVec hf_m hgf_m η)
    (fun wj xi ↦ integral_stdGaussian_exactSubForce_eq hh hf_m wj xi) hNoise k i w
    (measurable_cEnLMCDrift_succ_pastSigma hf_m hgf_m h η R1 R2 Mf Nstar x0 ξ k) S
    (cEnLMCAcceptAt_succ_pastPlusSigma_measurableSet hf_m hgf_m h η R1 R2 Mf Nstar x0 ξ k i)
    (fun ω hω ↦ by simpa only [w, cEnLMCPos_succ_eq] using (acceptAt_succ_props hω).1)
    (fun ω hω ↦ (acceptAt_succ_props hω).2.2)
    (fun ω _ xj hdx ↦ (abs_inner_sub_diff_le hL hf_diff hf_lip hdx).trans
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hL hη.le]) (norm_nonneg _))) ht_m
    (fun ω hacc ↦ by
      rw [cEnLMCExactForceAt_succ, cEnLMCForceAt_succ]
      have hacc' := (cEnLMCAcceptAt_succ _ _ _ _ _ _ _ _ _ _ _).mp hacc
      rw [cEnLMCExactForce_of_accept hacc', cEnLMCForce_of_accept hacc', ← smul_sub,
        ← Finset.sum_sub_distrib]
      conv_lhs =>
        rhs
        rw [← inv_neighbors_smul_sum_const hNstar (acceptAt_succ_props hacc).2.2
          (cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ (k + 1) i ω)]
      rw [← smul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cEnLMCExactPair_sub_forcePair_eq_ite_core, cEnLMCDiscBias_of_accept hacc]
      simp only [w, ← cEnLMCPos_succ_eq, cEnLMCDens_succ]
      split_ifs <;> simp [finiteDiffBiasVec_def])
    (fun ω hacc ↦ by
      rw [cEnLMCExactForceAt_succ, cEnLMCForceAt_succ]
      have hacc' := mt (cEnLMCAcceptAt_succ _ _ _ _ _ _ _ _ _ _ _).mpr hacc
      rw [cEnLMCExactForce_of_not_accept hacc', cEnLMCForce_of_not_accept hacc',
        cEnLMCDiscBias_of_not_accept hacc, sub_self, sub_zero])
  refine ⟨hres.1, hres.2.1, hres.2.2.trans_eq ?_⟩; simp only [w, cEnLMCNeighborsAt_succ]; ring_nf

/-- Centered discretization fluctuation variance bound (`L^2` bound on `(G^m_i - F^m_i) - bias`). -/
theorem cEnLMC_discFluct_sq_integral_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2) (hNstar : 0 < Nstar)
    {hL : 0 ≤ L} (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    ∫ ω, ‖(cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) -
          cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω‖ ^ 2 ∂P ≤
        (R1 ^ d * (d : ℝ) ^ 2 * L ^ 2 * η ^ 2 / η ^ d) * Real.exp (R2 * (R2 + R1) / h) *
          ∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
            then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P :=
  (cEnLMC_discFluct_integrable_and_sq_le hd hh hη hR1 hηR2 hNstar hf_diff hf_lip hNoise hm i).2.2

end

end Papers.arxiv_2102_04279
