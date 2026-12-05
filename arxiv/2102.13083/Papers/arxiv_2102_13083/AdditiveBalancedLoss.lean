module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2102_13083.Defs
public import Papers.arxiv_2102_13083.KieferMinimax
public import Papers.arxiv_2102_13083.Minimax
public import Papers.arxiv_2102_13083.ShrinkageMoments

import TauCeti.Probability.Density

/-!
# Dominance and Minimaxity of Baranchik Estimators under Additive Balanced Loss

This module formalizes Section 2 of Hobbad, Marchand, and Ouassou (`arXiv:2102.13083`), proving
Lemma 2.1 (``), Theorem 2.1 (``), the three equivalent
representations of the Baranchik shrinkage cutoff (``, ``,
``), and minimaxity of dominating Baranchik estimators for unimodal spherically
symmetric models.

## Main declarations

- `Papers.arxiv_2102_13083.additiveTiltingNormConst`,
  `Papers.arxiv_2102_13083.additiveTiltedDensity`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_additiveTiltedDensity`: tilted spherical
  model
  $f^*(t) = \rho'(t) f(t) / K$ with $K = \mathbb{E}_0[\rho'(\|X\|^2)]$.
- `Papers.arxiv_2102_13083.integral_rho_radialShrinkageKernel_le_tilted`: Lemma 2.1
  (``).
- `Papers.arxiv_2102_13083.additiveCutoff₁`, `Papers.arxiv_2102_13083.additiveCutoff₂`,
  `Papers.arxiv_2102_13083.additiveMomentIntegral`, `Papers.arxiv_2102_13083.additiveCutoff₄`,
  `Papers.arxiv_2102_13083.additiveCutoff₁_eq_additiveCutoff₂`,
  `Papers.arxiv_2102_13083.additiveCutoff₂_eq_additiveCutoff₄`,
  `Papers.arxiv_2102_13083.additiveCutoff₁_zero_weight`,
  `Papers.arxiv_2102_13083.additiveCutoff₁_const_mul`,
  `Papers.arxiv_2102_13083.additiveCutoff₂_const_mul`: equivalent cutoff formulas
  (``, ``, ``), $\omega = 0$ specialization, and
  positive scale invariance.
- `Papers.arxiv_2102_13083.baranchikEstimator_mem_additiveBalancedIntegrable`,
  `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_baranchik_id`,
  `Papers.arxiv_2102_13083.weaklyDominatesUnder_additiveBalancedRisk_baranchik_id`,
  `Papers.arxiv_2102_13083.isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitoneOn_Ioi`,
  `Papers.arxiv_2102_13083.isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitone`,
  `iSup_additiveBalancedKernelRisk_baranchik_le_of_antitoneOn_Ioi`,
  `iSup_additiveBalancedKernelRisk_baranchik_le_of_antitone`:
  Theorem 2.1 (``) and deterministic/Markov-kernel minimaxity.

## Source correspondence

- `manuscrit.tex`: Section 2.1 Lemma 2.1 (``),
  Section 2.2 Theorem 2.1 (``, ``, ``),
  Section 2.3 ($\omega = 0$ specialization) and Section 2.3.1 (scale invariance and
  ``).

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### 1. Tilted Spherical Model $f^*$ and Lemma 2.1 -/

section TiltedModel

/-- Normalizing constant $K = \mathbb{E}_0[\rho'(\|X\|^2)]$ for the tilted density $f^*$ under
additive loss $\rho$ satisfying **C1** (using the Borel-measurable restriction of `deriv ρ` to
`(0, ∞)`). -/
def additiveTiltingNormConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f ρ : ℝ → ℝ) : ℝ :=
  ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveTiltingNormConst`. -/
lemma additiveTiltingNormConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f ρ : ℝ → ℝ) :
    additiveTiltingNormConst E f ρ =
      ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2)
        ∂sphericalLocationMeasure f (0 : E) := rfl

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `Nontrivial E`, `additiveTiltingNormConst E f ρ` coincides with the full integral of
`deriv ρ (‖x‖ ^ 2)` under `sphericalLocationMeasure f 0`. -/
theorem additiveTiltingNormConst_eq_integral_deriv [Nontrivial E] (f ρ : ℝ → ℝ) :
    additiveTiltingNormConst E f ρ =
      ∫ x : E, deriv ρ (‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E) := by
  rw [additiveTiltingNormConst_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
  rw [Set.indicator_of_mem (sq_pos_of_pos (norm_pos_iff.mpr hx))]

/-- Tilted radial density $f^*(t) = \rho'(t) f(t) / K$ on `(0, ∞)` and `0` on `(-∞, 0]`. -/
def additiveTiltedDensity (f ρ : ℝ → ℝ) (K t : ℝ) : ℝ :=
  ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) t * f t) / K

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveTiltedDensity`. -/
lemma additiveTiltedDensity_def (f ρ : ℝ → ℝ) (K t : ℝ) :
    additiveTiltedDensity f ρ K t = ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) t * f t) / K := rfl

@[simp, grind =] lemma additiveTiltedDensity_of_pos (f ρ : ℝ → ℝ) (K : ℝ) {t : ℝ} (ht : 0 < t) :
    additiveTiltedDensity f ρ K t = deriv ρ t * f t / K := by
  rw [additiveTiltedDensity_def, Set.indicator_of_mem ht]

@[simp, grind =] lemma additiveTiltedDensity_of_nonpos (f ρ : ℝ → ℝ) (K : ℝ) {t : ℝ} (ht : t ≤ 0) :
    additiveTiltedDensity f ρ K t = 0 := by
  rw [additiveTiltedDensity_def, Set.indicator_of_notMem (not_lt.mpr ht), zero_mul, zero_div]

theorem integrable_indicator_deriv_sphericalLocationMeasure
    {f ρ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) (θ : E) :
    Integrable (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2))
      (sphericalLocationMeasure f θ) := by
  have : IsProbabilityMeasure (sphericalLocationMeasure f θ) :=
    isProbabilityMeasure_sphericalLocationMeasure hf θ
  refine Integrable.of_mem_Icc 0 (derivWithin ρ (Set.Ici 0) 0)
    ((hρ.measurable_deriv_Ioi.comp (by fun_prop)).aemeasurable) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : ‖x - θ‖ ^ 2 ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hx]
    exact ⟨(hρ.deriv_pos _ hx).le, hρ.deriv_le_derivWithin_zero hx⟩
  · rw [Set.indicator_of_notMem hx]
    exact ⟨le_rfl, hρ.derivWithin_zero_pos.le⟩

theorem additiveTiltingNormConst_pos [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) :
    0 < additiveTiltingNormConst E f ρ := by
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  rw [additiveTiltingNormConst_def]
  have hint : Integrable (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2))
      (sphericalLocationMeasure f (0 : E)) := by
    simpa only [sub_zero] using integrable_indicator_deriv_sphericalLocationMeasure hf hρ (0 : E)
  have hnn : (fun _ : E ↦ (0 : ℝ)) ≤ᵐ[sphericalLocationMeasure f (0 : E)]
      fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) := by
    refine ae_of_all _ fun x ↦ ?_
    dsimp only
    by_cases hx : ‖x‖ ^ 2 ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx]; exact (hρ.deriv_pos _ hx).le
    · rw [Set.indicator_of_notMem hx]
  refine (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr ?_
  have hae_pos : ∀ᵐ x ∂sphericalLocationMeasure f (0 : E),
      x ∈ Function.support (fun y : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖y‖ ^ 2)) := by
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [Function.mem_support, Set.indicator_of_mem hsq]
    exact (hρ.deriv_pos _ hsq).ne'
  have hmeas_one : sphericalLocationMeasure f (0 : E)
      (Function.support (fun y : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖y‖ ^ 2))) = 1 := by
    rw [← measure_univ (μ := sphericalLocationMeasure f (0 : E))]
    exact measure_congr (eventuallyEqSet_univ.mpr hae_pos)
  rw [hmeas_one]; exact zero_lt_one

theorem additiveTiltingNormConst_le_derivWithin_zero {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) :
    additiveTiltingNormConst E f ρ ≤ derivWithin ρ (Set.Ici 0) 0 := by
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  have hint : Integrable (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2))
      (sphericalLocationMeasure f (0 : E)) := by
    simpa only [sub_zero] using integrable_indicator_deriv_sphericalLocationMeasure hf hρ (0 : E)
  calc additiveTiltingNormConst E f ρ
      ≤ ∫ _ : E, derivWithin ρ (Set.Ici 0) 0 ∂sphericalLocationMeasure f (0 : E) := by
        refine integral_mono hint (integrable_const _) fun x ↦ ?_
        by_cases hx : ‖x‖ ^ 2 ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hx]; exact hρ.deriv_le_derivWithin_zero hx
        · rw [Set.indicator_of_notMem hx]; exact hρ.derivWithin_zero_pos.le
    _ = derivWithin ρ (Set.Ici 0) 0 := by rw [integral_const, probReal_univ, one_smul]

/-- The tilted density $f^*(t) = \rho'(t) f(t) / K$ satisfies `IsSphericalLocationDensity`
whenever `Nontrivial E`, `hf : IsSphericalLocationDensity f E`, and `hρ : IsAdditiveLossFn ρ`. -/
theorem isSphericalLocationDensity_additiveTiltedDensity [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) :
    IsSphericalLocationDensity (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) E := by
  set K := additiveTiltingNormConst E f ρ
  have hK : 0 < K := additiveTiltingNormConst_pos hf hρ
  have hm : Measurable (additiveTiltedDensity f ρ K) := by
    change Measurable fun t ↦ ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) t * f t) / K
    exact (hρ.measurable_deriv_Ioi.mul hf.measurable).div_const K
  have hnn : ∀ t ≥ 0, 0 ≤ additiveTiltedDensity f ρ K t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [additiveTiltedDensity_of_nonpos f ρ K le_rfl]
    · rw [additiveTiltedDensity_of_pos f ρ K htpos]
      exact div_nonneg (mul_nonneg (hρ.deriv_pos t htpos).le (hf.nonneg t ht)) hK.le
  refine ⟨hm, hnn, ⟨?_⟩⟩
  rw [sphericalLocationMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [sub_zero]
  have hf_meas : Measurable (fun x : E ↦ f (‖x‖ ^ 2)) := hf.measurable.comp (by fun_prop)
  have hint_deriv : Integrable (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / K)
      (sphericalLocationMeasure f (0 : E)) := by
    simpa only [sub_zero] using
      (integrable_indicator_deriv_sphericalLocationMeasure hf hρ (0 : E)).div_const K
  have hdiv_int : ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / K
      ∂sphericalLocationMeasure f (0 : E) = 1 := by
    rw [integral_div, ← additiveTiltingNormConst_def, div_self hK.ne']
  have hlint_one : (∫⁻ x : E,
      ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / K)
        ∂sphericalLocationMeasure f (0 : E)) = 1 := by
    have hnn_d : ∀ x : E, 0 ≤ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / K := fun x ↦ by
      by_cases hx : ‖x‖ ^ 2 ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]; exact div_nonneg (hρ.deriv_pos _ hx).le hK.le
      · rw [Set.indicator_of_notMem hx, zero_div]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_deriv (ae_of_all _ hnn_d), hdiv_int,
      ENNReal.ofReal_one]
  have hwd : (∫⁻ x : E, ENNReal.ofReal (additiveTiltedDensity f ρ K (‖x‖ ^ 2)) ∂volume) =
      ∫⁻ x : E, ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / K)
        ∂sphericalLocationMeasure f (0 : E) := by
    rw [sphericalLocationMeasure_def]
    simp only [sub_zero]
    have hmul := lintegral_withDensity_eq_lintegral_mul₀' (μ := (volume : Measure E))
      (f := fun x : E ↦ ENNReal.ofReal (f (‖x‖ ^ 2)))
      (g := fun x : E ↦
        ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / K))
      (hf_meas.ennreal_ofReal.aemeasurable)
      (((hρ.measurable_deriv_Ioi.comp (by fun_prop)).div_const K).ennreal_ofReal.aemeasurable)
    rw [hmul]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, additiveTiltedDensity_def]
    have hf0 : 0 ≤ f (‖x‖ ^ 2) := hf.nonneg _ (sq_nonneg _)
    rw [← ENNReal.ofReal_mul hf0, show f (‖x‖ ^ 2) *
        ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / K) =
      ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) * f (‖x‖ ^ 2)) / K by ring]
  rw [hwd, hlint_one]

/-- Integrability transfer from `f` to `f*`. -/
theorem integrable_tilted_of_integrable [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) (θ : E) {φ : E → ℝ}
    (hφm : Measurable φ) (hφ : Integrable φ (sphericalLocationMeasure f θ)) :
    Integrable φ
      (sphericalLocationMeasure (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ))
        θ) := by
  set K := additiveTiltingNormConst E f ρ
  have hK : 0 < K := additiveTiltingNormConst_pos hf hρ
  have hfs := isSphericalLocationDensity_additiveTiltedDensity hf hρ
  have hle : ∀ t > 0, additiveTiltedDensity f ρ K t ≤
      (derivWithin ρ (Set.Ici 0) 0 / K) * f t := fun t ht ↦ by
    rw [additiveTiltedDensity_of_pos f ρ K ht]
    have hmul : deriv ρ t * f t ≤ derivWithin ρ (Set.Ici 0) 0 * f t :=
      mul_le_mul_of_nonneg_right (hρ.deriv_le_derivWithin_zero ht) (hf.nonneg t ht.le)
    calc deriv ρ t * f t / K ≤ derivWithin ρ (Set.Ici 0) 0 * f t / K :=
          div_le_div_of_nonneg_right hmul hK.le
      _ = (derivWithin ρ (Set.Ici 0) 0 / K) * f t := by ring
  exact integrable_of_density_le_mul hf.measurable hf.nonneg hfs.measurable hfs.nonneg
    (div_nonneg hρ.derivWithin_zero_pos.le hK.le) hle θ hφm hφ

/-- Exact expectation identity `∫ x, ((Ioi 0).indicator (deriv ρ) (‖x - θ‖ ^ 2)) * φ x ∂P θ =
K * ∫ y, φ y ∂P* θ`. -/
theorem integral_indicator_deriv_mul_eq_normConst_mul_tilted [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) (θ : E) {φ : E → ℝ}
    (hφ : Integrable φ
      (sphericalLocationMeasure (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) θ)) :
    ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) * φ x
        ∂sphericalLocationMeasure f θ =
      additiveTiltingNormConst E f ρ *
        ∫ y : E, φ y ∂sphericalLocationMeasure
          (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) θ := by
  set K := additiveTiltingNormConst E f ρ
  have hK : 0 < K := additiveTiltingNormConst_pos hf hρ
  set fstar := additiveTiltedDensity f ρ K
  have hfs := isSphericalLocationDensity_additiveTiltedDensity hf hρ
  have hf_meas : Measurable (fun x : E ↦ f (‖x - θ‖ ^ 2)) := hf.measurable.comp (by fun_prop)
  have hf_nn : 0 ≤ᵐ[volume] fun x : E ↦ f (‖x - θ‖ ^ 2) :=
    ae_of_all _ fun _ ↦ hf.nonneg _ (sq_nonneg _)
  have hfs_meas : Measurable (fun x : E ↦ fstar (‖x - θ‖ ^ 2)) := hfs.measurable.comp (by fun_prop)
  have hfs_nn : 0 ≤ᵐ[volume] fun x : E ↦ fstar (‖x - θ‖ ^ 2) :=
    ae_of_all _ fun _ ↦ hfs.nonneg _ (sq_nonneg _)
  have hint_vol : Integrable (fun x : E ↦ fstar (‖x - θ‖ ^ 2) * φ x) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff hfs_meas.aemeasurable hfs_nn).mp hφ
  rw [sphericalLocationMeasure_def, sphericalLocationMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable hf_nn,
    TauCeti.Probability.integral_withDensity_ofReal hfs_meas.aemeasurable hfs_nn,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [fstar, additiveTiltedDensity_def, smul_eq_mul]
  field_simp [hK.ne']

/-- **Lemma 2.1 (``, second inequality)**: in dimension `dim_ℝ E ≥ 4`,
$\mathbb{E}_\theta[s(\|X\|^2)/\|X\|^2] \le \mathbb{E}_\theta[s(\|Y\|^2)/\|Y\|^2]$ under $Y \sim
f^*(\|y - \theta\|^2)$. -/
theorem integral_radialShrinkageKernel_le_tilted (hd : 4 ≤ Module.finrank ℝ E)
    {f ρ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ)
    (hs : IsBaranchikWeight s) (θ : E)
    (hinv_θ : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f θ)) :
    (∫ x : E, radialShrinkageKernel s x ∂sphericalLocationMeasure f θ) ≤
      ∫ y : E, radialShrinkageKernel s y ∂sphericalLocationMeasure
        (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) θ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set K := additiveTiltingNormConst E f ρ
  have hK : 0 < K := additiveTiltingNormConst_pos hf hρ
  set fstar := additiveTiltedDensity f ρ K
  have hfs := isSphericalLocationDensity_additiveTiltedDensity hf hρ
  have : IsProbabilityMeasure (radialMeasure E fstar) := isProbabilityMeasure_radialMeasure hfs
  have hm_ker : Measurable (radialShrinkageKernel s : E → ℝ) :=
    measurable_radialShrinkageKernel hs.continuousOn
  have hker_f : Integrable (radialShrinkageKernel s : E → ℝ) (sphericalLocationMeasure f θ) :=
    integrable_radialShrinkageKernel_of_inv_norm_sq hs hinv_θ
  have hker_fs : Integrable (radialShrinkageKernel s : E → ℝ) (sphericalLocationMeasure fstar θ) :=
    integrable_tilted_of_integrable hf hρ θ hm_ker hker_f
  let H : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : E) 1,
    radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E
  let G : ℝ → ℝ := fun r ↦ K / (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (r ^ 2)
  have hH_anti : AntitoneOn H (Ioi 0) :=
    sphereAverage_radialShrinkageKernel_antitoneOn hd hs.concaveOn
      (fun t ht ↦ ⟨hs.nonneg t ht, hs.le_one t ht⟩) θ
  have hG_mono : MonotoneOn G (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    have hr₁' : 0 < r₁ ^ 2 := sq_pos_of_pos (mem_Ioi.mp hr₁)
    have hr₂' : 0 < r₂ ^ 2 := sq_pos_of_pos (mem_Ioi.mp hr₂)
    dsimp only [G]
    rw [Set.indicator_of_mem hr₁', Set.indicator_of_mem hr₂']
    exact div_le_div_of_nonneg_left hK.le (hρ.deriv_pos _ hr₂')
      (hρ.antitoneOn_deriv hr₁' hr₂' (pow_le_pow_left₀ (mem_Ioi.mp hr₁).le hr₁₂ 2))
  have hH_int : Integrable H (radialMeasure E fstar) :=
    integrable_sphere_integral_radialMeasure hfs θ hker_fs
  have hrad_rew : ∀ r > 0, radialDensity E fstar r * G r = radialDensity E f r := fun r hr ↦ by
    have hr2 : r ^ 2 ∈ Set.Ioi (0 : ℝ) := sq_pos_of_pos hr
    dsimp only [fstar, G]
    rw [radialDensity_of_pos hr, radialDensity_of_pos hr, additiveTiltedDensity_of_pos f ρ K hr2,
      Set.indicator_of_mem hr2]
    field_simp [hK.ne', (hρ.deriv_pos _ hr2).ne']
  have hG_int : Integrable G (radialMeasure E fstar) := by
    rw [radialMeasure_def]
    refine (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_radialDensity hfs.measurable).aemeasurable
      (ae_of_all _ fun r ↦ radialDensity_nonneg hfs.nonneg r)).mpr ?_
    have hrad_f_int : Integrable (radialDensity E f) volume := by
      have : IsProbabilityMeasure (radialMeasure E f) := isProbabilityMeasure_radialMeasure hf
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (radialMeasure E f) := integrable_const 1
      rw [radialMeasure_def] at h1
      simpa [smul_eq_mul, mul_one] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_radialDensity hf.measurable).aemeasurable
        (ae_of_all _ fun r ↦ radialDensity_nonneg hf.nonneg r)).mp h1
    refine hrad_f_int.congr (ae_of_all _ fun r ↦ ?_)
    rcases le_or_gt r 0 with hr | hr
    · simp [radialDensity_of_nonpos hr]
    · simp only [smul_eq_mul]; exact (hrad_rew r hr).symm
  have hGH_int : Integrable (fun r : ℝ ↦ G r * H r) (radialMeasure E fstar) := by
    have hH_f : Integrable H (radialMeasure E f) :=
      integrable_sphere_integral_radialMeasure hf θ hker_f
    rw [radialMeasure_def] at hH_f ⊢
    have hH_f_vol : Integrable (fun r : ℝ ↦ radialDensity E f r * H r) volume := by
      simpa [smul_eq_mul] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_radialDensity hf.measurable).aemeasurable
        (ae_of_all _ fun r ↦ radialDensity_nonneg hf.nonneg r)).mp hH_f
    refine (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_radialDensity hfs.measurable).aemeasurable
      (ae_of_all _ fun r ↦ radialDensity_nonneg hfs.nonneg r)).mpr ?_
    refine hH_f_vol.congr (ae_of_all _ fun r ↦ ?_)
    rcases le_or_gt r 0 with hr | hr
    · simp [radialDensity_of_nonpos hr]
    · simp only [smul_eq_mul]; rw [← mul_assoc]; exact congrArg (· * H r) (hrad_rew r hr).symm
  have hEG : ∫ r : ℝ, G r ∂radialMeasure E fstar = 1 := by
    rw [radialMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_radialDensity hfs.measurable).aemeasurable
      (ae_of_all _ fun r ↦ radialDensity_nonneg hfs.nonneg r)]
    have heq : (fun r : ℝ ↦ radialDensity E fstar r • G r) = radialDensity E f := by
      ext r
      rcases le_or_gt r 0 with hr | hr
      · simp [radialDensity_of_nonpos hr]
      · simp only [smul_eq_mul]; exact hrad_rew r hr
    have heq' : (fun r : ℝ ↦
        radialDensity E (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) r • G r) =
        radialDensity E f := heq
    rw [heq']
    have : IsProbabilityMeasure (radialMeasure E f) := isProbabilityMeasure_radialMeasure hf
    have h1 := integral_const (1 : ℝ) (μ := radialMeasure E f)
    rw [probReal_univ, one_smul, radialMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_radialDensity hf.measurable).aemeasurable
        (ae_of_all _ fun r ↦ radialDensity_nonneg hf.nonneg r)] at h1
    simpa [smul_eq_mul] using h1
  have hEGH : ∫ r : ℝ, G r * H r ∂radialMeasure E fstar =
      ∫ x : E, radialShrinkageKernel s x ∂sphericalLocationMeasure f θ := by
    rw [integral_sphericalLocationMeasure_eq_integral_radialMeasure hf θ hker_f,
      radialMeasure_def, radialMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_radialDensity hfs.measurable).aemeasurable
        (ae_of_all _ fun r ↦ radialDensity_nonneg hfs.nonneg r),
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_radialDensity hf.measurable).aemeasurable
        (ae_of_all _ fun r ↦ radialDensity_nonneg hf.nonneg r)]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    rcases le_or_gt r 0 with hr | hr
    · simp [radialDensity_of_nonpos hr]
    · simp only [smul_eq_mul]; rw [← mul_assoc]; exact congrArg (· * H r) (hrad_rew r hr)
  have hcov := integral_mul_le_integral_mul_integral_of_monotoneOn_antitoneOn
    (ae_pos_radialMeasure fstar) hG_mono hH_anti hG_int hH_int hGH_int
  rw [hEGH, hEG, one_mul,
    ← integral_sphericalLocationMeasure_eq_integral_radialMeasure hfs θ hker_fs] at hcov
  exact hcov

/-- **Lemma 2.1 (``, full chain)**: in dimension `dim_ℝ E ≥ 4`, for a spherical
location density `f`, additive loss `ρ` satisfying **C1**, Baranchik weight `s`, and `θ` with
$\mathbb{E}_\theta[\|X\|^{-2}] < \infty$,
$\mathbb{E}_\theta[\rho(s(\|X\|^2)/\|X\|^2)] \le \rho'_+(0)\,\mathbb{E}_\theta[s(\|X\|^2)/\|X\|^2]
\le \rho'_+(0)\,\mathbb{E}_\theta[s(\|Y\|^2)/\|Y\|^2]$. -/
theorem integral_rho_radialShrinkageKernel_le_tilted (hd : 4 ≤ Module.finrank ℝ E)
    {f ρ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ)
    (hs : IsBaranchikWeight s) (θ : E)
    (hinv_θ : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f θ)) :
    (∫ x : E, ρ (radialShrinkageKernel s x) ∂sphericalLocationMeasure f θ) ≤
        derivWithin ρ (Set.Ici 0) 0 *
          (∫ x : E, radialShrinkageKernel s x ∂sphericalLocationMeasure f θ) ∧
      derivWithin ρ (Set.Ici 0) 0 *
          (∫ x : E, radialShrinkageKernel s x ∂sphericalLocationMeasure f θ) ≤
        derivWithin ρ (Set.Ici 0) 0 *
          (∫ y : E, radialShrinkageKernel s y ∂sphericalLocationMeasure
            (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) θ) := by
  have hm_ker : Measurable (radialShrinkageKernel s : E → ℝ) :=
    measurable_radialShrinkageKernel hs.continuousOn
  have hker_f : Integrable (radialShrinkageKernel s : E → ℝ) (sphericalLocationMeasure f θ) :=
    integrable_radialShrinkageKernel_of_inv_norm_sq hs hinv_θ
  have hrho_f : Integrable (fun x : E ↦ ρ (radialShrinkageKernel s x))
      (sphericalLocationMeasure f θ) := by
    refine (hker_f.const_mul (derivWithin ρ (Set.Ici 0) 0)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have heq : (fun x : E ↦ ρ (radialShrinkageKernel s x)) =
          fun x ↦ (fun t : ℝ ↦ if 0 ≤ t then ρ t else ρ 0) (radialShrinkageKernel s x) := by
        ext x; simp [radialShrinkageKernel_nonneg (fun t ht ↦ hs.nonneg t ht) x]
      rw [heq]; exact (hρ.measurable.comp hm_ker).aestronglyMeasurable
    · have hnn : 0 ≤ radialShrinkageKernel s x :=
        radialShrinkageKernel_nonneg (fun t ht ↦ hs.nonneg t ht) x
      rw [Real.norm_of_nonneg (hρ.nonneg hnn)]
      exact hρ.le_derivWithin_zero_mul hnn
  have hfirst : (∫ x : E, ρ (radialShrinkageKernel s x) ∂sphericalLocationMeasure f θ) ≤
      derivWithin ρ (Set.Ici 0) 0 *
        ∫ x : E, radialShrinkageKernel s x ∂sphericalLocationMeasure f θ := by
    rw [← integral_const_mul]
    exact integral_mono hrho_f (hker_f.const_mul _) fun x ↦
      hρ.le_derivWithin_zero_mul (radialShrinkageKernel_nonneg (fun t ht ↦ hs.nonneg t ht) x)
  have hsecond : derivWithin ρ (Set.Ici 0) 0 *
        (∫ x : E, radialShrinkageKernel s x ∂sphericalLocationMeasure f θ) ≤
      derivWithin ρ (Set.Ici 0) 0 *
        (∫ y : E, radialShrinkageKernel s y ∂sphericalLocationMeasure
          (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) θ) :=
    mul_le_mul_of_nonneg_left
      (integral_radialShrinkageKernel_le_tilted hd hf hρ hs θ hinv_θ)
      hρ.derivWithin_zero_pos.le
  exact ⟨hfirst, hsecond⟩

end

end TiltedModel

/-! ### 2. Dominance Cutoffs (``, ``, ``) -/

section Cutoffs

/-- Cutoff (``) in Theorem 2.1 expressed in terms of the tilted expectation
$\mathbb{E}^*_0[\|Y\|^{-2}]$. -/
def additiveCutoff₁ (ω : ℝ) (f ρ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  let K := additiveTiltingNormConst E f ρ
  2 * K * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) /
    ((ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
      ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure (additiveTiltedDensity f ρ K) (0 : E))

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveCutoff₁`. -/
lemma additiveCutoff₁_def (ω : ℝ) (f ρ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    additiveCutoff₁ ω f ρ E =
      let K := additiveTiltingNormConst E f ρ
      2 * K * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) /
        ((ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
          ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure (additiveTiltedDensity f ρ K) (0 : E)) :=
  rfl

/-- Cutoff (``) in Theorem 2.1 expressed directly under `f`. -/
def additiveCutoff₂ (ω : ℝ) (f ρ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  let K := additiveTiltingNormConst E f ρ
  2 * K ^ 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) /
    ((ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
      ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / ‖x‖ ^ 2
        ∂sphericalLocationMeasure f (0 : E))

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveCutoff₂`. -/
lemma additiveCutoff₂_def (ω : ℝ) (f ρ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    additiveCutoff₂ ω f ρ E =
      let K := additiveTiltingNormConst E f ρ
      2 * K ^ 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) /
        ((ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
          ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / ‖x‖ ^ 2
            ∂sphericalLocationMeasure f (0 : E)) :=
  rfl

/-- Moment integral $I_k = \int_0^\infty w^{k - 1} \rho'(w) f(w)\,dw$ from Section 2.3.1. -/
def additiveMomentIntegral (f ρ : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), w ^ (k - 1) * (Set.Ioi (0 : ℝ)).indicator (deriv ρ) w * f w

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveMomentIntegral`. -/
lemma additiveMomentIntegral_def (f ρ : ℝ → ℝ) (k : ℝ) :
    additiveMomentIntegral f ρ k =
      ∫ w in Set.Ioi (0 : ℝ), w ^ (k - 1) * (Set.Ioi (0 : ℝ)).indicator (deriv ρ) w * f w := rfl

/-- Normalized cutoff (``, equation `(10)` of Section 2.3.1 with $\rho'(0) = 1$). -/
def additiveCutoff₄ (ω : ℝ) (f ρ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ℝ :=
  let d := Module.finrank ℝ E
  let Id2 := additiveMomentIntegral f ρ ((d : ℝ) / 2)
  let Id2m1 := additiveMomentIntegral f ρ ((d : ℝ) / 2 - 1)
  2 * (((d : ℝ) - 2) / (d : ℝ)) * Id2 ^ 2 /
    ((ω * (Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) + (1 - ω) * Id2) * Id2m1)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveCutoff₄`. -/
lemma additiveCutoff₄_def (ω : ℝ) (f ρ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    additiveCutoff₄ ω f ρ E =
      let d := Module.finrank ℝ E
      let Id2 := additiveMomentIntegral f ρ ((d : ℝ) / 2)
      let Id2m1 := additiveMomentIntegral f ρ ((d : ℝ) / 2 - 1)
      2 * (((d : ℝ) - 2) / (d : ℝ)) * Id2 ^ 2 /
        ((ω * (Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) + (1 - ω) * Id2) * Id2m1) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strict positivity of `∫ y, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fstar 0` whenever
`(‖x‖ ^ 2)⁻¹` is integrable at `0`. -/
theorem integral_tilted_inv_norm_sq_pos [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E))) :
    0 < ∫ y : E, (‖y‖ ^ 2)⁻¹
      ∂sphericalLocationMeasure (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ))
        (0 : E) :=
  integral_inv_norm_sq_sphericalLocationMeasure_pos
    (isSphericalLocationDensity_additiveTiltedDensity hf hρ)
    (integrable_tilted_of_integrable hf hρ (0 : E) (by fun_prop) hinv0)

/-- Strict positivity of `additiveCutoff₁` when `dim_ℝ E ≥ 4`, `ω ∈ [0, 1)`, and
$\mathbb{E}_0[\|X\|^{-2}] < \infty$. -/
theorem additiveCutoff₁_pos (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hρ : IsAdditiveLossFn ρ)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E))) :
    0 < additiveCutoff₁ ω f ρ E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [additiveCutoff₁_def]
  have hK := additiveTiltingNormConst_pos hf hρ
  have hd_cast : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hd_sub : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 2 := by linarith
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
  have hden1 : 0 < ω * derivWithin ρ (Set.Ici 0) 0 +
      additiveTiltingNormConst E f ρ * (1 - ω) := by
    have h1 : 0 ≤ ω * derivWithin ρ (Set.Ici 0) 0 := mul_nonneg hω.1 hρ.derivWithin_zero_pos.le
    have h2 : 0 < additiveTiltingNormConst E f ρ * (1 - ω) := mul_pos hK (sub_pos.mpr hω.2)
    linarith
  have hden2 := integral_tilted_inv_norm_sq_pos hf hρ hinv0
  positivity

/-- Equivalence between cutoffs (``) and (``):
`additiveCutoff₁ ω f ρ E = additiveCutoff₂ ω f ρ E`. -/
theorem additiveCutoff₁_eq_additiveCutoff₂ [Nontrivial E] (ω : ℝ) {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E))) :
    additiveCutoff₁ ω f ρ E = additiveCutoff₂ ω f ρ E := by
  have hK := additiveTiltingNormConst_pos hf hρ
  have hint_fs : Integrable (fun y : E ↦ (‖y‖ ^ 2)⁻¹)
      (sphericalLocationMeasure
        (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) (0 : E)) :=
    integrable_tilted_of_integrable hf hρ (0 : E) (by fun_prop) hinv0
  have hid := integral_indicator_deriv_mul_eq_normConst_mul_tilted hf hρ (0 : E) hint_fs
  have hid' : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / ‖x‖ ^ 2
        ∂sphericalLocationMeasure f (0 : E)) =
      additiveTiltingNormConst E f ρ *
        ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure
          (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) (0 : E) := by
    simpa only [sub_zero, div_eq_mul_inv] using hid
  rw [additiveCutoff₁_def, additiveCutoff₂_def]
  dsimp only
  rw [hid']
  by_cases hdenom : ω * derivWithin ρ (Set.Ici 0) 0 +
      additiveTiltingNormConst E f ρ * (1 - ω) = 0
  · simp [hdenom]
  · have hIpos := integral_tilted_inv_norm_sq_pos hf hρ hinv0
    field_simp [hK.ne', hdenom, hIpos.ne']

/-- Exact identity $K = \frac{\pi^{d/2}}{\Gamma(d/2)} I_{d/2}$. -/
theorem additiveTiltingNormConst_eq_const_mul_momentIntegral [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) :
    additiveTiltingNormConst E f ρ =
      (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
        additiveMomentIntegral f ρ ((Module.finrank ℝ E : ℝ) / 2) := by
  have hae_m : AEStronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator (deriv ρ))
      (volume.withDensity fun w ↦ ENNReal.ofReal (sqNormDensity E f w)) :=
    hρ.measurable_deriv_Ioi.aestronglyMeasurable
  rw [additiveTiltingNormConst_def]
  have h0 : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2)
      ∂sphericalLocationMeasure f (0 : E)) =
      ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - (0 : E)‖ ^ 2)
        ∂sphericalLocationMeasure f (0 : E) := by simp
  rw [h0, integral_comp_sq_norm_sphericalLocationMeasure hf (0 : E) hae_m,
    additiveMomentIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  rw [sqNormDensity_of_pos hw]
  ring

/-- Exact identity $\mathbb{E}_0[\rho'(\|X\|^2)/\|X\|^2] =
\frac{\pi^{d/2}}{\Gamma(d/2)} I_{d/2 - 1}$. -/
theorem integral_deriv_div_norm_sq_eq_const_mul_momentIntegral [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) :
    (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / ‖x‖ ^ 2
        ∂sphericalLocationMeasure f (0 : E)) =
      (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
        additiveMomentIntegral f ρ ((Module.finrank ℝ E : ℝ) / 2 - 1) := by
  have hm : Measurable (fun w : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) w / w) :=
    hρ.measurable_deriv_Ioi.div measurable_id
  have h0 : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / ‖x‖ ^ 2
      ∂sphericalLocationMeasure f (0 : E)) =
      ∫ x : E, ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - (0 : E)‖ ^ 2) /
        ‖x - (0 : E)‖ ^ 2) ∂sphericalLocationMeasure f (0 : E) := by simp
  rw [h0, integral_comp_sq_norm_sphericalLocationMeasure hf (0 : E) hm.aestronglyMeasurable,
    additiveMomentIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  rw [sqNormDensity_of_pos hw]
  have hrpow : w ^ ((Module.finrank ℝ E : ℝ) / 2 - 1 - 1) =
      w ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) / w := by
    rw [Real.rpow_sub_one hw.ne']
  rw [hrpow]; ring

/-- Equivalence between cutoffs (``) and (``) when $\rho$ is
normalized by $\rho'_+(0) = 1$. -/
theorem additiveCutoff₂_eq_additiveCutoff₄ [Nontrivial E] (ω : ℝ) {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ)
    (hρ1 : derivWithin ρ (Set.Ici 0) 0 = 1) :
    additiveCutoff₂ ω f ρ E = additiveCutoff₄ ω f ρ E := by
  let cd : ℝ := Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
    Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)
  have hcd_pos : 0 < cd := by
    have : 0 < (Module.finrank ℝ E : ℝ) / 2 := by
      have : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
      positivity
    have hΓ := Real.Gamma_pos_of_pos this
    positivity
  have hK := additiveTiltingNormConst_eq_const_mul_momentIntegral hf hρ
  have hI := integral_deriv_div_norm_sq_eq_const_mul_momentIntegral hf hρ
  rw [additiveCutoff₂_def, additiveCutoff₄_def]
  dsimp only
  rw [hK, hI, hρ1, mul_one]
  set Id2 := additiveMomentIntegral f ρ ((Module.finrank ℝ E : ℝ) / 2)
  set Id2m1 := additiveMomentIntegral f ρ ((Module.finrank ℝ E : ℝ) / 2 - 1)
  have hcd_eq : Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) = cd := rfl
  have hcd_inv : Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) /
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) = cd⁻¹ := by simp [cd]
  rw [hcd_eq, hcd_inv]
  by_cases hId2m1 : Id2m1 = 0
  · simp [hId2m1]
  · by_cases hden : ω * cd⁻¹ + (1 - ω) * Id2 = 0
    · have hden' : ω + cd * Id2 * (1 - ω) = 0 := by
        have h1 := congrArg (cd * ·) hden
        rw [mul_zero] at h1
        have h2 : cd * (ω * cd⁻¹ + (1 - ω) * Id2) = ω + cd * Id2 * (1 - ω) := by
          field_simp [hcd_pos.ne']
        linarith
      simp [hden, hden']
    · have hden' : ω + cd * Id2 * (1 - ω) ≠ 0 := fun h ↦ hden <| by
        have h1 := congrArg (cd⁻¹ * ·) h
        rw [mul_zero] at h1
        have h2 : cd⁻¹ * (ω + cd * Id2 * (1 - ω)) = ω * cd⁻¹ + (1 - ω) * Id2 := by
          field_simp [hcd_pos.ne']
        linarith
      field_simp [hcd_pos.ne', hId2m1, hden, hden']

/-- Unbalanced specialization ($\omega = 0$, Brandwein & Strawderman 1980) of cutoff
(``). -/
theorem additiveCutoff₁_zero_weight [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) :
    additiveCutoff₁ 0 f ρ E =
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) /
        ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure
          (additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ)) (0 : E) := by
  have hK : 0 < additiveTiltingNormConst E f ρ := additiveTiltingNormConst_pos hf hρ
  rw [additiveCutoff₁_def]
  dsimp only
  simp only [zero_mul, sub_zero, mul_one, zero_add]
  have hnum : 2 * additiveTiltingNormConst E f ρ *
      (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) =
      additiveTiltingNormConst E f ρ *
        (2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) := by ring
  rw [hnum, mul_div_mul_left _ _ hK.ne']

private lemma indicator_deriv_const_mul {ρ : ℝ → ℝ} (hρ : IsAdditiveLossFn ρ) (c t : ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (deriv (fun x ↦ c * ρ x)) t =
      c * (Set.Ioi (0 : ℝ)).indicator (deriv ρ) t := by
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
      deriv_const_mul c (hρ.differentiableAt ht)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]

private lemma additiveTiltingNormConst_const_mul {f ρ : ℝ → ℝ}
    (hρ : IsAdditiveLossFn ρ) (c : ℝ) :
    additiveTiltingNormConst E f (fun t ↦ c * ρ t) = c * additiveTiltingNormConst E f ρ := by
  rw [additiveTiltingNormConst_def, additiveTiltingNormConst_def]
  simp_rw [indicator_deriv_const_mul hρ c, integral_const_mul]

/-- Scale invariance of `additiveCutoff₁` under positive rescaling `ρ ↦ c * ρ` (`0 < c`),
justifying the normalization $\rho'_+(0) = 1$ in Section 2.3.1. -/
theorem additiveCutoff₁_const_mul [Nontrivial E] (ω : ℝ) {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) {c : ℝ} (hc : 0 < c) :
    additiveCutoff₁ ω f (fun t ↦ c * ρ t) E = additiveCutoff₁ ω f ρ E := by
  have _ := additiveTiltingNormConst_pos hf hρ
  have hdw : derivWithin (fun t ↦ c * ρ t) (Set.Ici 0) 0 =
      c * derivWithin ρ (Set.Ici 0) 0 :=
    (hρ.hasDerivWithinAt_zero.const_mul c).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hK : additiveTiltingNormConst E f (fun t ↦ c * ρ t) =
      c * additiveTiltingNormConst E f ρ :=
    additiveTiltingNormConst_const_mul hρ c
  have hfs : additiveTiltedDensity f (fun t ↦ c * ρ t) (c * additiveTiltingNormConst E f ρ) =
      additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ) := by
    ext t
    rw [additiveTiltedDensity_def, additiveTiltedDensity_def,
      indicator_deriv_const_mul hρ c t, mul_assoc, mul_div_mul_left _ _ hc.ne']
  rw [additiveCutoff₁_def, additiveCutoff₁_def]
  dsimp only
  rw [hK, hdw, hfs]
  set K := additiveTiltingNormConst E f ρ
  set d := derivWithin ρ (Set.Ici 0) 0
  set r := ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)
  set I := ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure (additiveTiltedDensity f ρ K) (0 : E)
  have hnum : 2 * (c * K) * r = c * (2 * K * r) := by ring
  have hden : (ω * (c * d) + (c * K) * (1 - ω)) * I = c * ((ω * d + K * (1 - ω)) * I) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne']

/-- Scale invariance of `additiveCutoff₂` under positive rescaling `ρ ↦ c * ρ` (`0 < c`),
justifying the normalization $\rho'_+(0) = 1$ in Section 2.3.1. -/
theorem additiveCutoff₂_const_mul [Nontrivial E] (ω : ℝ) {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) {c : ℝ} (hc : 0 < c) :
    additiveCutoff₂ ω f (fun t ↦ c * ρ t) E = additiveCutoff₂ ω f ρ E := by
  have _ := additiveTiltingNormConst_pos hf hρ
  have hdw : derivWithin (fun t ↦ c * ρ t) (Set.Ici 0) 0 =
      c * derivWithin ρ (Set.Ici 0) 0 :=
    (hρ.hasDerivWithinAt_zero.const_mul c).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hK : additiveTiltingNormConst E f (fun t ↦ c * ρ t) =
      c * additiveTiltingNormConst E f ρ :=
    additiveTiltingNormConst_const_mul hρ c
  have hJ : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv (fun t ↦ c * ρ t)) (‖x‖ ^ 2) /
        ‖x‖ ^ 2 ∂sphericalLocationMeasure f (0 : E)) =
      c * ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / ‖x‖ ^ 2
        ∂sphericalLocationMeasure f (0 : E) := by
    simp_rw [indicator_deriv_const_mul hρ c, mul_div_assoc, integral_const_mul]
  rw [additiveCutoff₂_def, additiveCutoff₂_def]
  dsimp only
  rw [hK, hdw, hJ]
  set K := additiveTiltingNormConst E f ρ
  set d := derivWithin ρ (Set.Ici 0) 0
  set r := ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)
  set J := ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x‖ ^ 2) / ‖x‖ ^ 2
    ∂sphericalLocationMeasure f (0 : E)
  have hnum : 2 * (c * K) ^ 2 * r = c ^ 2 * (2 * K ^ 2 * r) := by ring
  have hden : (ω * (c * d) + (c * K) * (1 - ω)) * (c * J) =
      c ^ 2 * ((ω * d + K * (1 - ω)) * J) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

end Cutoffs

/-! ### 3. Theorem 2.1 (``) and Minimax Corollary -/

section Theorem2_1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Both `id` and `baranchikEstimator ω a s` belong to `AdditiveBalancedIntegrable` under the
hypotheses of Theorem 2.1 (`hnorm_sq` and `hinv_norm_sq`). -/
theorem baranchikEstimator_mem_additiveBalancedIntegrable (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) (a : ℝ) :
    baranchikEstimator ω a s ∈
        AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f) ∧
      id ∈ AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hm_δ : Measurable (baranchikEstimator ω a s : E → E) :=
    measurable_baranchikEstimator ω a hs
  let ρm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ρ t else ρ 0
  have hρm : Measurable ρm := hρ.measurable
  have hnorm_θ : ∀ θ : E, Integrable (fun x : E ↦ ‖x - θ‖ ^ 2) (sphericalLocationMeasure f θ) :=
    fun θ ↦ integrable_sq_norm_sub_sphericalLocationMeasure hnorm_sq θ
  have hid_mem :
      id ∈ AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f) := by
    refine ⟨measurable_id, fun θ ↦ ?_⟩
    have hm_loss : Measurable (fun x : E ↦ additiveBalancedLoss ω ρ id id θ x (id x)) := by
      have heq : (fun x : E ↦ additiveBalancedLoss ω ρ id id θ x (id x)) =
          fun x : E ↦ (1 - ω) * ρm (‖x - θ‖ ^ 2) := by
        ext x; rw [additiveBalancedLoss_target]; simp [hρ.zero, ρm]
      rw [heq]; exact measurable_const.mul (hρm.comp (by fun_prop))
    refine ((hnorm_θ θ).const_mul ((1 - ω) * derivWithin ρ (Set.Ici 0) 0)).mono'
      hm_loss.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hnn := hρ.nonneg (sq_nonneg ‖x - θ‖)
    have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2.le
    rw [additiveBalancedLoss_target, id_eq, id_eq, hρ.zero, mul_zero, zero_add,
      Real.norm_of_nonneg (mul_nonneg h1ω hnn), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hρ.le_derivWithin_zero_mul (sq_nonneg _)) h1ω
  refine ⟨⟨hm_δ, fun θ ↦ ?_⟩, hid_mem⟩
  have hm_loss : Measurable (fun x : E ↦
      additiveBalancedLoss ω ρ id id θ x (baranchikEstimator ω a s x)) := by
    have heq : (fun x : E ↦ additiveBalancedLoss ω ρ id id θ x (baranchikEstimator ω a s x)) =
        fun x : E ↦ ω * ρm (‖baranchikEstimator ω a s x - x‖ ^ 2) +
          (1 - ω) * ρm (‖baranchikEstimator ω a s x - θ‖ ^ 2) := by
      ext x; simp [additiveBalancedLoss_def, ρm]
    rw [heq]
    exact (measurable_const.mul (hρm.comp (by fun_prop))).add
      (measurable_const.mul (hρm.comp (by fun_prop)))
  have hinv_θ := integrable_inv_norm_sq_sphericalLocationMeasure hd hf hinv_norm_sq θ
  have hg_sq := norm_sq_baranchikShift_le_mul_inv_norm_sq (E := E) hs a
  have hMaj : Integrable (fun x : E ↦ derivWithin ρ (Set.Ici 0) 0 *
      ((ω * (1 - ω) ^ 2 * a ^ 2 + 2 * (1 - ω) ^ 3 * a ^ 2) * (‖x‖ ^ 2)⁻¹ +
        2 * (1 - ω) * ‖x - θ‖ ^ 2)) (sphericalLocationMeasure f θ) :=
    (((hinv_θ.const_mul _).add ((hnorm_θ θ).const_mul _)).const_mul _)
  refine hMaj.mono' hm_loss.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2.le
  have hloss_nn := additiveBalancedLoss_nonneg hω (fun _ ht ↦ hρ.nonneg ht) id id θ x
    (baranchikEstimator ω a s x)
  rw [Real.norm_of_nonneg hloss_nn]
  rw [additiveBalancedLoss_def, id_eq, id_eq, baranchikEstimator_eq_add_smul_shift,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have htri : ‖x + (1 - ω) • baranchikShift a s x - θ‖ ^ 2 ≤
      2 * ‖x - θ‖ ^ 2 + 2 * ((1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2) := by
    have h1 : x + (1 - ω) • baranchikShift a s x - θ =
        (x - θ) + (1 - ω) • baranchikShift a s x := by abel
    rw [h1]
    have h2 : ‖(x - θ) + (1 - ω) • baranchikShift a s x‖ ≤
        ‖x - θ‖ + ‖(1 - ω) • baranchikShift a s x‖ := norm_add_le _ _
    have h3 : ‖(1 - ω) • baranchikShift a s x‖ ^ 2 =
        (1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2,
      sq_nonneg (‖x - θ‖ - ‖(1 - ω) • baranchikShift a s x‖)]
  have hρ_a : ρ ((1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2) ≤
      derivWithin ρ (Set.Ici 0) 0 * ((1 - ω) ^ 2 * a ^ 2 * (‖x‖ ^ 2)⁻¹) :=
    (hρ.le_derivWithin_zero_mul (by positivity)).trans
      (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hg_sq x) (sq_nonneg _)).trans_eq (by ring))
        hρ.derivWithin_zero_pos.le)
  have hρ_b : ρ (‖x + (1 - ω) • baranchikShift a s x - θ‖ ^ 2) ≤
      derivWithin ρ (Set.Ici 0) 0 * (2 * ‖x - θ‖ ^ 2 +
        2 * ((1 - ω) ^ 2 * (a ^ 2 * (‖x‖ ^ 2)⁻¹))) := by
    refine (hρ.le_derivWithin_zero_mul (sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left (htri.trans ?_) hρ.derivWithin_zero_pos.le
    gcongr; exact hg_sq x
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hρ_a hω.1)
    (mul_le_mul_of_nonneg_left hρ_b h1ω)
  linarith [hcomb]

private lemma additiveBalancedRisk_baranchik_sub_id_bound (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha : 0 < a) (θ : E) :
    let K := additiveTiltingNormConst E f ρ
    let fstar := additiveTiltedDensity f ρ K
    additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f)
        (baranchikEstimator ω a s) θ -
      additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f) id θ ≤
      a * (1 - ω) ^ 2 *
        (∫ r : ℝ, r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E ∂radialMeasure E fstar) *
        (a * (ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
            (∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fstar (0 : E)) -
          2 * K * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set P := sphericalLocationMeasure (E := E) f
  set K := additiveTiltingNormConst E f ρ
  have hK : 0 < K := additiveTiltingNormConst_pos hf hρ
  set fstar := additiveTiltedDensity f ρ K
  have hfs := isSphericalLocationDensity_additiveTiltedDensity hf hρ
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω.2
  obtain ⟨⟨_, hδ_int⟩, ⟨_, hid_int⟩⟩ :=
    baranchikEstimator_mem_additiveBalancedIntegrable hd hω hf hnorm_sq hinv_norm_sq hρ hs a
  have hinv_θ : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (P θ) :=
    integrable_inv_norm_sq_sphericalLocationMeasure hd hf hinv_norm_sq θ
  have hinv_fs_0 : Integrable (fun y : E ↦ (‖y‖ ^ 2)⁻¹) (sphericalLocationMeasure fstar (0 : E)) :=
    integrable_tilted_of_integrable hf hρ (0 : E) (by fun_prop) hinv_norm_sq
  have hinv_fs_θ : Integrable (fun y : E ↦ (‖y‖ ^ 2)⁻¹) (sphericalLocationMeasure fstar θ) :=
    integrable_tilted_of_integrable hf hρ θ (by fun_prop) hinv_θ
  have hnorm_fs_θ : Integrable (fun y : E ↦ ‖y - θ‖ ^ 2) (sphericalLocationMeasure fstar θ) :=
    integrable_tilted_of_integrable hf hρ θ (by fun_prop)
      (integrable_sq_norm_sub_sphericalLocationMeasure hnorm_sq θ)
  have hm_ker : Measurable (radialShrinkageKernel s : E → ℝ) :=
    measurable_radialShrinkageKernel hs.continuousOn
  have hker_f : Integrable (radialShrinkageKernel s : E → ℝ) (P θ) :=
    integrable_radialShrinkageKernel_of_inv_norm_sq hs hinv_θ
  have hker_fs : Integrable (radialShrinkageKernel s : E → ℝ) (sphericalLocationMeasure fstar θ) :=
    integrable_tilted_of_integrable hf hρ θ hm_ker hker_f
  have hm_g : Measurable (baranchikShift a s : E → E) := measurable_baranchikShift a hs
  have hg_sq_le := norm_sq_baranchikShift_le_mul_radialShrinkageKernel (E := E) hs a
  have hg_sq_fs : Integrable (fun y : E ↦ ‖baranchikShift a s y‖ ^ 2)
      (sphericalLocationMeasure fstar θ) := by
    refine (hker_fs.const_mul (a ^ 2)).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg_sq_le y
  have hg_inner_fs : Integrable (fun y : E ↦ ⟪baranchikShift a s y, y - θ⟫_ℝ)
      (sphericalLocationMeasure fstar θ) :=
    integrable_inner_baranchikShift hs ha θ hinv_fs_θ hnorm_fs_θ
  let Φ : E → ℝ := fun y ↦ 2 * ⟪baranchikShift a s y, y - θ⟫_ℝ +
    (1 - ω) * ‖baranchikShift a s y‖ ^ 2
  have hΦ_fs : Integrable Φ (sphericalLocationMeasure fstar θ) :=
    (hg_inner_fs.const_mul 2).add (hg_sq_fs.const_mul (1 - ω))
  have hΦ_eq := integral_indicator_deriv_mul_eq_normConst_mul_tilted hf hρ θ hΦ_fs
  have hpt : ∀ᵐ x : E ∂P θ,
      additiveBalancedLoss ω ρ id id θ x (baranchikEstimator ω a s x) -
        additiveBalancedLoss ω ρ id id θ x (id x) ≤
      (1 - ω) ^ 2 * (ω * derivWithin ρ (Set.Ici 0) 0 * (a ^ 2 * radialShrinkageKernel s x) +
        (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) * Φ x) := by
    filter_upwards [ae_ne_theta_sphericalLocationMeasure f θ] with x hx
    have hsq_pos : 0 < ‖x - θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    have hdiff : additiveBalancedLoss ω ρ id id θ x (baranchikEstimator ω a s x) -
        additiveBalancedLoss ω ρ id id θ x (id x) =
        ω * ρ ((1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2) +
          (1 - ω) * (ρ (‖x - θ + (1 - ω) • baranchikShift a s x‖ ^ 2) -
            ρ (‖x - θ‖ ^ 2)) := by
      rw [additiveBalancedLoss_def, additiveBalancedLoss_target, hρ.zero, mul_zero, zero_add,
        id_eq, id_eq, baranchikEstimator_eq_add_smul_shift, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hsub : x + (1 - ω) • baranchikShift a s x - θ =
          x - θ + (1 - ω) • baranchikShift a s x := by abel
      rw [hsub]; ring
    have h1 : ρ ((1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2) ≤
        derivWithin ρ (Set.Ici 0) 0 * ((1 - ω) ^ 2 * (a ^ 2 * radialShrinkageKernel s x)) :=
      (hρ.le_derivWithin_zero_mul (by positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_sq_le x) (sq_nonneg _))
          hρ.derivWithin_zero_pos.le)
    have h2 : ρ (‖x - θ + (1 - ω) • baranchikShift a s x‖ ^ 2) - ρ (‖x - θ‖ ^ 2) ≤
        (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) *
          (2 * (1 - ω) * ⟪baranchikShift a s x, x - θ⟫_ℝ +
            (1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2) := by
      rw [Set.indicator_of_mem hsq_pos]
      refine (hρ.sub_le_deriv_mul_sub (sq_nonneg _) hsq_pos).trans_eq ?_
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        real_inner_comm (x - θ)]
      ring
    calc additiveBalancedLoss ω ρ id id θ x (baranchikEstimator ω a s x) -
          additiveBalancedLoss ω ρ id id θ x (id x)
        ≤ ω * (derivWithin ρ (Set.Ici 0) 0 * ((1 - ω) ^ 2 * (a ^ 2 * radialShrinkageKernel s x))) +
            (1 - ω) * ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) *
              (2 * (1 - ω) * ⟪baranchikShift a s x, x - θ⟫_ℝ +
                (1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2)) := by
          rw [hdiff]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hω.1)
            (mul_le_mul_of_nonneg_left h2 h1ω_pos.le)
      _ = (1 - ω) ^ 2 * (ω * derivWithin ρ (Set.Ici 0) 0 * (a ^ 2 * radialShrinkageKernel s x) +
            (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) * Φ x) := by
          dsimp only [Φ]; ring
  have hint_deriv_Φ : Integrable
      (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) * Φ x) (P θ) := by
    have heq_vol : ∀ x : E,
        f (‖x - θ‖ ^ 2) * ((Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) * Φ x) =
        K * (fstar (‖x - θ‖ ^ 2) * Φ x) := fun x ↦ by
      dsimp only [fstar, additiveTiltedDensity_def]; field_simp [hK.ne']
    have hf_meas : Measurable (fun x : E ↦ f (‖x - θ‖ ^ 2)) := hf.measurable.comp (by fun_prop)
    have hf_nn : 0 ≤ᵐ[volume] fun x : E ↦ f (‖x - θ‖ ^ 2) :=
      ae_of_all _ fun _ ↦ hf.nonneg _ (sq_nonneg _)
    have hfs_meas : Measurable (fun x : E ↦ fstar (‖x - θ‖ ^ 2)) :=
      hfs.measurable.comp (by fun_prop)
    have hfs_nn : 0 ≤ᵐ[volume] fun x : E ↦ fstar (‖x - θ‖ ^ 2) :=
      ae_of_all _ fun _ ↦ hfs.nonneg _ (sq_nonneg _)
    have hvol_Φ : Integrable (fun x : E ↦ fstar (‖x - θ‖ ^ 2) * Φ x) volume := by
      simpa [smul_eq_mul] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
        hfs_meas.aemeasurable hfs_nn).mp hΦ_fs
    rw [show P θ = sphericalLocationMeasure f θ from rfl, sphericalLocationMeasure_def]
    exact (TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable hf_nn).mpr
      ((hvol_Φ.const_mul K).congr (ae_of_all _ fun x ↦ by
        simpa [smul_eq_mul] using (heq_vol x).symm))
  have hint_rhs : Integrable (fun x : E ↦ (1 - ω) ^ 2 *
      (ω * derivWithin ρ (Set.Ici 0) 0 * (a ^ 2 * radialShrinkageKernel s x) +
        (Set.Ioi (0 : ℝ)).indicator (deriv ρ) (‖x - θ‖ ^ 2) * Φ x)) (P θ) :=
    (((hker_f.const_mul (a ^ 2)).const_mul _).add hint_deriv_Φ).const_mul _
  have hrisk_step1 :
      additiveBalancedRisk ω ρ id id P (baranchikEstimator ω a s) θ -
        additiveBalancedRisk ω ρ id id P id θ ≤
      (1 - ω) ^ 2 * (ω * derivWithin ρ (Set.Ici 0) 0 * a ^ 2 *
          (∫ x : E, radialShrinkageKernel s x ∂P θ) +
        K * (2 * (∫ y : E, ⟪baranchikShift a s y, y - θ⟫_ℝ ∂sphericalLocationMeasure fstar θ) +
          (1 - ω) * a ^ 2 * (∫ y : E, radialShrinkageKernel s y
            ∂sphericalLocationMeasure fstar θ))) := by
    rw [additiveBalancedRisk_def, additiveBalancedRisk_def, ← integral_sub (hδ_int θ) (hid_int θ)]
    refine (integral_mono_ae ((hδ_int θ).sub (hid_int θ)) hint_rhs hpt).trans ?_
    rw [integral_const_mul,
      integral_add ((hker_f.const_mul (a ^ 2)).const_mul _) hint_deriv_Φ,
      integral_const_mul, integral_const_mul, hΦ_eq]
    have hΦ_split : ∫ y : E, Φ y ∂sphericalLocationMeasure fstar θ =
        2 * ∫ y : E, ⟪baranchikShift a s y, y - θ⟫_ℝ ∂sphericalLocationMeasure fstar θ +
        (1 - ω) * ∫ y : E, ‖baranchikShift a s y‖ ^ 2 ∂sphericalLocationMeasure fstar θ := by
      dsimp only [Φ]
      rw [integral_add (hg_inner_fs.const_mul 2) (hg_sq_fs.const_mul (1 - ω)),
        integral_const_mul, integral_const_mul]
    rw [hΦ_split]
    have hsq_le : ∫ y : E, ‖baranchikShift a s y‖ ^ 2 ∂sphericalLocationMeasure fstar θ ≤
        a ^ 2 * ∫ y : E, radialShrinkageKernel s y ∂sphericalLocationMeasure fstar θ := by
      rw [← integral_const_mul]
      exact integral_mono hg_sq_fs (hker_fs.const_mul _) hg_sq_le
    have hconst_nn : 0 ≤ (1 - ω) ^ 2 * K * (1 - ω) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq_le hconst_nn]
  have hlm2_1 := integral_radialShrinkageKernel_le_tilted hd hf hρ hs θ hinv_θ
  have hCfit_nn : 0 ≤ ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω) :=
    add_nonneg (mul_nonneg hω.1 hρ.derivWithin_zero_pos.le) (mul_nonneg hK.le h1ω_pos.le)
  have hshared := radialShrinkage_quadratic_add_inner_le hd hfs hinv_fs_0 hs ha hCfit_nn hK.le θ
    hnorm_fs_θ
  have hcoeff1 : 0 ≤ ω * derivWithin ρ (Set.Ici 0) 0 * a ^ 2 :=
    mul_nonneg (mul_nonneg hω.1 hρ.derivWithin_zero_pos.le) (sq_nonneg a)
  have hcomb :
      ω * derivWithin ρ (Set.Ici 0) 0 * a ^ 2 * (∫ x : E, radialShrinkageKernel s x ∂P θ) +
        K * (2 * (∫ y : E, ⟪baranchikShift a s y, y - θ⟫_ℝ ∂sphericalLocationMeasure fstar θ) +
          (1 - ω) * a ^ 2 *
            (∫ y : E, radialShrinkageKernel s y ∂sphericalLocationMeasure fstar θ)) ≤
      a * (∫ r : ℝ, r ^ 2 * (∫ u : sphere (0 : E) 1,
            radialShrinkageKernel s (θ + r • (u : E))
              ∂TauCeti.Probability.uniformSphereMeasure E) ∂radialMeasure E fstar) *
        (a * (ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
            (∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fstar (0 : E)) -
          2 * K * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) := by
    have hstep : ω * derivWithin ρ (Set.Ici 0) 0 * a ^ 2 *
          (∫ x : E, radialShrinkageKernel s x ∂P θ) +
        K * (2 * (∫ y : E, ⟪baranchikShift a s y, y - θ⟫_ℝ ∂sphericalLocationMeasure fstar θ) +
          (1 - ω) * a ^ 2 *
            (∫ y : E, radialShrinkageKernel s y ∂sphericalLocationMeasure fstar θ)) ≤
        (ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) * a ^ 2 *
          (∫ y : E, radialShrinkageKernel s y ∂sphericalLocationMeasure fstar θ) +
          2 * K * (∫ y : E, ⟪baranchikShift a s y, y - θ⟫_ℝ ∂sphericalLocationMeasure fstar θ) := by
      linarith [mul_le_mul_of_nonneg_left hlm2_1 hcoeff1]
    exact hstep.trans hshared
  calc additiveBalancedRisk ω ρ id id P (baranchikEstimator ω a s) θ -
        additiveBalancedRisk ω ρ id id P id θ
      ≤ (1 - ω) ^ 2 * _ := hrisk_step1
    _ ≤ (1 - ω) ^ 2 * _ := mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
    _ = _ := by ring

/-- **Theorem 2.1 (``, strict dominance with ``)**:
for `4 ≤ Module.finrank ℝ E`, `ω ∈ [0, 1)`, spherical location density `f` with finite second and
inverse-second moments at `0`, additive loss `ρ` satisfying **C1**, Baranchik weight `s`, and
`0 < a < additiveCutoff₁ ω f ρ E`, the Baranchik estimator `baranchikEstimator ω a s` strictly
dominates `id` at every `θ : E` under `additiveBalancedRisk ω ρ id id (sphericalLocationMeasure f)`.
-/
theorem additiveBalancedRisk_baranchik_lt_id (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < additiveCutoff₁ ω f ρ E) (θ : E) :
    additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f)
        (baranchikEstimator ω a s) θ <
      additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f) id θ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set K := additiveTiltingNormConst E f ρ
  have hK := additiveTiltingNormConst_pos hf hρ
  set fstar := additiveTiltedDensity f ρ K
  have hfs := isSphericalLocationDensity_additiveTiltedDensity hf hρ
  have hbd := additiveBalancedRisk_baranchik_sub_id_bound hd hω hf hnorm_sq hinv_norm_sq hρ hs
    ha_pos θ
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω.2
  have hdenom1_pos : 0 < ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω) := by
    have : 0 ≤ ω * derivWithin ρ (Set.Ici 0) 0 := mul_nonneg hω.1 hρ.derivWithin_zero_pos.le
    linarith [mul_pos hK h1ω_pos]
  have hdenom2_pos := integral_tilted_inv_norm_sq_pos hf hρ hinv_norm_sq
  have hfactor_neg : a * (ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
        (∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fstar (0 : E)) -
      2 * K * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) < 0 := by
    rw [additiveCutoff₁_def] at ha_lt
    have hden_pos : 0 < (ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
        ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fstar (0 : E) :=
      mul_pos hdenom1_pos hdenom2_pos
    have hmul := (lt_div_iff₀ hden_pos).mp ha_lt
    linarith
  have hinv_fs_θ : Integrable (fun y : E ↦ (‖y‖ ^ 2)⁻¹) (sphericalLocationMeasure fstar θ) :=
    integrable_tilted_of_integrable hf hρ θ (by fun_prop)
      (integrable_inv_norm_sq_sphericalLocationMeasure hd hf hinv_norm_sq θ)
  obtain ⟨_, hrH_pos⟩ := integrable_and_pos_radial_sq_mul_sphereAvg hd hfs hs θ hinv_fs_θ
  have hpre_pos : 0 < a * (1 - ω) ^ 2 * ∫ r : ℝ, r ^ 2 * ∫ u : sphere (0 : E) 1,
      radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E
      ∂radialMeasure E fstar :=
    mul_pos (mul_pos ha_pos (sq_pos_of_pos h1ω_pos)) hrH_pos
  have hneg_rhs := mul_neg_of_pos_of_neg hpre_pos hfactor_neg
  exact sub_neg.mp (lt_of_le_of_lt hbd hneg_rhs)

/-- **Theorem 2.1 (``, `DominatesUnder` with ``)**: -/
theorem dominatesUnder_additiveBalancedRisk_baranchik_id (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < additiveCutoff₁ ω f ρ E) :
    DominatesUnder (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) id :=
  ⟨fun θ ↦ (additiveBalancedRisk_baranchik_lt_id hd hω hf hnorm_sq hinv_norm_sq hρ hs ha_pos ha_lt
      θ).le,
    ⟨0, additiveBalancedRisk_baranchik_lt_id hd hω hf hnorm_sq hinv_norm_sq hρ hs ha_pos ha_lt 0⟩⟩

/-- **Theorem 2.1 (``, `DominatesUnder` with ``)**: -/
theorem dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₂
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < additiveCutoff₂ ω f ρ E) :
    DominatesUnder (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [← additiveCutoff₁_eq_additiveCutoff₂ ω hf hρ hinv_norm_sq] at ha_lt
  exact dominatesUnder_additiveBalancedRisk_baranchik_id hd hω hf hnorm_sq hinv_norm_sq hρ hs ha_pos
    ha_lt

/-- **Theorem 2.1 (``, `DominatesUnder` with ``)**: -/
theorem dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₄
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hρ1 : derivWithin ρ (Set.Ici 0) 0 = 1) (hs : IsBaranchikWeight s)
    {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < additiveCutoff₄ ω f ρ E) :
    DominatesUnder (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [← additiveCutoff₂_eq_additiveCutoff₄ ω hf hρ hρ1] at ha_lt
  exact dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₂ hd hω hf hnorm_sq
    hinv_norm_sq hρ hs ha_pos ha_lt

/-- Boundary weak dominance (`0 < a ≤ additiveCutoff₁ ω f ρ E`) for Theorem 2.1. -/
theorem weaklyDominatesUnder_additiveBalancedRisk_baranchik_id (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω f ρ E) :
    WeaklyDominatesUnder (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) id := by
  intro θ
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set K := additiveTiltingNormConst E f ρ
  have hK := additiveTiltingNormConst_pos hf hρ
  set fstar := additiveTiltedDensity f ρ K
  have hfs := isSphericalLocationDensity_additiveTiltedDensity hf hρ
  have : IsProbabilityMeasure (radialMeasure E fstar) := isProbabilityMeasure_radialMeasure hfs
  have hbd := additiveBalancedRisk_baranchik_sub_id_bound hd hω hf hnorm_sq hinv_norm_sq hρ hs
    ha_pos θ
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω.2
  have hdenom1_pos : 0 < ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω) := by
    have : 0 ≤ ω * derivWithin ρ (Set.Ici 0) 0 := mul_nonneg hω.1 hρ.derivWithin_zero_pos.le
    linarith [mul_pos hK h1ω_pos]
  have hdenom2_pos := integral_tilted_inv_norm_sq_pos hf hρ hinv_norm_sq
  have hfactor_nonpos : a * (ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
        (∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fstar (0 : E)) -
      2 * K * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) ≤ 0 := by
    rw [additiveCutoff₁_def] at ha_le
    have hden_pos : 0 < (ω * derivWithin ρ (Set.Ici 0) 0 + K * (1 - ω)) *
        ∫ y : E, (‖y‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fstar (0 : E) :=
      mul_pos hdenom1_pos hdenom2_pos
    have hmul := (le_div_iff₀ hden_pos).mp ha_le
    linarith
  have hpre_nn : 0 ≤ a * (1 - ω) ^ 2 * ∫ r : ℝ, r ^ 2 * (∫ u : sphere (0 : E) 1,
      radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E)
      ∂radialMeasure E fstar := by
    refine mul_nonneg (mul_nonneg ha_pos.le (sq_nonneg _)) ?_
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_pos_radialMeasure fstar] with r hr
    exact (sphereAverage_sq_mul_radialShrinkageKernel_pos hd hs θ hr).le
  exact sub_nonpos.mp (hbd.trans (mul_nonpos_of_nonneg_of_nonpos hpre_nn hfactor_nonpos))

private lemma integrable_rho_sq_norm {f ρ : ℝ → ℝ}
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) :
    Integrable (fun x : E ↦ ρ (‖x‖ ^ 2)) (sphericalLocationMeasure f (0 : E)) := by
  let ρm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ρ t else ρ 0
  have hm : Measurable (fun x : E ↦ ρ (‖x‖ ^ 2)) := by
    have heq : (fun x : E ↦ ρ (‖x‖ ^ 2)) = fun x : E ↦ ρm (‖x‖ ^ 2) := by ext x; simp [ρm]
    rw [heq]; exact hρ.measurable.comp (by fun_prop)
  refine (hnorm_sq.const_mul (derivWithin ρ (Set.Ici 0) 0)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hρ.nonneg (sq_nonneg _))]
  exact hρ.le_derivWithin_zero_mul (sq_nonneg _)

/-- **Minimaxity of dominating Baranchik estimators (`(0, ∞)` unimodality)**: when the
spherical location density `f` is non-increasing on `(0, ∞)` (`AntitoneOn f (Set.Ioi 0)`), every
Baranchik estimator satisfying `0 < a ≤ additiveCutoff₁ ω f ρ E` is minimax
(`IsMinimaxDetEstimator`) among `AdditiveBalancedIntegrable` estimators. -/
theorem isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitoneOn_Ioi
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω f ρ E) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) :=
  isMinimaxDetEstimator_additiveBalanced_of_weaklyDominates_id_of_antitoneOn_Ioi hω hf hf_anti hρ
    (integrable_rho_sq_norm hnorm_sq hρ)
    (baranchikEstimator_mem_additiveBalancedIntegrable hd hω hf hnorm_sq hinv_norm_sq hρ hs a).1
    (weaklyDominatesUnder_additiveBalancedRisk_baranchik_id hd hω hf hnorm_sq hinv_norm_sq hρ hs
      ha_pos ha_le)

/-- **Minimaxity of dominating Baranchik estimators**: when the spherical location density `f` is
unimodal (`AntitoneOn f (Set.Ici 0)`), every Baranchik estimator satisfying `0 < a ≤
additiveCutoff₁ ω f ρ E` is minimax (`IsMinimaxDetEstimator`) among `AdditiveBalancedIntegrable`
estimators. -/
theorem isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitone
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω f ρ E) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure (E := E) f))
      (AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) :=
  isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitoneOn_Ioi hd hω hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) hnorm_sq hinv_norm_sq hρ hs ha_pos ha_le

private lemma additiveBalancedKernelRisk_deterministic_eq {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hρ : IsAdditiveLossFn ρ) {δ : E → E} (hδm : Measurable δ)
    (hδ : δ ∈ AdditiveBalancedIntegrable ω ρ id id (sphericalLocationMeasure (E := E) f))
    (θ : E) :
    additiveBalancedKernelRisk ω ρ id id (sphericalLocationKernel f hf)
        (Kernel.deterministic δ hδm) θ =
      ENNReal.ofReal (additiveBalancedRisk ω ρ id id (sphericalLocationMeasure f) δ θ) := by
  let ρm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ρ t else ρ 0
  have hρm : Measurable ρm := hρ.measurable
  rw [additiveBalancedKernelRisk_def, sphericalLocationKernel_apply]
  have hdirac : ∀ x : E,
      (∫⁻ d, ENNReal.ofReal (additiveBalancedLoss ω ρ id id θ x d)
        ∂(Kernel.deterministic δ hδm x)) =
      ENNReal.ofReal (additiveBalancedLoss ω ρ id id θ x (δ x)) := fun x ↦ by
    have hm1 : Measurable fun d : E ↦ ENNReal.ofReal (additiveBalancedLoss ω ρ id id θ x d) := by
      have heq : (fun d : E ↦ ENNReal.ofReal (additiveBalancedLoss ω ρ id id θ x d)) =
          fun d : E ↦ ENNReal.ofReal (ω * ρm (‖d - id x‖ ^ 2) +
            (1 - ω) * ρm (‖d - id θ‖ ^ 2)) := by
        ext d; simp [additiveBalancedLoss_def, ρm]
      rw [heq]
      exact (((hρm.comp (by fun_prop)).const_mul ω).add
        ((hρm.comp (by fun_prop)).const_mul (1 - ω))).ennreal_ofReal
    rw [Kernel.deterministic_apply, lintegral_dirac' _ hm1]
  simp_rw [hdirac]
  rw [additiveBalancedRisk_def]
  exact (ofReal_integral_eq_lintegral_ofReal (hδ.2 θ)
    (ae_of_all _ fun x ↦
      additiveBalancedLoss_nonneg hω (fun _ ht ↦ hρ.nonneg ht) id id θ x (δ x))).symm

/-- **Markov-kernel minimaxity of dominating Baranchik estimators (`(0, ∞)` unimodality)**: when
the spherical location density `f` is non-increasing on `(0, ∞)` (`AntitoneOn f (Set.Ioi 0)`),
every Baranchik estimator satisfying `0 < a ≤ additiveCutoff₁ ω f ρ E` minimizes the worst-case
`additiveBalancedKernelRisk` over all Markov kernels `κ : Kernel E E`. -/
theorem iSup_additiveBalancedKernelRisk_baranchik_le_of_antitoneOn_Ioi
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω f ρ E) (κ : Kernel E E) [IsMarkovKernel κ] :
    ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id (sphericalLocationKernel f hf)
        (Kernel.deterministic (baranchikEstimator ω a s)
          (measurable_baranchikEstimator ω a hs)) θ ≤
      ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id (sphericalLocationKernel f hf) κ θ := by
  obtain ⟨hδ_int, hid_int⟩ :=
    baranchikEstimator_mem_additiveBalancedIntegrable hd hω hf hnorm_sq hinv_norm_sq hρ hs a
  have hdom := weaklyDominatesUnder_additiveBalancedRisk_baranchik_id hd hω hf hnorm_sq hinv_norm_sq
    hρ hs ha_pos ha_le
  have hle_id : ∀ θ : E,
      additiveBalancedKernelRisk ω ρ id id (sphericalLocationKernel f hf)
          (Kernel.deterministic (baranchikEstimator ω a s)
            (measurable_baranchikEstimator ω a hs)) θ ≤
        additiveBalancedKernelRisk ω ρ id id (sphericalLocationKernel f hf)
          (Kernel.deterministic id measurable_id) θ := fun θ ↦ by
    rw [additiveBalancedKernelRisk_deterministic_eq hω hf hρ
        (measurable_baranchikEstimator ω a hs) hδ_int θ,
      additiveBalancedKernelRisk_deterministic_eq hω hf hρ measurable_id hid_int θ]
    exact ENNReal.ofReal_le_ofReal (hdom θ)
  have hmin_id :
      IsMinimaxEstimator (fun θ d : E ↦ ENNReal.ofReal (ρ (‖d - id θ‖ ^ 2)))
        (sphericalLocationKernel f hf) (Kernel.deterministic id measurable_id) :=
    isMinimaxEstimator_id_unbalanced_of_antitoneOn_Ioi hf hf_anti hρ.zero
      (fun _ ht ↦ hρ.nonneg ht) hρ.monotoneOn (integrable_rho_sq_norm hnorm_sq hρ)
  exact (iSup_mono hle_id).trans
    (iSup_additiveBalancedKernelRisk_le hω hρ.measurable hρ.zero (fun _ ht ↦ hρ.nonneg ht)
      measurable_id id (sphericalLocationKernel f hf) hmin_id κ)

/-- **Markov-kernel minimaxity of dominating Baranchik estimators**: when the spherical location
density `f` is unimodal (`AntitoneOn f (Set.Ici 0)`), every Baranchik estimator satisfying
`0 < a ≤ additiveCutoff₁ ω f ρ E` minimizes the worst-case `additiveBalancedKernelRisk` over all
Markov kernels `κ : Kernel E E`. -/
theorem iSup_additiveBalancedKernelRisk_baranchik_le_of_antitone
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ρ s : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hρ : IsAdditiveLossFn ρ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₁ ω f ρ E) (κ : Kernel E E) [IsMarkovKernel κ] :
    ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id (sphericalLocationKernel f hf)
        (Kernel.deterministic (baranchikEstimator ω a s)
          (measurable_baranchikEstimator ω a hs)) θ ≤
      ⨆ θ : E, additiveBalancedKernelRisk ω ρ id id (sphericalLocationKernel f hf) κ θ :=
  iSup_additiveBalancedKernelRisk_baranchik_le_of_antitoneOn_Ioi hd hω hf
    (hf_anti.mono Set.Ioi_subset_Ici_self) hnorm_sq hinv_norm_sq hρ hs ha_pos ha_le κ

end Theorem2_1

end Papers.arxiv_2102_13083
