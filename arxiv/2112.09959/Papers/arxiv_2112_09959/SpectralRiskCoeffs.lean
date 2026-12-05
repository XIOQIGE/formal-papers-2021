module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.QuantileRiskCoeffs
public import PaperLib.Probability.Decision.SpectralRiskMeasure

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Quantile.Map

/-!
# Closed-Form Standard Risk Coefficients for Spectral and Kusuoka Risk Measures

Formalization of Section 4.3 (`sec:standard-risk`) Definitions 15–16 and Propositions 10–11 of
Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"*
(`arXiv:2112.09959v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Distortion risk measures (Definition 17, `eq:rep`, Proposition 12) are formalized
in `DistortionRiskCoeffs.lean`.

## Main declarations

1. **Definition 15 (`def:spectral-risk-measure`, `arxiv.tex:748–754`), Proposition 10
   (`proposition:spectral`, `arxiv.tex:760–766, 2028–2030`), and Theorem 5
   (`theorem:meanstd`, `arxiv.tex:640–648`)**:
   `IsAdmissibleSpectrum`, `spectralRiskFamily`, `isLawInvariantFamily_spectralRiskFamily`,
   `isTranslationInvariantRisk_spectralRiskFamily`, `isPosHomogeneousRisk_spectralRiskFamily`,
   `isMonotoneRisk_spectralRiskFamily`, `isConvexRisk_spectralRiskFamily`,
   `isCoherentRisk_spectralRiskFamily`, `isAdmissibleSpectrum_cvarSpectrum`,
   `spectralRiskFamily_cvarSpectrum`, `intrinsicStandardRiskCoeff_spectral_M2`,
   `standardRiskCoeff_spectral_M2`, `standardRiskCoeff_spectral_cvarSpectrum_eq`,
   `worstCaseRisk_linear_gelbrich_spectral_M2`.
2. **Definition 16 (`arxiv.tex:768–772`), Proposition 11 (`proposition:coherent`,
   `arxiv.tex:777–781, 2032–2034`), and Theorem 5 (`theorem:meanstd`, `arxiv.tex:640–648`)**:
   `kusuokaRiskFamily`, `isLawInvariantFamily_kusuokaRiskFamily`,
   `isTranslationInvariantRisk_kusuokaRiskFamily`, `isPosHomogeneousRisk_kusuokaRiskFamily`,
   `isMonotoneRisk_kusuokaRiskFamily`, `isConvexRisk_kusuokaRiskFamily`,
   `isCoherentRisk_kusuokaRiskFamily`, `intrinsicStandardRiskCoeff_kusuoka_M2`,
   `standardRiskCoeff_kusuoka_M2`, `worstCaseRisk_linear_gelbrich_kusuoka_M2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 0. Shared 1D Standardized Projection and Embedding Helpers -/

section Shared1DHelpers

variable {n : ℕ}

private lemma neZero_of_inner_pos {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) : NeZero n :=
  ⟨fun hn ↦ by subst hn; rw [Subsingleton.elim w 0, inner_zero_left] at hw; exact lt_irrefl 0 hw⟩

private def unitBasisE0 [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

private lemma inner_unitBasisE0_self [NeZero n] :
    ⟪(unitBasisE0 (n := n)), unitBasisE0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq]; simp [unitBasisE0]

private lemma inner_unitBasisE0_smul [NeZero n] (t : ℝ) :
    ⟪(unitBasisE0 (n := n)), t • unitBasisE0⟫ = t := by
  rw [inner_smul_right, inner_unitBasisE0_self, mul_one]

private def embedE0 [NeZero n] (ν : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ν.map (fun t : ℝ ↦ t • unitBasisE0)

private lemma embedE0_mem_M2 [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) : embedE0 (n := n) ν ∈ M2 n := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight unitBasisE0
  have hL : (fun t : ℝ ↦ t • unitBasisE0 (n := n)) = L := by ext t i; simp [L]
  refine ⟨isProb_map_meas_of_prob (by fun_prop), ?_⟩
  rw [embedE0, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop), hL]
  exact L.comp_memLp' hν_lp

private lemma embedE0_map_inner [NeZero n] (ν : Measure ℝ) :
    (embedE0 (n := n) ν).map (fun x ↦ ⟪unitBasisE0, x⟫) = ν := by
  rw [embedE0, Measure.map_map (by fun_prop) (by fun_prop),
    show (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪unitBasisE0, x⟫) ∘
      (fun t : ℝ ↦ t • unitBasisE0) = id by ext t; exact inner_unitBasisE0_smul t, Measure.map_id]

private lemma embedE0_integral_inner [NeZero n] (ν : Measure ℝ) :
    ∫ x, ⟪unitBasisE0, x⟫ ∂embedE0 (n := n) ν = ∫ t, t ∂ν := by
  rw [embedE0, integral_map (by fun_prop) (by fun_prop)]
  congr 1; ext t; exact inner_unitBasisE0_smul t

private lemma embedE0_integral_inner_sq [NeZero n] (ν : Measure ℝ) :
    ∫ x, ⟪unitBasisE0, x⟫ ^ 2 ∂embedE0 (n := n) ν = ∫ t, t ^ 2 ∂ν := by
  rw [embedE0, integral_map (by fun_prop) (by fun_prop)]
  congr 1; ext t; rw [inner_unitBasisE0_smul]

private lemma embedE0_covMatrix_ne_zero [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1) :
    TauCeti.covMatrix (embedE0 (n := n) ν) ≠ 0 := by
  have hmean : ∫ x, x ∂embedE0 (n := n) ν = 0 := by
    change ∫ x, id x ∂(embedE0 (n := n) ν) = 0
    rw [embedE0, integral_map (by fun_prop) continuous_id.aestronglyMeasurable]
    simp only [id_eq, integral_smul_const, hm, zero_smul]
  intro hcov0
  have h1 := integral_inner_sub_sq_eq_of_mem_M2 (embedE0_mem_M2 (n := n) hν_lp) unitBasisE0
  simp only [hmean, hcov0, sub_zero, map_zero, LinearMap.zero_apply, inner_zero_right] at h1
  rw [embedE0_integral_inner_sq, hs] at h1; norm_num at h1

private lemma mem_M2_proj_moments {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (v : EuclideanSpace ℝ (Fin n)) (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
    let ν := Q.map (fun x ↦ ⟪v, x⟫)
    IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧ ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 := by
  have _ := hQ.1
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) := by fun_prop
  refine ⟨isProb_map_meas_of_prob hmeas,
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).mpr
      ((innerSL ℝ v).comp_memLp' hQ.2), ?_, ?_⟩
  · change ∫ t, id t ∂(Q.map (fun x ↦ ⟪v, x⟫)) = 0
    rwa [integral_map hmeas.aemeasurable continuous_id.aestronglyMeasurable]
  · rw [integral_map hmeas.aemeasurable (by fun_prop)]; exact hs

private lemma mem_intrinsic_embedE0 [NeZero n] (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    {ν : Measure ℝ} (hνS : embedE0 (n := n) ν ∈ S) (hm : ∫ t, t ∂ν = 0)
    (hs : ∫ t, t ^ 2 ∂ν = 1) :
    R (embedE0 (n := n) ν) (fun x ↦ ⟪unitBasisE0, x⟫) ∈ intrinsicStandardRiskSet S R :=
  ⟨embedE0 (n := n) ν, unitBasisE0, hνS, by rw [embedE0_integral_inner, hm],
    by rw [embedE0_integral_inner_sq, hs], rfl⟩

private def radamacherDist : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ)

private lemma radamacherDist_basic :
    IsProbabilityMeasure radamacherDist ∧ MemLp (id : ℝ → ℝ) 2 radamacherDist ∧
      ∫ t, t ∂radamacherDist = 0 ∧ ∫ t, t ^ 2 ∂radamacherDist = 1 := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hprob : IsProbabilityMeasure radamacherDist := ⟨by
    simp only [radamacherDist, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h12 h12]; norm_num⟩
  have hlp : MemLp (id : ℝ → ℝ) 2 radamacherDist := by
    refine memLp_add_measure.mpr ⟨?_, ?_⟩ <;>
      exact ((memLp_congr_ae ((ae_dirac_iff isClosed_singleton.measurableSet).mpr rfl)).mpr
        (memLp_const _)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hprob, hlp, ?_, ?_⟩ <;>
  · simp only [radamacherDist]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal h12]
    norm_num

private lemma isProbabilityMeasure_volume_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]; norm_num⟩

private lemma integral_sub_one_sq_Ioo {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1))
    (hf1 : ∫ τ in Set.Ioo (0 : ℝ) 1, f τ = 1)
    (hf2 : IntegrableOn (fun τ ↦ f τ ^ 2) (Set.Ioo (0 : ℝ) 1)) :
    ∫ τ in Set.Ioo (0 : ℝ) 1, (f τ - 1) ^ 2 = (∫ τ in Set.Ioo (0 : ℝ) 1, f τ ^ 2) - 1 := by
  have h_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have h_sub : IntegrableOn (fun τ ↦ f τ ^ 2 - 2 * f τ) (Set.Ioo (0 : ℝ) 1) :=
    hf2.sub (hf_int.const_mul 2)
  have h_eq : (fun τ : ℝ ↦ (f τ - 1) ^ 2) = fun τ ↦ (f τ ^ 2 - 2 * f τ) + 1 := by
    ext τ; ring
  rw [h_eq, integral_add h_sub h_one,
    integral_sub hf2 (hf_int.const_mul 2), integral_const_mul, hf1, setIntegral_const,
    Measure.real, Real.volume_Ioo]
  norm_num; ring

private lemma one_le_integral_sq_Ioo {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1))
    (hf1 : ∫ τ in Set.Ioo (0 : ℝ) 1, f τ = 1)
    (hf2 : IntegrableOn (fun τ ↦ f τ ^ 2) (Set.Ioo (0 : ℝ) 1)) :
    1 ≤ ∫ τ in Set.Ioo (0 : ℝ) 1, f τ ^ 2 := by
  have hnn : 0 ≤ ∫ τ in Set.Ioo (0 : ℝ) 1, (f τ - 1) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  linarith [integral_sub_one_sq_Ioo hf_int hf1 hf2]

end Shared1DHelpers

/-! ### 1. Spectral Risk Measures and Proposition 10 (`def:spectral-risk-measure`,
`proposition:spectral`) -/

section SpectralRiskMeasures

variable {n : ℕ}

/-- **Definition 15 (`def:spectral-risk-measure`)**: An admissible spectrum is a right-continuous
risk spectrum on `[0, 1)`, i.e., nonnegative, nondecreasing on `[0, 1)`, unit-normalized on
`(0, 1)`, and right-continuous at every `t ∈ [0, 1)`. -/
@[expose] def IsAdmissibleSpectrum (ψ : ℝ → ℝ) : Prop :=
  ProbabilityTheory.IsRiskSpectrum ψ ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt ψ (Set.Ici t) t

/-- Definitional expansion of `IsAdmissibleSpectrum`. -/
lemma isAdmissibleSpectrum_def (ψ : ℝ → ℝ) :
    IsAdmissibleSpectrum ψ =
      (ProbabilityTheory.IsRiskSpectrum ψ ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt ψ (Set.Ici t) t) :=
  rfl

/-- Characterization of `IsAdmissibleSpectrum`. -/
@[grind =]
lemma isAdmissibleSpectrum_iff {ψ : ℝ → ℝ} :
    IsAdmissibleSpectrum ψ ↔
      ProbabilityTheory.IsRiskSpectrum ψ ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt ψ (Set.Ici t) t :=
  Iff.rfl

/-- Extract `ProbabilityTheory.IsRiskSpectrum` from `IsAdmissibleSpectrum`. -/
lemma IsAdmissibleSpectrum.isRiskSpectrum {ψ : ℝ → ℝ} (hψ : IsAdmissibleSpectrum ψ) :
    ProbabilityTheory.IsRiskSpectrum ψ :=
  hψ.1

/-- Right-continuity of an admissible spectrum on `[0, 1)`. -/
lemma IsAdmissibleSpectrum.continuousWithinAt_Ici {ψ : ℝ → ℝ} (hψ : IsAdmissibleSpectrum ψ)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousWithinAt ψ (Set.Ici t) t :=
  hψ.2 t ht

/-- The constant-one spectrum is admissible. -/
theorem isAdmissibleSpectrum_const_one : IsAdmissibleSpectrum (fun _ ↦ (1 : ℝ)) :=
  ⟨isRiskSpectrum_const_one, fun _ _ ↦ continuousWithinAt_const⟩

/-- Positive non-vacuity witness for `IsAdmissibleSpectrum`. -/
theorem exists_isAdmissibleSpectrum : ∃ ψ : ℝ → ℝ, IsAdmissibleSpectrum ψ :=
  ⟨fun _ ↦ 1, isAdmissibleSpectrum_const_one⟩

/-- Negative witness for `IsAdmissibleSpectrum`. -/
theorem exists_not_isAdmissibleSpectrum : ∃ ψ : ℝ → ℝ, ¬ IsAdmissibleSpectrum ψ :=
  ⟨fun _ ↦ 0, fun h ↦ by
    have h1 := h.isRiskSpectrum.setIntegral_eq_one
    simp at h1⟩

/-- The `CVaR` spectrum `cvarSpectrum (1 - β)` for `β ∈ (0, 1)` is admissible (`arxiv.tex:764`). -/
theorem isAdmissibleSpectrum_cvarSpectrum {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    IsAdmissibleSpectrum (cvarSpectrum (1 - β)) := by
  have h1β : 1 - β ∈ Set.Ico (0 : ℝ) 1 := ⟨(sub_pos.mpr hβ.2).le, sub_lt_self 1 hβ.1⟩
  refine ⟨isRiskSpectrum_cvarSpectrum h1β, fun t ht ↦ ?_⟩
  by_cases hlt : t < 1 - β
  · have hmem : Set.Iio (1 - β) ∈ 𝓝[Set.Ici t] t :=
      nhdsWithin_le_nhds (Iio_mem_nhds hlt)
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hmem] with u hu
      rw [cvarSpectrum_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le_of_gt hu)]
    · rw [cvarSpectrum_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le_of_gt hlt)]
  · have hge : 1 - β ≤ t := not_lt.mp hlt
    have hmem : Set.Ici t ∩ Set.Iio (1 : ℝ) ∈ 𝓝[Set.Ici t] t :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))
    refine (continuousWithinAt_const (b := (1 - (1 - β))⁻¹)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hmem] with u ⟨hut, hu1⟩
      rw [cvarSpectrum_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hge.trans hut, hu1.le⟩ h]
    · rw [cvarSpectrum_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hge, ht.2.le⟩ h]

/-- **Definition 15 (`def:spectral-risk-measure`)**: Spectral risk measure family induced by `ψ`
on `M2 n` (and arbitrary measures on `EuclideanSpace ℝ (Fin n)`). -/
@[expose] def spectralRiskFamily (ψ : ℝ → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  lawInvariantFamilyOfRealRisk fun ν ↦ ProbabilityTheory.spectralRiskMeasure ψ ν

/-- Definitional expansion of `spectralRiskFamily`. -/
lemma spectralRiskFamily_def (ψ : ℝ → ℝ) :
    (spectralRiskFamily (n := n) ψ) =
      lawInvariantFamilyOfRealRisk fun ν ↦ ProbabilityTheory.spectralRiskMeasure ψ ν :=
  rfl

/-- Pointwise evaluation of `spectralRiskFamily`. -/
@[grind =]
lemma spectralRiskFamily_apply (ψ : ℝ → ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    spectralRiskFamily ψ Q ℓ = ProbabilityTheory.spectralRiskMeasure ψ (Q.map ℓ) :=
  rfl

/-- `spectralRiskFamily ψ` is law-invariant on every family of distributions. -/
theorem isLawInvariantFamily_spectralRiskFamily (ψ : ℝ → ℝ)
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set (spectralRiskFamily ψ) :=
  isLawInvariantFamily_ofRealRisk M_set _

/-- `spectralRiskFamily (cvarSpectrum (1 - β))` coincides with `cvarRiskFamily β`
(`arxiv.tex:764`). -/
theorem spectralRiskFamily_cvarSpectrum {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    spectralRiskFamily (cvarSpectrum (1 - β)) Q ℓ = cvarRiskFamily β Q ℓ := by
  have h1β : 1 - β ∈ Set.Ico (0 : ℝ) 1 := ⟨(sub_pos.mpr hβ.2).le, sub_lt_self 1 hβ.1⟩
  rw [spectralRiskFamily_apply, spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall h1β,
    cvarRiskFamily_apply, expectedShortfall_apply, sub_sub_cancel]

private lemma memLp_quantile_of_memLp {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Q] {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) :
    MemLp (Q.map ℓ).quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have _ : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr ‹_›
  have hℓ_map : MemLp (id : ℝ → ℝ) 2 (Q.map ℓ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hℓ.aemeasurable).mpr hℓ
  exact hℓ_map.comp_measurePreserving (Measure.measurePreserving_quantile (Q.map ℓ))

private lemma integrableOn_mul_quantile_of_memLp {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) :
    IntegrableOn (fun t ↦ ψ t * (Q.map ℓ).quantile t) (Set.Ioo (0 : ℝ) 1) := by
  have hψ_lp : MemLp ψ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hψ.integrableOn.aestronglyMeasurable).mpr hψ_sq
  exact hψ_lp.integrable_mul (memLp_quantile_of_memLp hℓ)

/-- Translation invariance of `spectralRiskFamily ψ Q` on `L²(Q)`. -/
theorem isTranslationInvariantRisk_spectralRiskFamily {ψ : ℝ → ℝ} (hψ : IsAdmissibleSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsTranslationInvariantRisk Q (spectralRiskFamily ψ Q) := fun ℓ hℓ c ↦ by
  let ℓ' := hℓ.aemeasurable.mk ℓ
  have hm := hℓ.aemeasurable.measurable_mk
  have hae := hℓ.aemeasurable.ae_eq_mk
  have _ : IsProbabilityMeasure (Q.map ℓ') := isProb_map_meas_of_prob hm
  have hmap_eq : Q.map ℓ = Q.map ℓ' := Measure.map_congr hae
  have h_int : IntegrableOn (fun t ↦ ψ t * (Q.map ℓ').quantile t) (Set.Ioo (0 : ℝ) 1) := by
    rw [← hmap_eq]
    exact integrableOn_mul_quantile_of_memLp hψ.isRiskSpectrum hψ_sq hℓ
  rw [spectralRiskFamily_apply, spectralRiskFamily_apply, hmap_eq,
    Measure.map_congr (hae.mono fun x hx ↦ congrArg (· + c) hx),
    show (fun x ↦ ℓ' x + c) = (fun y : ℝ ↦ y + c) ∘ ℓ' from rfl,
    ← Measure.map_map (by fun_prop) hm]
  exact spectralRiskMeasure_map_add_const hψ.isRiskSpectrum.setIntegral_eq_one h_int c

/-- Positive homogeneity of `spectralRiskFamily ψ Q` on `L²(Q)`. -/
theorem isPosHomogeneousRisk_spectralRiskFamily (ψ : ℝ → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsPosHomogeneousRisk Q (spectralRiskFamily ψ Q) := fun ℓ hℓ c hc ↦ by
  let ℓ' := hℓ.aemeasurable.mk ℓ
  have hm := hℓ.aemeasurable.measurable_mk
  have hae := hℓ.aemeasurable.ae_eq_mk
  have _ : IsProbabilityMeasure (Q.map ℓ') := isProb_map_meas_of_prob hm
  rw [spectralRiskFamily_apply, spectralRiskFamily_apply, Measure.map_congr hae,
    Measure.map_congr (hae.mono fun x hx ↦ congrArg (c * ·) hx),
    show (fun x ↦ c * ℓ' x) = (fun y : ℝ ↦ c * y) ∘ ℓ' from rfl,
    ← Measure.map_map (by fun_prop) hm]
  exact spectralRiskMeasure_map_const_mul ψ (Q.map ℓ') hc

/-- `Q`-monotonicity of `spectralRiskFamily ψ Q` on `L²(Q)`. -/
theorem isMonotoneRisk_spectralRiskFamily {ψ : ℝ → ℝ} (hψ : IsAdmissibleSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsMonotoneRisk Q (spectralRiskFamily ψ Q) := fun ℓ₁ ℓ₂ h₁ h₂ hle ↦ by
  rw [spectralRiskFamily_apply, spectralRiskFamily_apply]
  refine spectralRiskMeasure_mono_of_cdf_le
    (fun _ ht ↦ hψ.isRiskSpectrum.nonneg_of_mem_Ioo ht)
    (integrableOn_mul_quantile_of_memLp hψ.isRiskSpectrum hψ_sq h₁)
    (integrableOn_mul_quantile_of_memLp hψ.isRiskSpectrum hψ_sq h₂)
    fun x ↦ ?_
  have _ : IsProbabilityMeasure (Q.map ℓ₁) :=
    (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (Q.map ℓ₂) :=
    (Measure.isProbabilityMeasure_map_iff h₂.aemeasurable).mpr ‹_›
  rw [cdf_eq_real, cdf_eq_real,
    MeasureTheory.map_measureReal_apply_of_aemeasurable h₂.aemeasurable measurableSet_Iic,
    MeasureTheory.map_measureReal_apply_of_aemeasurable h₁.aemeasurable measurableSet_Iic]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hle] with y hy h2y
  exact hy.trans h2y

private def unifGrid (N : ℕ) (i : Fin (N + 2)) : ℝ := (i : ℝ) / ((N : ℝ) + 1)

private lemma unifGrid_strictMono (N : ℕ) : StrictMono (unifGrid N) := fun _ _ hij ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

private lemma unifGrid_zero (N : ℕ) : unifGrid N 0 = 0 := by simp [unifGrid]

private lemma unifGrid_last (N : ℕ) : unifGrid N (Fin.last (N + 1)) = 1 := by
  simp only [unifGrid, Fin.val_last, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity)

private lemma unifGrid_mem_Ico (N : ℕ) (j : Fin (N + 1)) :
    unifGrid N j.castSucc ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
    (unifGrid_last N) ▸ unifGrid_strictMono N (Fin.castSucc_lt_last j)⟩

private lemma measurable_stepSpectrum {M : ℕ} (t : Fin (M + 2) → ℝ) (σ : Fin (M + 1) → ℝ) :
    Measurable (stepSpectrum t σ) := by
  rw [stepSpectrum_def]
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator measurableSet_Ico

private lemma spectralRiskMeasure_stepSpectrum_convex_le {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ)
    (N : ℕ) {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : MemLp ℓ₁ 2 Q) (h₂ : MemLp ℓ₂ 2 Q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let tN := unifGrid N
    let σN : Fin (N + 1) → ℝ := fun i ↦ ψ (tN i.castSucc)
    spectralRiskMeasure (stepSpectrum tN σN) (Q.map (fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x)) ≤
      t * spectralRiskMeasure (stepSpectrum tN σN) (Q.map ℓ₁) +
        (1 - t) * spectralRiskMeasure (stepSpectrum tN σN) (Q.map ℓ₂) := by
  intro tN σN
  let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x
  have hℓ : MemLp ℓ 2 Q := (h₁.const_mul t).add (h₂.const_mul (1 - t))
  have _ : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (Q.map ℓ₁) :=
    (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (Q.map ℓ₂) :=
    (Measure.isProbabilityMeasure_map_iff h₂.aemeasurable).mpr ‹_›
  have hq : IntegrableOn (Q.map ℓ).quantile (Set.Ioo (0 : ℝ) 1) :=
    (memLp_quantile_of_memLp hℓ).integrable one_le_two
  have hq₁ : IntegrableOn (Q.map ℓ₁).quantile (Set.Ioo (0 : ℝ) 1) :=
    (memLp_quantile_of_memLp h₁).integrable one_le_two
  have hq₂ : IntegrableOn (Q.map ℓ₂).quantile (Set.Ioo (0 : ℝ) 1) :=
    (memLp_quantile_of_memLp h₂).integrable one_le_two
  rw [spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall (unifGrid_strictMono N)
      (unifGrid_zero N) (unifGrid_last N) σN hq,
    spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall (unifGrid_strictMono N)
      (unifGrid_zero N) (unifGrid_last N) σN hq₁,
    spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall (unifGrid_strictMono N)
      (unifGrid_zero N) (unifGrid_last N) σN hq₂]
  have ht_lt : ∀ j : Fin (N + 1), tN j.castSucc < 1 := fun j ↦ (unifGrid_mem_Ico N j).2
  have hσ_nn : ∀ i : Fin (N + 1), 0 ≤ σN i := fun i ↦ hψ.nonneg _ (unifGrid_mem_Ico N i)
  have hσ_mono : Monotone σN := fun i j hij ↦
    hψ.monotoneOn (unifGrid_mem_Ico N i) (unifGrid_mem_Ico N j)
      ((unifGrid_strictMono N).monotone (Fin.castSucc_le_castSucc_iff.mpr hij))
  have hw_nn : ∀ j : Fin (N + 1), 0 ≤ kusuokaWeight tN σN j :=
    kusuokaWeight_nonneg ht_lt hσ_nn hσ_mono
  have hi₁ := h₁.integrable one_le_two
  have hi₂ := h₂.integrable one_le_two
  have hterm : ∀ j : Fin (N + 1),
      expectedShortfall (Q.map ℓ) (tN j.castSucc) ≤
        t * expectedShortfall (Q.map ℓ₁) (tN j.castSucc) +
          (1 - t) * expectedShortfall (Q.map ℓ₂) (tN j.castSucc) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      dsimp only [tN]
      rw [Fin.castSucc_zero, unifGrid_zero, expectedShortfall_zero, expectedShortfall_zero,
        expectedShortfall_zero]
      change (∫ y, id y ∂(Q.map ℓ)) ≤
        t * (∫ y, id y ∂(Q.map ℓ₁)) + (1 - t) * (∫ y, id y ∂(Q.map ℓ₂))
      rw [integral_map hℓ.aemeasurable continuous_id.aestronglyMeasurable,
        integral_map h₁.aemeasurable continuous_id.aestronglyMeasurable,
        integral_map h₂.aemeasurable continuous_id.aestronglyMeasurable]
      dsimp only [id_eq, ℓ]
      rw [integral_add (hi₁.const_mul t) (hi₂.const_mul (1 - t)), integral_const_mul,
        integral_const_mul]
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      have hβ : tN j.castSucc ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (Nat.cast_pos.mpr hj_pos) (by positivity), ht_lt j⟩
      have hℓ_add : ℓ = (fun x ↦ t * ℓ₁ x) + (fun x ↦ (1 - t) * ℓ₂ x) := rfl
      rw [← rvExpectedShortfall_apply, ← rvExpectedShortfall_apply, ← rvExpectedShortfall_apply,
        hℓ_add]
      exact (rvExpectedShortfall_add_le hβ (hi₁.const_mul t) (hi₂.const_mul (1 - t))).trans_eq
        (by rw [rvExpectedShortfall_const_mul_of_nonneg hβ hi₁ ht.1,
          rvExpectedShortfall_const_mul_of_nonneg hβ hi₂ (sub_nonneg.mpr ht.2)])
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc kusuokaWeight tN σN j * expectedShortfall (Q.map ℓ) (tN j.castSucc)
      ≤ kusuokaWeight tN σN j *
          (t * expectedShortfall (Q.map ℓ₁) (tN j.castSucc) +
            (1 - t) * expectedShortfall (Q.map ℓ₂) (tN j.castSucc)) :=
        mul_le_mul_of_nonneg_left (hterm j) (hw_nn j)
    _ = t * (kusuokaWeight tN σN j * expectedShortfall (Q.map ℓ₁) (tN j.castSucc)) +
          (1 - t) * (kusuokaWeight tN σN j * expectedShortfall (Q.map ℓ₂) (tN j.castSucc)) := by
        ring

private lemma exists_mem_unifGrid_Ico (N : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ i : Fin (N + 1), u ∈ Set.Ico (unifGrid N i.castSucc) (unifGrid N i.succ) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlt : u * ((N : ℝ) + 1) < (N : ℝ) + 1 := by nlinarith [hu.2]
  have hk_lt : Nat.floor (u * ((N : ℝ) + 1)) < N + 1 := by
    rw [Nat.floor_lt (mul_nonneg hu.1.le hN.le)]
    simpa only [Nat.cast_add, Nat.cast_one] using hlt
  refine ⟨⟨Nat.floor (u * ((N : ℝ) + 1)), hk_lt⟩, ?_, ?_⟩
  · simp only [unifGrid, Fin.val_castSucc]
    exact (div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg hu.1.le hN.le))
  · simp only [unifGrid, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact (lt_div_iff₀ hN).mpr (Nat.lt_floor_add_one _)

private lemma ae_continuousAt_of_isRiskSpectrum {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ) :
    ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ContinuousAt ψ u := by
  let b : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hk (by positivity)),
      sub_lt_self 1 (by positivity)⟩
  let ψ_clip : ℕ → ℝ → ℝ := fun k u ↦ if u < 0 then ψ 0 else if u ≤ b k then ψ u else ψ (b k)
  have hclip_mono : ∀ k : ℕ, Monotone (ψ_clip k) := fun k x y hxy ↦ by
    by_cases hx0 : x < 0
    · by_cases hy0 : y < 0
      · simp [ψ_clip, hx0, hy0]
      · by_cases hyb : y ≤ b k
        · simp only [ψ_clip, hx0, ↓reduceIte, hy0, hyb]
          exact hψ.monotoneOn ⟨le_rfl, zero_lt_one⟩ ⟨not_lt.mp hy0, hyb.trans_lt (hb_mem k).2⟩
            (not_lt.mp hy0)
        · simp only [ψ_clip, hx0, ↓reduceIte, hy0, hyb]
          exact hψ.monotoneOn ⟨le_rfl, zero_lt_one⟩ (hb_mem k) (hb_mem k).1
    · have hy0 : ¬ y < 0 := not_lt.mpr ((not_lt.mp hx0).trans hxy)
      by_cases hxb : x ≤ b k
      · by_cases hyb : y ≤ b k
        · simp only [ψ_clip, hx0, ↓reduceIte, hxb, hy0, hyb]
          exact hψ.monotoneOn ⟨not_lt.mp hx0, hxb.trans_lt (hb_mem k).2⟩
            ⟨not_lt.mp hy0, hyb.trans_lt (hb_mem k).2⟩ hxy
        · simp only [ψ_clip, hx0, ↓reduceIte, hxb, hy0, hyb]
          exact hψ.monotoneOn ⟨not_lt.mp hx0, hxb.trans_lt (hb_mem k).2⟩ (hb_mem k) hxb
      · have hyb : ¬ y ≤ b k := fun h ↦ hxb (hxy.trans h)
        simp [ψ_clip, hx0, hxb, hy0, hyb]
  have hnull : volume (⋃ k : ℕ, {u : ℝ | ¬ ContinuousAt (ψ_clip k) u}) = 0 :=
    measure_iUnion_null fun k ↦ (hclip_mono k).countable_not_continuousAt.measure_zero volume
  have hae_cont : ∀ᵐ u ∂volume, ∀ k : ℕ, ContinuousAt (ψ_clip k) u := by
    rw [ae_iff]
    convert hnull using 2
    ext u
    simp only [Set.mem_ofPred_eq, not_forall, Set.mem_iUnion]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_cont] with u hu hcont
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hu.2)
  have hub : u < b k := by
    have hdiv : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp [b]; linarith
  refine (hcont k).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hub] with v hv
  dsimp only [ψ_clip]
  rw [ite_eq_right_iff.mpr (fun (h : v < 0) ↦ absurd hv.1 h.not_gt),
    ite_eq_left_iff.mpr (fun (h : ¬ v ≤ b k) ↦ absurd hv.2.le h)]

private lemma tendsto_stepSpectrum_of_continuousAt {ψ : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hcont : ContinuousAt ψ u) :
    Tendsto (fun N : ℕ ↦
      stepSpectrum (unifGrid N) (fun j ↦ ψ (unifGrid N j.castSucc)) u)
      atTop (𝓝 (ψ u)) := by
  have hidx : ∀ N : ℕ, ∃ i : Fin (N + 1),
      u ∈ Set.Ico (unifGrid N i.castSucc) (unifGrid N i.succ) := fun N ↦
    exists_mem_unifGrid_Ico N hu
  choose idx hidx using hidx
  let x : ℕ → ℝ := fun N ↦ unifGrid N (idx N).castSucc
  have hx_eq : ∀ N : ℕ,
      stepSpectrum (unifGrid N) (fun j ↦ ψ (unifGrid N j.castSucc)) u = ψ (x N) := fun N ↦
    stepSpectrum_eq_of_mem_Ico (unifGrid_strictMono N) (unifGrid_last N) _ (hidx N)
  simp_rw [hx_eq]
  have hlow : ∀ N : ℕ, u - 1 / ((N : ℝ) + 1) ≤ x N := fun N ↦ by
    have hsucc : unifGrid N (idx N).succ = x N + 1 / ((N : ℝ) + 1) := by
      simp only [x, unifGrid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    linarith [(hidx N).2]
  have hhigh : ∀ N : ℕ, x N ≤ u := fun N ↦ (hidx N).1
  have ht0 : Tendsto (fun N : ℕ ↦ u - 1 / ((N : ℝ) + 1)) atTop (𝓝 u) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
  exact hcont.tendsto.comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds hlow hhigh)

private lemma tendsto_spectralRiskMeasure_stepSpectrum {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {X : EuclideanSpace ℝ (Fin n) → ℝ} (hX : MemLp X 2 Q) :
    Tendsto (fun N : ℕ ↦
      spectralRiskMeasure (stepSpectrum (unifGrid N) (fun j ↦ ψ (unifGrid N j.castSucc)))
        (Q.map X))
      atTop (𝓝 (spectralRiskMeasure ψ (Q.map X))) := by
  simp_rw [spectralRiskMeasure_apply]
  refine tendsto_integral_of_dominated_convergence
    (F := fun N u ↦ stepSpectrum (unifGrid N) (fun j ↦ ψ (unifGrid N j.castSucc)) u *
      (Q.map X).quantile u)
    (fun u ↦ |ψ u * (Q.map X).quantile u|)
    (fun N ↦ ((measurable_stepSpectrum (unifGrid N) _).mul
      (Measure.measurable_quantile (Q.map X))).aestronglyMeasurable)
    (integrableOn_mul_quantile_of_memLp hψ hψ_sq hX).norm
    (fun N ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨i, hi⟩ := exists_mem_unifGrid_Ico N hu
    have hstep : stepSpectrum (unifGrid N) (fun j ↦ ψ (unifGrid N j.castSucc)) u =
        ψ (unifGrid N i.castSucc) :=
      stepSpectrum_eq_of_mem_Ico (unifGrid_strictMono N) (unifGrid_last N) _ hi
    have h0 : 0 ≤ stepSpectrum (unifGrid N) (fun j ↦ ψ (unifGrid N j.castSucc)) u := by
      rw [hstep]; exact hψ.nonneg _ (unifGrid_mem_Ico N i)
    have hle : stepSpectrum (unifGrid N) (fun j ↦ ψ (unifGrid N j.castSucc)) u ≤ ψ u := by
      rw [hstep]
      exact hψ.monotoneOn (unifGrid_mem_Ico N i) ⟨hu.1.le, hu.2⟩ hi.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0,
      abs_of_nonneg (hψ.nonneg_of_mem_Ioo hu)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_continuousAt_of_isRiskSpectrum hψ]
      with u hu hcont
    exact (tendsto_stepSpectrum_of_continuousAt hu hcont).mul_const _

/-- Convexity of `spectralRiskFamily ψ Q` on `L²(Q)`. -/
theorem isConvexRisk_spectralRiskFamily {ψ : ℝ → ℝ} (hψ : IsAdmissibleSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsConvexRisk Q (spectralRiskFamily ψ Q) := fun ℓ₁ ℓ₂ h₁ h₂ t ht ↦ by
  let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x
  have hℓ : MemLp ℓ 2 Q := (h₁.const_mul t).add (h₂.const_mul (1 - t))
  have ht_lhs := tendsto_spectralRiskMeasure_stepSpectrum hψ.isRiskSpectrum hψ_sq hℓ
  have ht_rhs :=
    ((tendsto_spectralRiskMeasure_stepSpectrum hψ.isRiskSpectrum hψ_sq h₁).const_mul t).add
      ((tendsto_spectralRiskMeasure_stepSpectrum hψ.isRiskSpectrum hψ_sq h₂).const_mul (1 - t))
  exact le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun N ↦
    spectralRiskMeasure_stepSpectrum_convex_le hψ.isRiskSpectrum N h₁ h₂ ht

/-- Coherence of `spectralRiskFamily ψ Q` on `L²(Q)` (`IsCoherentRisk`). -/
theorem isCoherentRisk_spectralRiskFamily {ψ : ℝ → ℝ} (hψ : IsAdmissibleSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsCoherentRisk Q (spectralRiskFamily ψ Q) :=
  ⟨isTranslationInvariantRisk_spectralRiskFamily hψ hψ_sq Q,
    isPosHomogeneousRisk_spectralRiskFamily ψ Q,
    isMonotoneRisk_spectralRiskFamily hψ hψ_sq Q,
    isConvexRisk_spectralRiskFamily hψ hψ_sq Q⟩

private lemma spectral_upper_1D {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_lp : MemLp (id : ℝ → ℝ) 2 ν)
    (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1) :
    spectralRiskMeasure ψ ν ≤ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) := by
  have _ := isProbabilityMeasure_volume_Ioo_zero_one
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hmp : MeasurePreserving ν.quantile μ₀ ν := Measure.measurePreserving_quantile ν
  have hq_lp : MemLp ν.quantile 2 μ₀ := hν_lp.comp_measurePreserving hmp
  have hq_mean : ∫ u, ν.quantile u ∂μ₀ = 0 := by
    rw [Measure.setIntegral_quantile_eq_integral, hm]
  have hq_sq : ∫ u, ν.quantile u ^ 2 ∂μ₀ = 1 := by
    have hmap := hmp.map_eq
    conv_rhs => rw [← hs, ← hmap]
    exact (integral_map (Measure.measurable_quantile ν).aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm
  have hψ_lp : MemLp ψ 2 μ₀ :=
    (memLp_two_iff_integrable_sq hψ.integrableOn.aestronglyMeasurable).mpr hψ_sq
  have hg_lp : MemLp (fun τ ↦ ψ τ - 1) 2 μ₀ := hψ_lp.sub (memLp_const 1)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg_lp hq_lp
  have hcross : ∫ u, (ψ u - 1) * ν.quantile u ∂μ₀ = spectralRiskMeasure ψ ν := by
    have hsub : (fun u ↦ (ψ u - 1) * ν.quantile u) = fun u ↦ ψ u * ν.quantile u - ν.quantile u := by
      ext u; ring
    have hprod_int : Integrable (fun u ↦ ψ u * ν.quantile u) μ₀ := hψ_lp.integrable_mul hq_lp
    rw [hsub, integral_sub hprod_int (hq_lp.integrable one_le_two), hq_mean, sub_zero,
      spectralRiskMeasure_apply]
  rw [hcross, hq_sq, mul_one,
    integral_sub_one_sq_Ioo hψ.integrableOn hψ.setIntegral_eq_one hψ_sq] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private lemma exists_standardized_attainment_spectral {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1)) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧
      ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 ∧
      spectralRiskMeasure ψ ν = Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) := by
  have _ := isProbabilityMeasure_volume_Ioo_zero_one
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  set I := ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2
  set v := Real.sqrt (I - 1)
  have hψ_lp : MemLp ψ 2 μ₀ :=
    (memLp_two_iff_integrable_sq hψ.integrableOn.aestronglyMeasurable).mpr hψ_sq
  have hI1 : 0 ≤ I - 1 :=
    sub_nonneg.mpr (one_le_integral_sq_Ioo hψ.integrableOn hψ.setIntegral_eq_one hψ_sq)
  rcases eq_or_lt_of_le hI1 with h0 | hv_pos
  · have hv0 : v = 0 := by simp [v, ← h0]
    obtain ⟨hprob, hlp, hm, hs⟩ := radamacherDist_basic
    have hsq_int : Integrable (fun τ ↦ (ψ τ - 1) ^ 2) μ₀ :=
      (hψ_lp.sub (memLp_const 1)).integrable_sq
    have hae : (fun τ ↦ (ψ τ - 1) ^ 2) =ᵐ[μ₀] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp
        ((integral_sub_one_sq_Ioo hψ.integrableOn hψ.setIntegral_eq_one hψ_sq).trans h0.symm)
    have hψ1 : ψ =ᵐ[μ₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae] with τ hτ
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hτ)
    refine ⟨radamacherDist, hprob, hlp, hm, hs, ?_⟩
    rw [spectralRiskMeasure_apply, hv0]
    have hcongr : (fun τ ↦ ψ τ * radamacherDist.quantile τ) =ᵐ[μ₀] radamacherDist.quantile := by
      filter_upwards [hψ1] with τ hτ; rw [hτ, one_mul]
    rw [integral_congr_ae hcongr, Measure.setIntegral_quantile_eq_integral, hm]
  · have hv : 0 < v := Real.sqrt_pos.mpr hv_pos
    let f : ℝ → ℝ := fun τ ↦ (ψ τ - 1) / v
    let ν : Measure ℝ := μ₀.map f
    have hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (hψ.monotoneOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy) 1) hv.le
    have h_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hf_int : Integrable f μ₀ := (hψ.integrableOn.sub h_one).div_const v
    have hf_meas : AEMeasurable f μ₀ := hf_int.aestronglyMeasurable.aemeasurable
    have hprob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hf_meas MeasurableSet.univ]; simp⟩
    have hf_lp : MemLp f 2 μ₀ := by
      have hfm : f = fun τ ↦ v⁻¹ * (ψ τ - 1) := by ext τ; simp [f, div_eq_inv_mul]
      rw [hfm]; exact (hψ_lp.sub (memLp_const 1)).const_mul v⁻¹
    have hν_lp : MemLp (id : ℝ → ℝ) 2 ν :=
      (memLp_map_measure_iff aestronglyMeasurable_id hf_meas).mpr hf_lp
    have hm : ∫ t, t ∂ν = 0 := by
      change ∫ t, id t ∂(μ₀.map f) = 0
      rw [integral_map hf_meas continuous_id.aestronglyMeasurable]
      simp only [id_eq, f]
      rw [integral_div, integral_sub hψ.integrableOn h_one, hψ.setIntegral_eq_one,
        setIntegral_const, Measure.real, Real.volume_Ioo]
      norm_num
    have hs : ∫ t, t ^ 2 ∂ν = 1 := by
      rw [integral_map hf_meas (continuous_pow 2).aestronglyMeasurable]
      have hsq : (fun τ ↦ f τ ^ 2) = fun τ ↦ (ψ τ - 1) ^ 2 / v ^ 2 := by
        ext τ; dsimp only [f]; ring
      rw [hsq, integral_div,
        integral_sub_one_sq_Ioo hψ.integrableOn hψ.setIntegral_eq_one hψ_sq,
        Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
    have hq_ae : ν.quantile =ᵐ[μ₀] f := Measure.quantile_map_volume_Ioo_ae hf_mono
    have hval : spectralRiskMeasure ψ ν = v := by
      rw [spectralRiskMeasure_apply,
        integral_congr_ae (hq_ae.mono fun τ hτ ↦ congrArg (ψ τ * ·) hτ)]
      have h_id : (fun τ ↦ ψ τ * f τ) = fun τ ↦ (ψ τ ^ 2 - ψ τ) / v := by
        ext τ; dsimp only [f]; ring
      rw [h_id, integral_div, integral_sub hψ_sq hψ.integrableOn, hψ.setIntegral_eq_one,
        show v = Real.sqrt (I - 1) from rfl, div_eq_iff hv.ne', ← sq,
        Real.sq_sqrt hv_pos.le]
    exact ⟨ν, hprob, hν_lp, hm, hs, hval⟩

/-- **Proposition 10 (`proposition:spectral`) — Intrinsic formula**:
for any square-integrable admissible spectrum `ψ` and `n ≥ 1`,
`intrinsicStandardRiskCoeff (M2 n) (spectralRiskFamily ψ) = √(∫_{Ioo 0 1} ψ(τ)² dτ - 1)`. -/
theorem intrinsicStandardRiskCoeff_spectral_M2 [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1)) :
    intrinsicStandardRiskCoeff (M2 n) (spectralRiskFamily ψ) =
      Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) := by
  obtain ⟨ν, _, hlp, hm, hs, hval⟩ :=
    exists_standardized_attainment_spectral hψ.isRiskSpectrum hψ_sq
  have hmem := mem_intrinsic_embedE0 (M2 n) (spectralRiskFamily ψ)
    (embedE0_mem_M2 (n := n) hlp) hm hs
  rw [spectralRiskFamily_apply, embedE0_map_inner, hval] at hmem
  have hub : ∀ val ∈ intrinsicStandardRiskSet (M2 n) (spectralRiskFamily ψ),
      val ≤ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) := by
    rintro _ ⟨Q, v, hQ, hm', hs', rfl⟩
    obtain ⟨_, hlp', hm'', hs''⟩ := mem_M2_proj_moments hQ v hm' hs'
    rw [spectralRiskFamily_apply]
    exact spectral_upper_1D hψ.isRiskSpectrum hψ_sq hlp' hm'' hs''
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- **Proposition 10 (`proposition:spectral`) — Parameter-dependent form**. -/
theorem standardRiskCoeff_spectral_M2 {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (M2 n) (spectralRiskFamily ψ) μ S₀ w =
      Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs⟩ := radamacherDist_basic
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_M2 n)
      ⟨embedE0 radamacherDist, embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_spectralRiskFamily ψ (M2 n)) μ hS₀ hw,
    intrinsicStandardRiskCoeff_spectral_M2 hψ hψ_sq]

/-- Confirming the `CVaR` formula from Proposition 10 (`arxiv.tex:764`): for `β ∈ (0, 1)`,
`standardRiskCoeff (M2 n) (spectralRiskFamily (cvarSpectrum (1 - β))) μ S₀ w = √((1 - β) / β)`. -/
theorem standardRiskCoeff_spectral_cvarSpectrum_eq {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (M2 n) (spectralRiskFamily (cvarSpectrum (1 - β))) μ S₀ w =
      Real.sqrt ((1 - β) / β) := by
  have h1β : 1 - β ∈ Set.Ico (0 : ℝ) 1 := ⟨(sub_pos.mpr hβ.2).le, sub_lt_self 1 hβ.1⟩
  have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ 1 - β := by rw [ae_iff]; simp
  have hae : ∀ᵐ τ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      cvarSpectrum (1 - β) τ ^ 2 =
        (Set.Ioo (1 - β) 1).indicator (fun _ ↦ β⁻¹ ^ 2) τ := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioo] with τ hτne hτ
    by_cases hlt : 1 - β < τ
    · have hmem : τ ∈ Set.Ioo (1 - β) 1 := ⟨hlt, hτ.2⟩
      simp [cvarSpectrum_apply, hlt.le, hτ.2.le, Set.indicator_of_mem hmem]
    · have hnot : ¬ (1 - β ≤ τ) := fun hle ↦ hlt (lt_of_le_of_ne hle hτne.symm)
      simp [cvarSpectrum_apply, hnot,
        Set.indicator_of_notMem (fun h : τ ∈ Set.Ioo (1 - β) 1 ↦ hlt h.1)]
  have hint_ind : IntegrableOn ((Set.Ioo (1 - β) 1).indicator (fun _ ↦ β⁻¹ ^ 2))
      (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_const (by simp)).indicator measurableSet_Ioo
  have hsq_int : IntegrableOn (fun τ ↦ cvarSpectrum (1 - β) τ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    hint_ind.congr_fun_ae (Filter.EventuallyEq.symm hae)
  have hval : ∫ τ in Set.Ioo (0 : ℝ) 1, cvarSpectrum (1 - β) τ ^ 2 = β⁻¹ := by
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo h1β.1 le_rfl), setIntegral_const, Measure.real,
      Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal hβ.1.le, smul_eq_mul]
    field_simp [hβ.1.ne']
  rw [standardRiskCoeff_spectral_M2 (isAdmissibleSpectrum_cvarSpectrum hβ) hsq_int μ hS₀ hw,
    hval]
  congr 1; field_simp [hβ.1.ne']

/-- **Theorem 5 (`theorem:meanstd`) instantiated for `spectralRiskFamily ψ`** on `M2 n`
(`n ≥ 1`): explicit closed-form Gelbrich worst-case spectral risk of a linear portfolio loss
`-⟪w, ξ⟫`. -/
theorem worstCaseRisk_linear_gelbrich_spectral_M2 [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ spectralRiskFamily ψ Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      -⟪μHat, w⟫ +
        Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) *
          Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) * ‖w‖ := by
  obtain ⟨_, hlp, hm, hs⟩ := radamacherDist_basic
  have hbdd : BddAbove (intrinsicStandardRiskSet (M2 n) (spectralRiskFamily ψ)) := by
    refine ⟨Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1), ?_⟩
    rintro _ ⟨Q, v, hQ, hm', hs', rfl⟩
    obtain ⟨_, hlp', hm'', hs''⟩ := mem_M2_proj_moments hQ v hm' hs'
    rw [spectralRiskFamily_apply]
    exact spectral_upper_1D hψ.isRiskSpectrum hψ_sq hlp' hm'' hs''
  have hwg := worstCaseRisk_linear_gelbrich (isStableAmbiguitySet_M2 n)
    ⟨embedE0 radamacherDist, embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
    (isLawInvariantFamily_spectralRiskFamily ψ (M2 n))
    (fun Q hQ ↦ have _ := hQ.1
      ⟨isTranslationInvariantRisk_spectralRiskFamily hψ hψ_sq Q,
        isPosHomogeneousRisk_spectralRiskFamily ψ Q⟩)
    hbdd (by rw [intrinsicStandardRiskCoeff_spectral_M2 hψ hψ_sq]; exact Real.sqrt_nonneg _)
    hρ μHat hSHat w
  have h1 : 1 ≤ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2 :=
    one_le_integral_sq_Ioo hψ.isRiskSpectrum.integrableOn
      hψ.isRiskSpectrum.setIntegral_eq_one hψ_sq
  rw [intrinsicStandardRiskCoeff_spectral_M2 hψ hψ_sq,
    Real.sq_sqrt (sub_nonneg.mpr h1), add_sub_cancel] at hwg
  exact hwg

end SpectralRiskMeasures

/-! ### 2. Kusuoka Representation and Proposition 11 (`proposition:coherent`) -/

section KusuokaRepresentation

variable {n : ℕ}

/-- **Definition 16**: Risk measure family admitting a Kusuoka representation induced by a set `Ψ`
of admissible spectra. -/
@[expose] def kusuokaRiskFamily (Ψ : Set (ℝ → ℝ)) :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  lawInvariantFamilyOfRealRisk
    fun ν ↦ sSup ((fun ψ ↦ ProbabilityTheory.spectralRiskMeasure ψ ν) '' Ψ)

/-- Definitional expansion of `kusuokaRiskFamily`. -/
lemma kusuokaRiskFamily_def (Ψ : Set (ℝ → ℝ)) :
    (kusuokaRiskFamily (n := n) Ψ) =
      lawInvariantFamilyOfRealRisk
        fun ν ↦ sSup ((fun ψ ↦ ProbabilityTheory.spectralRiskMeasure ψ ν) '' Ψ) :=
  rfl

/-- Pointwise evaluation of `kusuokaRiskFamily`. -/
@[grind =]
lemma kusuokaRiskFamily_apply (Ψ : Set (ℝ → ℝ)) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    kusuokaRiskFamily Ψ Q ℓ = sSup ((fun ψ ↦ spectralRiskFamily ψ Q ℓ) '' Ψ) :=
  rfl

/-- `kusuokaRiskFamily Ψ` is law-invariant on every family of distributions. -/
theorem isLawInvariantFamily_kusuokaRiskFamily (Ψ : Set (ℝ → ℝ))
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set (kusuokaRiskFamily Ψ) :=
  isLawInvariantFamily_ofRealRisk M_set _

private lemma abs_spectralRiskFamily_sub_integral_le {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) :
    |spectralRiskFamily ψ Q ℓ - ∫ x, ℓ x ∂Q| ≤
      Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) * Real.sqrt (Var[ℓ; Q]) := by
  have _ := isProbabilityMeasure_volume_Ioo_zero_one
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ := Q.map ℓ
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr ‹_›
  set m := ∫ x, ℓ x ∂Q
  have hm_map : ∫ y, y ∂μ = m :=
    integral_map hℓ.aemeasurable continuous_id.aestronglyMeasurable
  have hmp := Measure.measurePreserving_quantile μ
  have hq_lp : MemLp μ.quantile 2 μ₀ := memLp_quantile_of_memLp hℓ
  have hq_int : Integrable μ.quantile μ₀ := hq_lp.integrable one_le_two
  have hq_mean : ∫ u, μ.quantile u ∂μ₀ = m := by
    rw [Measure.setIntegral_quantile_eq_integral, hm_map]
  have hψ_lp : MemLp ψ 2 μ₀ :=
    (memLp_two_iff_integrable_sq hψ.integrableOn.aestronglyMeasurable).mpr hψ_sq
  have hg_lp : MemLp (fun τ ↦ ψ τ - 1) 2 μ₀ := hψ_lp.sub (memLp_const 1)
  have hqm_lp : MemLp (fun u ↦ μ.quantile u - m) 2 μ₀ := hq_lp.sub (memLp_const m)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg_lp hqm_lp
  have hcross : ∫ u, (ψ u - 1) * (μ.quantile u - m) ∂μ₀ = spectralRiskFamily ψ Q ℓ - m := by
    have hprod_int : Integrable (fun u ↦ ψ u * μ.quantile u) μ₀ := hψ_lp.integrable_mul hq_lp
    have hψm_int : Integrable (fun u ↦ m * ψ u) μ₀ := hψ.integrableOn.const_mul m
    have hqm_int : Integrable (fun u ↦ μ.quantile u - m) μ₀ := hq_int.sub (integrable_const m)
    have hexp : (fun u ↦ (ψ u - 1) * (μ.quantile u - m)) =
        fun u ↦ (ψ u * μ.quantile u - m * ψ u) - (μ.quantile u - m) := by ext u; ring
    have hsub_int : Integrable (fun u ↦ ψ u * μ.quantile u - m * ψ u) μ₀ :=
      hprod_int.sub hψm_int
    rw [hexp, integral_sub hsub_int hqm_int, integral_sub hprod_int hψm_int,
      integral_sub hq_int (integrable_const m), integral_const_mul, hψ.setIntegral_eq_one,
      mul_one, hq_mean, integral_const, probReal_univ, one_smul, sub_self, sub_zero,
      spectralRiskFamily_apply, spectralRiskMeasure_apply]
  have hq_var : ∫ u, (μ.quantile u - m) ^ 2 ∂μ₀ = Var[ℓ; Q] := by
    rw [variance_eq_integral hℓ.aemeasurable]
    have h1 : ∫ u, (μ.quantile u - m) ^ 2 ∂μ₀ = ∫ y, (y - m) ^ 2 ∂μ := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map (Measure.measurable_quantile μ).aemeasurable
        ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable).symm
    rw [h1]
    exact integral_map hℓ.aemeasurable
      ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
  rw [hcross, hq_var, integral_sub_one_sq_Ioo hψ.integrableOn hψ.setIntegral_eq_one hψ_sq] at hcs
  have hI1 : 0 ≤ (∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1 :=
    sub_nonneg.mpr (one_le_integral_sq_Ioo hψ.integrableOn hψ.setIntegral_eq_one hψ_sq)
  exact (Real.abs_le_sqrt hcs).trans_eq (Real.sqrt_mul hI1 _)

private lemma bddAbove_spectralRiskFamily_image {Ψ : Set (ℝ → ℝ)}
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ))
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) :
    BddAbove ((fun ψ ↦ spectralRiskFamily ψ Q ℓ) '' Ψ) := by
  obtain ⟨M, hM⟩ := hΨ_bdd
  refine ⟨(∫ x, ℓ x ∂Q) + Real.sqrt (M - 1) * Real.sqrt (Var[ℓ; Q]), ?_⟩
  rintro _ ⟨ψ, hψ_mem, rfl⟩
  have h1 := (abs_le.mp (abs_spectralRiskFamily_sub_integral_le
    (hΨ ψ hψ_mem).1.isRiskSpectrum (hΨ ψ hψ_mem).2 hℓ)).2
  have h2 : Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) ≤ Real.sqrt (M - 1) :=
    Real.sqrt_le_sqrt (sub_le_sub_right (hM ⟨ψ, hψ_mem, rfl⟩) 1)
  nlinarith [Real.sqrt_nonneg (Var[ℓ; Q])]

/-- Translation invariance of `kusuokaRiskFamily Ψ Q` on `L²(Q)`. -/
theorem isTranslationInvariantRisk_kusuokaRiskFamily {Ψ : Set (ℝ → ℝ)}
    (hΨ_ne : Ψ.Nonempty)
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsTranslationInvariantRisk Q (kusuokaRiskFamily Ψ Q) := fun ℓ hℓ c ↦ by
  have hbdd_ℓ := bddAbove_spectralRiskFamily_image hΨ hΨ_bdd hℓ
  have hbdd_ℓc := bddAbove_spectralRiskFamily_image hΨ hΨ_bdd (hℓ.add (memLp_const c))
  rw [kusuokaRiskFamily_apply, kusuokaRiskFamily_apply]
  refine le_antisymm (csSup_le (hΨ_ne.image _) ?_) (le_sub_iff_add_le.mp (csSup_le (hΨ_ne.image _)
    ?_))
  · rintro _ ⟨ψ, hψ_mem, rfl⟩
    dsimp only
    rw [isTranslationInvariantRisk_spectralRiskFamily (hΨ ψ hψ_mem).1 (hΨ ψ hψ_mem).2 Q ℓ hℓ c]
    exact (by linarith [le_csSup hbdd_ℓ ⟨ψ, hψ_mem, rfl⟩] :
      spectralRiskFamily ψ Q ℓ + c ≤ sSup ((fun ψ ↦ spectralRiskFamily ψ Q ℓ) '' Ψ) + c)
  · rintro _ ⟨ψ, hψ_mem, rfl⟩
    dsimp only
    rw [le_sub_iff_add_le,
      ← isTranslationInvariantRisk_spectralRiskFamily (hΨ ψ hψ_mem).1 (hΨ ψ hψ_mem).2 Q ℓ hℓ c]
    exact le_csSup hbdd_ℓc ⟨ψ, hψ_mem, rfl⟩

open scoped Pointwise in
/-- Positive homogeneity of `kusuokaRiskFamily Ψ Q` on `L²(Q)`. -/
theorem isPosHomogeneousRisk_kusuokaRiskFamily (Ψ : Set (ℝ → ℝ))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsPosHomogeneousRisk Q (kusuokaRiskFamily Ψ Q) := fun ℓ hℓ c hc ↦ by
  rw [kusuokaRiskFamily_apply, kusuokaRiskFamily_apply]
  have himg : (fun ψ ↦ spectralRiskFamily ψ Q (fun x ↦ c * ℓ x)) '' Ψ =
      c • ((fun ψ ↦ spectralRiskFamily ψ Q ℓ) '' Ψ) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨ψ, hψ, hy⟩ ↦ ⟨spectralRiskFamily ψ Q ℓ, ⟨ψ, hψ, rfl⟩,
      by rw [← hy, isPosHomogeneousRisk_spectralRiskFamily ψ Q ℓ hℓ c hc]⟩,
      fun ⟨_, ⟨ψ, hψ, rfl⟩, hy⟩ ↦ ⟨ψ, hψ,
        by rw [← hy, isPosHomogeneousRisk_spectralRiskFamily ψ Q ℓ hℓ c hc]⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- `Q`-monotonicity of `kusuokaRiskFamily Ψ Q` on `L²(Q)`. -/
theorem isMonotoneRisk_kusuokaRiskFamily {Ψ : Set (ℝ → ℝ)}
    (hΨ_ne : Ψ.Nonempty)
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsMonotoneRisk Q (kusuokaRiskFamily Ψ Q) := fun ℓ₁ ℓ₂ h₁ h₂ hle ↦ by
  have hbdd₂ := bddAbove_spectralRiskFamily_image hΨ hΨ_bdd h₂
  rw [kusuokaRiskFamily_apply, kusuokaRiskFamily_apply]
  refine csSup_le (hΨ_ne.image _) ?_
  rintro _ ⟨ψ, hψ_mem, rfl⟩
  exact (isMonotoneRisk_spectralRiskFamily (hΨ ψ hψ_mem).1 (hΨ ψ hψ_mem).2 Q
    ℓ₁ ℓ₂ h₁ h₂ hle).trans (le_csSup hbdd₂ ⟨ψ, hψ_mem, rfl⟩)

/-- Convexity of `kusuokaRiskFamily Ψ Q` on `L²(Q)`. -/
theorem isConvexRisk_kusuokaRiskFamily {Ψ : Set (ℝ → ℝ)}
    (hΨ_ne : Ψ.Nonempty)
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsConvexRisk Q (kusuokaRiskFamily Ψ Q) := fun ℓ₁ ℓ₂ h₁ h₂ t ht ↦ by
  have hbdd₁ := bddAbove_spectralRiskFamily_image hΨ hΨ_bdd h₁
  have hbdd₂ := bddAbove_spectralRiskFamily_image hΨ hΨ_bdd h₂
  rw [kusuokaRiskFamily_apply, kusuokaRiskFamily_apply, kusuokaRiskFamily_apply]
  refine csSup_le (hΨ_ne.image _) ?_
  rintro _ ⟨ψ, hψ_mem, rfl⟩
  have hconv := isConvexRisk_spectralRiskFamily (hΨ ψ hψ_mem).1 (hΨ ψ hψ_mem).2 Q
    ℓ₁ ℓ₂ h₁ h₂ t ht
  have hle₁ : spectralRiskFamily ψ Q ℓ₁ ≤ sSup ((fun ψ ↦ spectralRiskFamily ψ Q ℓ₁) '' Ψ) :=
    le_csSup hbdd₁ ⟨ψ, hψ_mem, rfl⟩
  have hle₂ : spectralRiskFamily ψ Q ℓ₂ ≤ sSup ((fun ψ ↦ spectralRiskFamily ψ Q ℓ₂) '' Ψ) :=
    le_csSup hbdd₂ ⟨ψ, hψ_mem, rfl⟩
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hle₁ ht.1)
    (mul_le_mul_of_nonneg_left hle₂ (sub_nonneg.mpr ht.2)))

/-- Coherence of `kusuokaRiskFamily Ψ Q` on `L²(Q)` (`IsCoherentRisk`). -/
theorem isCoherentRisk_kusuokaRiskFamily {Ψ : Set (ℝ → ℝ)}
    (hΨ_ne : Ψ.Nonempty)
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsCoherentRisk Q (kusuokaRiskFamily Ψ Q) :=
  ⟨isTranslationInvariantRisk_kusuokaRiskFamily hΨ_ne hΨ hΨ_bdd Q,
    isPosHomogeneousRisk_kusuokaRiskFamily Ψ Q,
    isMonotoneRisk_kusuokaRiskFamily hΨ_ne hΨ hΨ_bdd Q,
    isConvexRisk_kusuokaRiskFamily hΨ_ne hΨ hΨ_bdd Q⟩

/-- **Proposition 11 (`proposition:coherent`) — Intrinsic formula**:
for any nonempty `Ψ` of square-integrable admissible spectra whose `L²` integrals are bounded above,
`intrinsicStandardRiskCoeff (M2 n) (kusuokaRiskFamily Ψ) =
  sSup ((fun ψ ↦ √(∫_{Ioo 0 1} ψ(τ)² dτ - 1)) '' Ψ)`. -/
theorem intrinsicStandardRiskCoeff_kusuoka_M2 [NeZero n] {Ψ : Set (ℝ → ℝ)}
    (hΨ_ne : Ψ.Nonempty)
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ)) :
    intrinsicStandardRiskCoeff (M2 n) (kusuokaRiskFamily Ψ) =
      sSup ((fun ψ ↦ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ) := by
  set rhsSet := (fun ψ ↦ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ
  have hrhs_ne : rhsSet.Nonempty := hΨ_ne.image _
  have hrhs_bdd : BddAbove rhsSet := by
    obtain ⟨M, hM⟩ := hΨ_bdd
    exact ⟨Real.sqrt (M - 1), by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact Real.sqrt_le_sqrt (sub_le_sub_right (hM ⟨ψ, hψ, rfl⟩) 1)⟩
  have hinner_ub : ∀ (Q : Measure (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
      Q ∈ M2 n → ∫ x, ⟪v, x⟫ ∂Q = 0 → ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1 →
      kusuokaRiskFamily Ψ Q (fun x ↦ ⟪v, x⟫) ≤ sSup rhsSet := by
    intro Q v hQ hm hs
    obtain ⟨_, hlp, hm', hs'⟩ := mem_M2_proj_moments hQ v hm hs
    rw [kusuokaRiskFamily_apply]
    refine csSup_le (hΨ_ne.image _) ?_
    rintro _ ⟨ψ, hψ_mem, rfl⟩
    dsimp only; rw [spectralRiskFamily_apply]
    exact (spectral_upper_1D (hΨ ψ hψ_mem).1.isRiskSpectrum (hΨ ψ hψ_mem).2 hlp hm' hs').trans
      (le_csSup hrhs_bdd ⟨ψ, hψ_mem, rfl⟩)
  have hinner_bdd : ∀ (Q : Measure (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
      Q ∈ M2 n → ∫ x, ⟪v, x⟫ ∂Q = 0 → ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1 →
      BddAbove ((fun ψ ↦ spectralRiskFamily ψ Q (fun x ↦ ⟪v, x⟫)) '' Ψ) := by
    intro Q v hQ hm hs
    obtain ⟨_, hlp, hm', hs'⟩ := mem_M2_proj_moments hQ v hm hs
    exact ⟨sSup rhsSet, by
      rintro _ ⟨ψ, hψ_mem, rfl⟩
      dsimp only; rw [spectralRiskFamily_apply]
      exact (spectral_upper_1D (hΨ ψ hψ_mem).1.isRiskSpectrum (hΨ ψ hψ_mem).2 hlp hm' hs').trans
        (le_csSup hrhs_bdd ⟨ψ, hψ_mem, rfl⟩)⟩
  have hlhs_ne : (intrinsicStandardRiskSet (M2 n) (kusuokaRiskFamily Ψ)).Nonempty := by
    obtain ⟨_, hlp, hm, hs⟩ := radamacherDist_basic
    exact ⟨_, mem_intrinsic_embedE0 (M2 n) (kusuokaRiskFamily Ψ)
      (embedE0_mem_M2 (n := n) hlp) hm hs⟩
  have hlhs_bdd : BddAbove (intrinsicStandardRiskSet (M2 n) (kusuokaRiskFamily Ψ)) :=
    ⟨sSup rhsSet, by
      rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
      exact hinner_ub Q v hQ hm hs⟩
  refine le_antisymm (csSup_le hlhs_ne ?_) (csSup_le hrhs_ne ?_)
  · rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
    exact hinner_ub Q v hQ hm hs
  · rintro _ ⟨ψ, hψ_mem, rfl⟩
    obtain ⟨ν, _, hlp, hm, hs, hval⟩ := exists_standardized_attainment_spectral
      (hΨ ψ hψ_mem).1.isRiskSpectrum (hΨ ψ hψ_mem).2
    have hmem := mem_intrinsic_embedE0 (M2 n) (kusuokaRiskFamily Ψ)
      (embedE0_mem_M2 (n := n) hlp) hm hs
    have hQm : ∫ x, ⟪(unitBasisE0 (n := n)), x⟫ ∂embedE0 (n := n) ν = 0 := by
      rw [embedE0_integral_inner, hm]
    have hQs : ∫ x, ⟪(unitBasisE0 (n := n)), x⟫ ^ 2 ∂embedE0 (n := n) ν = 1 := by
      rw [embedE0_integral_inner_sq, hs]
    have hle1 : Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) ≤
        kusuokaRiskFamily Ψ (embedE0 (n := n) ν) (fun x ↦ ⟪unitBasisE0, x⟫) := by
      rw [kusuokaRiskFamily_apply]
      refine le_csSup (hinner_bdd _ _ (embedE0_mem_M2 (n := n) hlp) hQm hQs) ⟨ψ, hψ_mem, ?_⟩
      dsimp only; rw [spectralRiskFamily_apply, embedE0_map_inner, hval]
    exact hle1.trans (le_csSup hlhs_bdd hmem)

/-- **Proposition 11 (`proposition:coherent`) — Parameter-dependent form**. -/
theorem standardRiskCoeff_kusuoka_M2 {Ψ : Set (ℝ → ℝ)}
    (hΨ_ne : Ψ.Nonempty)
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ))
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (M2 n) (kusuokaRiskFamily Ψ) μ S₀ w =
      sSup ((fun ψ ↦ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs⟩ := radamacherDist_basic
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_M2 n)
      ⟨embedE0 radamacherDist, embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_kusuokaRiskFamily Ψ (M2 n)) μ hS₀ hw,
    intrinsicStandardRiskCoeff_kusuoka_M2 hΨ_ne hΨ hΨ_bdd]

/-- **Theorem 5 (`theorem:meanstd`) instantiated for `kusuokaRiskFamily Ψ`** on `M2 n` (`n ≥ 1`):
explicit closed-form Gelbrich worst-case risk of a linear portfolio loss `-⟪w, ξ⟫`. -/
theorem worstCaseRisk_linear_gelbrich_kusuoka_M2 [NeZero n] {Ψ : Set (ℝ → ℝ)}
    (hΨ_ne : Ψ.Nonempty)
    (hΨ : ∀ ψ ∈ Ψ, IsAdmissibleSpectrum ψ ∧
      IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hΨ_bdd : BddAbove ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ kusuokaRiskFamily Ψ Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      -⟪μHat, w⟫ +
        sSup ((fun ψ ↦ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ) *
          Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (sSup ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ)) * ‖w‖ := by
  obtain ⟨_, hlp, hm, hs⟩ := radamacherDist_basic
  set sA := sSup ((fun ψ ↦ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ)
  set sB := sSup ((fun ψ ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) '' Ψ)
  have hbdd_set : BddAbove (intrinsicStandardRiskSet (M2 n) (kusuokaRiskFamily Ψ)) := by
    refine ⟨sA, ?_⟩
    rintro _ ⟨Q, v, hQ, hm', hs', rfl⟩
    obtain ⟨_, hlp', hm'', hs''⟩ := mem_M2_proj_moments hQ v hm' hs'
    rw [kusuokaRiskFamily_apply]
    refine csSup_le (hΨ_ne.image _) ?_
    rintro _ ⟨ψ, hψ_mem, rfl⟩
    dsimp only; rw [spectralRiskFamily_apply]
    have hsA_bdd : BddAbove ((fun ψ ↦
        Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ) := by
      obtain ⟨M, hM⟩ := hΨ_bdd
      exact ⟨Real.sqrt (M - 1), by
        rintro _ ⟨ψ', hψ', rfl⟩
        exact Real.sqrt_le_sqrt (sub_le_sub_right (hM ⟨ψ', hψ', rfl⟩) 1)⟩
    exact (spectral_upper_1D (hΨ ψ hψ_mem).1.isRiskSpectrum (hΨ ψ hψ_mem).2
      hlp' hm'' hs'').trans (le_csSup hsA_bdd ⟨ψ, hψ_mem, rfl⟩)
  have hsA_nn : 0 ≤ sA := by
    obtain ⟨ψ₀, hψ₀⟩ := hΨ_ne
    have hsA_bdd : BddAbove ((fun ψ ↦
        Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ) := by
      obtain ⟨M, hM⟩ := hΨ_bdd
      exact ⟨Real.sqrt (M - 1), by
        rintro _ ⟨ψ', hψ', rfl⟩
        exact Real.sqrt_le_sqrt (sub_le_sub_right (hM ⟨ψ', hψ', rfl⟩) 1)⟩
    exact (Real.sqrt_nonneg _).trans (le_csSup hsA_bdd ⟨ψ₀, hψ₀, rfl⟩)
  have hwg := worstCaseRisk_linear_gelbrich (isStableAmbiguitySet_M2 n)
    ⟨embedE0 radamacherDist, embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
    (isLawInvariantFamily_kusuokaRiskFamily Ψ (M2 n))
    (fun Q hQ ↦ have _ := hQ.1
      ⟨isTranslationInvariantRisk_kusuokaRiskFamily hΨ_ne hΨ hΨ_bdd Q,
        isPosHomogeneousRisk_kusuokaRiskFamily Ψ Q⟩)
    hbdd_set (by rw [intrinsicStandardRiskCoeff_kusuoka_M2 hΨ_ne hΨ hΨ_bdd]; exact hsA_nn)
    hρ μHat hSHat w
  have hsB_eq : 1 + sA ^ 2 = sB := by
    let ψ₀ := hΨ_ne.some
    have hψ₀ : ψ₀ ∈ Ψ := hΨ_ne.some_mem
    have h1_le_I : ∀ ψ ∈ Ψ, 1 ≤ ∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2 := fun ψ hψ_mem ↦
      one_le_integral_sq_Ioo (hΨ ψ hψ_mem).1.isRiskSpectrum.integrableOn
        (hΨ ψ hψ_mem).1.isRiskSpectrum.setIntegral_eq_one (hΨ ψ hψ_mem).2
    have h1_le_sB : 1 ≤ sB := (h1_le_I ψ₀ hψ₀).trans (le_csSup hΨ_bdd ⟨ψ₀, hψ₀, rfl⟩)
    have hsA_bdd : BddAbove ((fun ψ ↦
        Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1)) '' Ψ) := by
      obtain ⟨M, hM⟩ := hΨ_bdd
      exact ⟨Real.sqrt (M - 1), by
        rintro _ ⟨ψ', hψ', rfl⟩
        exact Real.sqrt_le_sqrt (sub_le_sub_right (hM ⟨ψ', hψ', rfl⟩) 1)⟩
    refine le_antisymm ?_ ?_
    · have hsA_le : sA ≤ Real.sqrt (sB - 1) := csSup_le (hΨ_ne.image _) (by
        rintro _ ⟨ψ, hψ_mem, rfl⟩
        exact Real.sqrt_le_sqrt (sub_le_sub_right (le_csSup hΨ_bdd ⟨ψ, hψ_mem, rfl⟩) 1))
      have hsq : sA ^ 2 ≤ sB - 1 := by
        nlinarith [mul_self_le_mul_self hsA_nn hsA_le, Real.mul_self_sqrt (sub_nonneg.mpr h1_le_sB)]
      linarith
    · exact csSup_le (hΨ_ne.image _) (by
        rintro _ ⟨ψ, hψ_mem, rfl⟩
        have hle := le_csSup hsA_bdd ⟨ψ, hψ_mem, rfl⟩
        have hnn : 0 ≤ (∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1 :=
          sub_nonneg.mpr (h1_le_I ψ hψ_mem)
        have hsq : (∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1 ≤ sA ^ 2 := by
          nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) hle, Real.mul_self_sqrt hnn]
        linarith)
  rw [intrinsicStandardRiskCoeff_kusuoka_M2 hΨ_ne hΨ hΨ_bdd] at hwg
  change _ = -⟪μHat, w⟫ + sA * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
    ρ * Real.sqrt sB * ‖w‖
  rwa [← hsB_eq]

end KusuokaRepresentation

end Papers.arxiv_2112_09959

end
