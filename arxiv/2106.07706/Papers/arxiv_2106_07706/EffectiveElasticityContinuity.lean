module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07706.EffectiveElasticity

import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Continuity and Measurability of the Effective Elasticity Matrix and Eigenvalues

Joint parameter continuity of `(S, ξ) ↦ [c^{eff}(S, ξ)]` and its ordered eigenvalues
`(S, ξ) ↦ λ(S, ξ)` on `U ×ˢ Set.univ`, together with Borel measurability of `[ℂ^{eff}(S)]`,
`[ℂ̃^{eff}]`, and their ordered random eigenvalues for Section 5.5 of Christian Soize,
*Stochastic elliptic operators defined by non-gaussian random fields with uncertain spectrum*
(`arXiv:2106.07706v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.detEffectiveTensor_eq_sub_linearForm_add_integral`:
  decomposition `c^{eff}_{ijℓr} = -|Ω|⁻¹ ℒ^{ij}(u^{ℓr}) + |Ω|⁻¹ ∫_Ω c_{ijℓr}`.
* `Papers.arxiv_2106_07706.continuousOn_detEffectiveMatrix`:
  joint continuity of `(S, ξ) ↦ [c^{eff}(S, ξ)]` on `U ×ˢ Set.univ`.
* `Papers.arxiv_2106_07706.continuousOn_detEffectiveEigenvalues`:
  joint continuity of `(S, ξ) ↦ λ(S, ξ)` on `U ×ˢ Set.univ` via Weyl entrywise perturbation.
* `Papers.arxiv_2106_07706.aestronglyMeasurable_givenSEffectiveMatrix`,
  `Papers.arxiv_2106_07706.aestronglyMeasurable_uncertainEffectiveMatrix`,
  `Papers.arxiv_2106_07706.aestronglyMeasurable_givenSEffectiveEigenvalues`,
  `Papers.arxiv_2106_07706.aestronglyMeasurable_uncertainEffectiveEigenvalues`:
  strong measurability of `[ℂ^{eff}(S)]`, `[ℂ̃^{eff}]`, and their ordered random eigenvalues.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 1134–1176):
  Section 5.5 and proof of `\label{corollary:2}` (lines 1163–1164).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in other modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Bornology Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma strainLp_add_apply_ae {Ω : Opens Space3}
    (E₀ E₁ E₂ : PiLp 2 fun _ : Fin 3 ↦ PiLp 2 fun _ : Fin 3 ↦ Lp ℝ 2
      (volume.restrict (Ω : Set Space3)))
    (hE : E₀ = E₁ + E₂) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set Space3)),
      ∀ p q' : Fin 3, E₀ p q' x = E₁ p q' x + E₂ p q' x := by
  subst hE
  filter_upwards [ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
    Lp.coeFn_add (E₁ p q') (E₂ p q')] with x hx p q'
  have hpi : (E₁ + E₂) p q' = E₁ p q' + E₂ p q' := rfl
  exact (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set Space3)) ↦ (f : Space3 → ℝ) x)
    hpi).trans ((hx p q').trans (Pi.add_apply _ _ x))

private lemma integrable_tensor_mul_strainLp (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3))
    {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (E : PiLp 2 fun _ : Fin 3 ↦ PiLp 2 fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set Space3)))
    (i j p q' : Fin 3) :
    Integrable (fun x ↦ elasticityTensorOfMatrix (c x) i j p q' * E p q' x)
      (volume.restrict (Ω : Set Space3)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hc_bdd
  have hcm : AEStronglyMeasurable (fun x ↦ elasticityTensorOfMatrix (c x) i j p q')
      (volume.restrict (Ω : Set Space3)) := by
    simp only [elasticityTensorOfMatrix_apply]
    exact (continuous_id.matrix_elem (voigtPair i j) (voigtPair p q')).comp_aestronglyMeasurable
      hc_meas
  have hcb : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      ‖elasticityTensorOfMatrix (c x) i j p q'‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, elasticityTensorOfMatrix_apply]
    exact (abs_entry_le_frobeniusNorm (c x) _ _).trans ((hM x hx).trans (le_max_left M 0))
  exact ((Lp.memLp (E p q')).integrable one_le_two).bdd_mul hcm hcb

private lemma detEffectiveTensor_split_strainLp (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (hc_symm : ∀ x : Space3, (c x).IsSymm) (i j ℓ r : Fin 3)
    (E_lr E_aff E_tot : PiLp 2 fun _ : Fin 3 ↦ PiLp 2 fun _ : Fin 3 ↦ Lp ℝ 2
      (volume.restrict (Ω : Set Space3)))
    (hEtot : E_tot = E_lr + E_aff)
    (hEaff : ∀ p q' : Fin 3, ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      E_aff p q' x = affineBoundaryStrainMatrix ℓ r p q')
    (L : ℝ) (hL : L = -∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q' * E_lr p q' x) :
    (volume (Ω : Set Space3)).toReal⁻¹ * ∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q' * E_tot p q' x =
      -(volume (Ω : Set Space3)).toReal⁻¹ * L +
        (volume (Ω : Set Space3)).toReal⁻¹ *
          ∫ x in (Ω : Set Space3), elasticityTensorOfMatrix (c x) i j ℓ r := by
  have hint1 : Integrable (fun x ↦ ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q' * E_lr p q' x)
      (volume.restrict (Ω : Set Space3)) :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q' _ ↦
      integrable_tensor_mul_strainLp Ω hΩ hc_meas hc_bdd E_lr i j p q'
  have hint2 : Integrable (fun x ↦ ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q' * E_aff p q' x)
      (volume.restrict (Ω : Set Space3)) :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q' _ ↦
      integrable_tensor_mul_strainLp Ω hΩ hc_meas hc_bdd E_aff i j p q'
  have hsplit : (∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q' * E_tot p q' x) =
      (∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q' * E_lr p q' x) +
      ∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q' * E_aff p q' x := by
    refine Eq.trans (integral_congr_ae ?_) (integral_add hint1 hint2)
    filter_upwards [strainLp_add_apply_ae E_tot E_lr E_aff hEtot] with x hx
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    exact (congrArg (elasticityTensorOfMatrix (c x) i j p q' * ·) (hx p q')).trans (mul_add _ _ _)
  have h1 : (∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q' * E_lr p q' x) = -L :=
    (neg_neg _).symm.trans (congrArg Neg.neg hL.symm)
  have h2 : (∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q' * E_aff p q' x) =
      ∫ x in (Ω : Set Space3), elasticityTensorOfMatrix (c x) i j ℓ r := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
      hEaff p q'] with x hx
    have hsymm := hc_symm x
    calc ∑ p : Fin 3, ∑ q' : Fin 3,
          elasticityTensorOfMatrix (c x) i j p q' * E_aff p q' x
        = ∑ p : Fin 3, ∑ q' : Fin 3,
            elasticityTensorOfMatrix (c x) i j p q' * affineBoundaryStrainMatrix ℓ r p q' :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦
            congrArg (elasticityTensorOfMatrix (c x) i j p q' * ·) (hx p q')
      _ = elasticityTensorOfMatrix (c x) ℓ r i j :=
          sum_elasticityTensor_mul_affineStrain hsymm i j ℓ r
      _ = elasticityTensorOfMatrix (c x) i j ℓ r :=
          elasticityTensorOfMatrix_major_symm hsymm i j ℓ r
  rw [hsplit, h1, h2]; ring

/-- Representation `c^{eff}_{ijℓr} = -|Ω|⁻¹ ℒ^{ij}(u^{ℓr}) + |Ω|⁻¹ ∫_Ω c_{ijℓr}` used in
the proof of Corollary 2 (`manuscriptArXiv.tex` lines 1163–1164). -/
theorem detEffectiveTensor_eq_sub_linearForm_add_integral {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (i j ℓ r : Fin 3) :
    detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j ℓ r =
      -(volume (Ω : Set Space3)).toReal⁻¹ * detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ i j
          (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) +
        (volume (Ω : Set Space3)).toReal⁻¹ * ∫ x in (Ω : Set Space3),
          elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q S ξ x) i j ℓ r := by
  have hcb := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
  have hEtot : TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)
      (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) =
      TauCeti.PDE.sobolevSymmStrainL (Ω := Ω) (TauCeti.PDE.sobolevH10VecInclL
        (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r)) +
      TauCeti.PDE.sobolevSymmStrainL (Ω := Ω) (affineBoundaryDisp Ω hΩ ℓ r) :=
    (congrArg (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω))
      (detNonhomogSolution_def Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r)).trans
      ((TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)).map_add _ _)
  rw [detEffectiveTensor_def, detElasticLinearForm_def]
  exact detEffectiveTensor_split_strainLp Ω hΩ (detElasticityMatrix C₀ ε δc χ q S ξ) (hcb.2.1 Ω)
    ⟨hcb.2.2.choose, fun x _ ↦ hcb.2.2.choose_spec x⟩
    (elasticBilinear_detElasticityMatrix_isSymm C₀ ε δc χ q S ξ) i j ℓ r
    _ _ _ hEtot (affineBoundaryDisp_strain_ae Ω hΩ ℓ r) _
    (elasticLinearFormOfField_apply Ω hΩ _ _ _ i j _)

private lemma continuousOn_detElasticityMatrix_joint {νh : ℕ} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    {U : Set (SpectrumParam νh)} (hU_w : ∀ S ∈ U, ∀ j : Fin 3, S.1 j ≠ 0)
    (hU_amp : ∀ S ∈ U, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (hq : ∀ βh : HalfSpectralGrid νh, ContinuousOn (fun S : SpectrumParam νh ↦ q βh S.2) U) :
    ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
      detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2) ((U ×ˢ Set.univ) ×ˢ Set.univ) := by
  let Pset := U ×ˢ (Set.univ : Set (XiCoord νh))
  have hweight_cont : ∀ β : SpectralGrid νh,
      ContinuousOn (fun S : SpectrumParam νh ↦ perturbedSampleWeight χ q S.2 β) U := fun β ↦ by
    have hamp_cont : ∀ β' : SpectralGrid νh,
        ContinuousOn (fun S : SpectrumParam νh ↦ fullAmplitude χ q S.2 β') U := fun β' ↦ by
      have heq : (fun S : SpectrumParam νh ↦ fullAmplitude χ q S.2 β') =
          fun S ↦ √(unitSampleWeight χ νh (embedHalfGrid (foldToHalfGrid β'))) *
            q (foldToHalfGrid β') S.2 := by ext S; rw [fullAmplitude_def, halfAmplitude_def]
      rw [heq]; exact continuousOn_const.mul (hq (foldToHalfGrid β'))
    have heq : (fun S : SpectrumParam νh ↦ perturbedSampleWeight χ q S.2 β) = fun S ↦
        fullAmplitude χ q S.2 β ^ 2 * (∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)⁻¹ := by
      ext S; exact perturbedSampleWeight_def χ q S.2 β
    rw [heq]
    refine ((hamp_cont β).pow 2).mul (ContinuousOn.inv₀ ?_ fun S hS ↦ (hU_amp S hS).ne')
    exact continuousOn_finsetSum Finset.univ fun β' _ ↦ (hamp_cont β').pow 2
  have hg_joint : ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
        (fun mn : TauCeti.upperTriangle 6 ↦
          gaussianSynthesisMap χ q z.2 z.1.1 (z.1.2.1 mn) (z.1.2.2 mn)))
      (Pset ×ˢ Set.univ) := continuousOn_pi.mpr fun mn ↦ by
    have heq : (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
          gaussianSynthesisMap χ q z.2 z.1.1 (z.1.2.1 mn) (z.1.2.2 mn)) =
        fun z ↦ ∑ β : SpectralGrid νh, √(2 * perturbedSampleWeight χ q z.1.1.2 β) * z.1.2.1 mn β *
          Real.cos (z.1.2.2 mn β +
            ∑ j : Fin 3, (Real.pi / z.1.1.1 j) * unitGridCoord νh (β j) * z.2 j) := by
      ext z; exact gaussianSynthesisMap_def χ q z.2 z.1.1 (z.1.2.1 mn) (z.1.2.2 mn)
    rw [heq]; refine continuousOn_finsetSum Finset.univ fun β _ ↦ ?_
    have hw : ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
          √(2 * perturbedSampleWeight χ q z.1.1.2 β)) (Pset ×ˢ Set.univ) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
        ((hweight_cont β).comp (continuous_fst.comp continuous_fst).continuousOn
          fun z hz ↦ hz.1.1))
    have hz1 : ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦ z.1.2.1 mn β)
        (Pset ×ˢ Set.univ) :=
      ((continuous_apply β).comp ((continuous_apply mn).comp
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))).continuousOn
    have harg : ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
          z.1.2.2 mn β + ∑ j : Fin 3, (Real.pi / z.1.1.1 j) * unitGridCoord νh (β j) * z.2 j)
        (Pset ×ˢ Set.univ) := by
      have hφ : ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦ z.1.2.2 mn β)
          (Pset ×ˢ Set.univ) :=
        ((continuous_apply β).comp ((continuous_apply mn).comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))).continuousOn
      refine hφ.add (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
      have hdiv : ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
          Real.pi / z.1.1.1 j) (Pset ×ˢ Set.univ) :=
        continuousOn_const.div ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
          (continuous_fst.comp (continuous_fst.comp continuous_fst))).continuousOn
          fun z hz ↦ hU_w z.1.1 hz.1.1 j
      exact (hdiv.mul continuousOn_const).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd).continuousOn
    exact (hw.mul hz1).mul (Real.continuous_cos.comp_continuousOn harg)
  have hF_cont : Continuous fun g : TauCeti.upperTriangle 6 → ℝ ↦
      elasticityFieldMatrix C₀ ε (gramMatrixField δc g) := by
    have hL : Continuous fun g : TauCeti.upperTriangle 6 → ℝ ↦ upperFactorMatrix δc g := by
      refine continuous_matrix fun m n ↦ ?_
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · simp_rw [upperFactorMatrix_of_lt δc _ hmn]; exact continuous_const.mul (continuous_apply _)
      · simp_rw [upperFactorMatrix_diag]
        by_cases hα : 0 < alphaShape δc m
        · exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
            ((continuous_gammaTransform hα).comp (continuous_apply _))))
        · have hz : (fun g : TauCeti.upperTriangle 6 → ℝ ↦
              sigmaC δc * √(2 * gammaTransform (g ⟨(m, m), le_rfl⟩) (alphaShape δc m))) =
              fun _ ↦ 0 := by
            ext g; rw [gammaTransform_def,
              TauCeti.inverseRegularizedGamma_eq_zero_of_nonpos_left (not_lt.mp hα), mul_zero,
              Real.sqrt_zero, mul_zero]
          rw [hz]; exact continuous_const
      · simp_rw [upperFactorMatrix_of_gt δc _ hnm]; exact continuous_const
    have hG : Continuous (gramMatrixField δc) :=
      (funext (gramMatrixField_def δc)) ▸ hL.matrix_transpose.matrix_mul hL
    have hA : Continuous (elasticityFieldMatrix C₀ ε) := by
      refine continuous_matrix fun i j ↦ ?_; simp only [elasticityFieldMatrix_apply]
      exact continuous_const.mul (((continuous_const.matrix_mul
        (continuous_const.add continuous_id)).matrix_mul continuous_const).matrix_elem i j)
    exact hA.comp hG
  have hcomp : (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
        detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2) =
      (fun g ↦ elasticityFieldMatrix C₀ ε (gramMatrixField δc g)) ∘
        fun z mn ↦ gaussianSynthesisMap χ q z.2 z.1.1 (z.1.2.1 mn) (z.1.2.2 mn) := by
    ext z m n; simp [detElasticityMatrix_def, detUnitMatrixField_def]
  rw [hcomp]; exact hF_cont.comp_continuousOn hg_joint

private lemma detElasticLinearForm_sub {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (p₁ p₀ : SpectrumParam νh × XiCoord νh)
    (hc₁_m : AEStronglyMeasurable (detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2)
      (volume.restrict (Ω : Set Space3)))
    {M₁ : ℝ} (hM₁ : ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2 x) ≤ M₁)
    (hc₀_m : AEStronglyMeasurable (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2)
      (volume.restrict (Ω : Set Space3)))
    {M₀ : ℝ} (hM₀ : ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) ≤ M₀)
    (hc_sub_m : AEStronglyMeasurable (fun x ↦ detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2 x -
      detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) (volume.restrict (Ω : Set Space3)))
    (δ : ℝ) (hM : ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) ≤ δ)
    (i j : Fin 3) (u₁ u₀ : TauCeti.PDE.SobolevH10Vec Ω) :
    detElasticLinearForm Ω hΩ C₀ ε δc χ q p₁.1 p₁.2 i j u₁ -
      detElasticLinearForm Ω hΩ C₀ ε δc χ q p₀.1 p₀.2 i j u₀ =
      detElasticLinearForm Ω hΩ C₀ ε δc χ q p₁.1 p₁.2 i j (u₁ - u₀) +
        elasticLinearFormOfField Ω hΩ (fun x ↦ detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2 x -
          detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) hc_sub_m ⟨δ, hM⟩ i j u₀ := by
  have hmap : detElasticLinearForm Ω hΩ C₀ ε δc χ q p₁.1 p₁.2 i j (u₁ - u₀) =
      detElasticLinearForm Ω hΩ C₀ ε δc χ q p₁.1 p₁.2 i j u₁ -
        detElasticLinearForm Ω hΩ C₀ ε δc χ q p₁.1 p₁.2 i j u₀ := map_sub _ _ _
  have hdiff_L : detElasticLinearForm Ω hΩ C₀ ε δc χ q p₁.1 p₁.2 i j u₀ -
      detElasticLinearForm Ω hΩ C₀ ε δc χ q p₀.1 p₀.2 i j u₀ =
      elasticLinearFormOfField Ω hΩ (fun x ↦ detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) hc_sub_m ⟨δ, hM⟩ i j u₀ := by
    have hd1 := detElasticLinearForm_apply Ω hΩ C₀ ε δc χ q p₁.1 p₁.2 i j u₀
    have hd0 := detElasticLinearForm_apply Ω hΩ C₀ ε δc χ q p₀.1 p₀.2 i j u₀
    have hLd := elasticLinearFormOfField_apply Ω hΩ
      (fun x ↦ detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) hc_sub_m ⟨δ, hM⟩ i j u₀
    have hi1 : Integrable (fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3,
        elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p₁.1 p₁.2 x) i j a b *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u₀) a b x)
        (volume.restrict (Ω : Set Space3)) :=
      integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        integrable_elasticityTensor_mul_strain Ω hΩ hc₁_m ⟨M₁, hM₁⟩
          (TauCeti.PDE.sobolevH10VecInclL u₀) i j a b
    have hi0 : Integrable (fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3,
        elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) i j a b *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u₀) a b x)
        (volume.restrict (Ω : Set Space3)) :=
      integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        integrable_elasticityTensor_mul_strain Ω hΩ hc₀_m ⟨M₀, hM₀⟩
          (TauCeti.PDE.sobolevH10VecInclL u₀) i j a b
    have hneg : ∀ x y : ℝ, -x - -y = -(x - y) := fun _ _ ↦ (by ring)
    exact (congrArg₂ (· - ·) hd1 hd0).trans ((hneg _ _).trans ((congrArg Neg.neg
      ((integral_sub hi1 hi0).symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp [elasticityTensorOfMatrix_apply, sub_mul])))).trans hLd.symm))
  exact (sub_add_sub_cancel _ _ _).symm.trans (congrArg₂ (· + ·) hmap.symm hdiff_L)

private lemma effectiveTensor_continuity_arith
    {vol B₀ u₀N uDiffN δ δu η Lp L₀ Ldiffp Ldiff Ip I₀ : ℝ}
    (hvol : 0 < vol) (hη : 0 < η) (hB₀ : 0 ≤ B₀) (hu₀ : 0 ≤ u₀N) (huDiff : 0 ≤ uDiffN)
    (hδ_le : δ ≤ η / (3 * (vol⁻¹ * (√2 * √vol * u₀N) + 2)))
    (hδu_eq : δu = η / (3 * (vol⁻¹ * (√2 * √vol * (B₀ + 1)) + 1)))
    (huDiff_lt : uDiffN < δu) (hLin_sub : Lp - L₀ = Ldiffp + Ldiff)
    (h1 : |Ldiffp| ≤ √2 * √vol * (B₀ + 1) * uDiffN)
    (h2 : |Ldiff| ≤ √2 * √vol * δ * u₀N) (hInt : |Ip - I₀| ≤ vol * δ) :
    |-vol⁻¹ * Lp + vol⁻¹ * Ip - (-vol⁻¹ * L₀ + vol⁻¹ * I₀)| < η := by
  have hrew : -vol⁻¹ * Lp + vol⁻¹ * Ip - (-vol⁻¹ * L₀ + vol⁻¹ * I₀) =
      vol⁻¹ * (-(Lp - L₀) + (Ip - I₀)) := by ring
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hvol)]
  have htri3 : |-(Lp - L₀) + (Ip - I₀)| ≤ |Ldiffp| + |Ldiff| + |Ip - I₀| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_neg, hLin_sub]; exact abs_add_le _ _
  let K₁ : ℝ := vol⁻¹ * (√2 * √vol * (B₀ + 1))
  let K₂ : ℝ := vol⁻¹ * (√2 * √vol * u₀N) + 1
  have hK1_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK2_ge : 1 ≤ K₂ := by
    dsimp only [K₂]; linarith [show 0 ≤ vol⁻¹ * (√2 * √vol * u₀N) by positivity]
  have ht1 : vol⁻¹ * |Ldiffp| < η / 3 := by
    calc vol⁻¹ * |Ldiffp|
        ≤ vol⁻¹ * (√2 * √vol * (B₀ + 1) * uDiffN) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hvol.le)
      _ = K₁ * uDiffN := by dsimp only [K₁]; ring
      _ ≤ (K₁ + 1) * uDiffN := mul_le_mul_of_nonneg_right (by linarith) huDiff
      _ < (K₁ + 1) * δu := mul_lt_mul_of_pos_left huDiff_lt (by positivity)
      _ = η / 3 := by rw [hδu_eq]; dsimp only [K₁]; field_simp
  have ht2 : vol⁻¹ * (|Ldiff| + |Ip - I₀|) < η / 3 := by
    calc vol⁻¹ * (|Ldiff| + |Ip - I₀|)
        ≤ vol⁻¹ * (√2 * √vol * δ * u₀N + vol * δ) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 hInt) (inv_nonneg.mpr hvol.le)
      _ = K₂ * δ := by dsimp only [K₂]; field_simp
      _ ≤ K₂ * (η / (3 * (K₂ + 1))) :=
          mul_le_mul_of_nonneg_left
            (hδ_le.trans_eq (congrArg (fun x ↦ η / (3 * x)) (by dsimp only [K₂]; ring)))
            (by positivity)
      _ < (K₂ + 1) * (η / (3 * (K₂ + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = η / 3 := by field_simp
  have hsum : vol⁻¹ * (|Ldiffp| + |Ldiff| + |Ip - I₀|) < η := by
    linarith [show vol⁻¹ * (|Ldiffp| + |Ldiff| + |Ip - I₀|) =
      vol⁻¹ * |Ldiffp| + vol⁻¹ * (|Ldiff| + |Ip - I₀|) by ring]
  exact (mul_le_mul_of_nonneg_left htri3 (inv_nonneg.mpr hvol.le)).trans_lt hsum

/-- Joint continuity of `(S, ξ) ↦ [c^{eff}(S, ξ)]` on `U ×ˢ univ` (Section 5.5). -/
theorem continuousOn_detEffectiveMatrix {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) {U : Set (SpectrumParam νh)}
    (hU_w : ∀ S ∈ U, ∀ j : Fin 3, S.1 j ≠ 0)
    (hU_amp : ∀ S ∈ U, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (hq : ∀ βh : HalfSpectralGrid νh, ContinuousOn (fun S : SpectrumParam νh ↦ q βh S.2) U) :
    ContinuousOn (fun p : SpectrumParam νh × XiCoord νh ↦
        detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2)
      (U ×ˢ Set.univ) := by
  refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
  simp_rw [detEffectiveMatrix_apply]
  let i := (voigtEquiv.symm a).1.1; let j := (voigtEquiv.symm a).1.2
  let ℓ := (voigtEquiv.symm b).1.1; let r := (voigtEquiv.symm b).1.2
  let Pset : Set (SpectrumParam νh × XiCoord νh) := U ×ˢ Set.univ
  have hdet_joint := continuousOn_detElasticityMatrix_joint C₀ ε δc χ q hU_w hU_amp hq
  have hsol_cont := detHomogSolution_continuousOn Ω hΩ C₀ hε hδ₀ hδ₁ χ q hU_w hU_amp hq ℓ r
  have hK : IsCompact (closure (Ω : Set Space3)) := hΩ.isCompact_closure
  intro p₀ hp₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro η hη
  by_cases hvol : (volume (Ω : Set Space3)).toReal = 0
  · refine Eventually.of_forall fun p ↦ ?_
    simpa [detEffectiveTensor_def, hvol] using hη
  have hvol_pos : 0 < (volume (Ω : Set Space3)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol)
  have hcb₀ := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2
  let B₀ := max hcb₀.2.2.choose 0
  have hB₀ : ∀ x : Space3, frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) ≤ B₀ :=
    fun x ↦ (hcb₀.2.2.choose_spec x).trans (le_max_left _ _)
  let u₀ := detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p₀.1 p₀.2 ℓ r
  let K₁ : ℝ := (volume (Ω : Set Space3)).toReal⁻¹ *
    (√2 * √((volume (Ω : Set Space3)).toReal) * (B₀ + 1))
  let K₂ : ℝ := (volume (Ω : Set Space3)).toReal⁻¹ *
    (√2 * √((volume (Ω : Set Space3)).toReal) * strainNorm Ω u₀) + 1
  have hu₀_nn : 0 ≤ strainNorm Ω u₀ := strainNorm_nonneg Ω u₀
  have hK2_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let δ : ℝ := min 1 (η / (3 * (K₂ + 1)))
  let δu : ℝ := η / (3 * (K₁ + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδu : 0 < δu := by positivity
  let N : Set ((SpectrumParam νh × XiCoord νh) × Space3) :=
    {z | frobeniusNorm (detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2 -
      detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 z.2) < δ}
  have hN_mem : N ∈ 𝓝ˢ[Pset ×ˢ closure (Ω : Set Space3)] ({p₀} ×ˢ closure (Ω : Set Space3)) := by
    rw [mem_nhdsSetWithin_iff_forall]
    rintro ⟨p, x⟩ ⟨hp_eq, _⟩; rw [Set.mem_singleton_iff] at hp_eq; dsimp only at hp_eq; subst p
    have hcont_at : ContinuousWithinAt
        (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
          frobeniusNorm (detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2 -
            detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 z.2))
        (Pset ×ˢ Set.univ) (p₀, x) :=
      continuous_frobeniusNorm.continuousAt.comp_continuousWithinAt
        ((hdet_joint (p₀, x) ⟨hp₀, trivial⟩).sub ((hcb₀.1.comp continuous_snd).continuousWithinAt))
    have hval0 : frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) = 0 := by
      rw [sub_self, frobeniusNorm_zero]
    exact nhdsWithin_mono (p₀, x) (Set.prod_mono_right (Set.subset_univ _))
      (hcont_at (Iio_mem_nhds (by dsimp only; rw [hval0]; exact hδ)))
  obtain ⟨V, hV, hVN⟩ := generalized_tube_lemma_left isCompact_singleton hK hN_mem
  rw [nhdsSetWithin_singleton] at hV
  have hU_ev : ∀ᶠ p in 𝓝[Pset] p₀,
      dist (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 ℓ r) u₀ < δu :=
    Metric.tendsto_nhds.mp (hsol_cont p₀ hp₀) δu hδu
  filter_upwards [hV, hU_ev] with p hp hup
  have hM : ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) ≤ δ := fun x hx ↦
    (hVN (Set.mk_mem_prod hp (subset_closure hx))).le
  have hcb_p := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q p.1 p.2
  have hc_sub_m : AEStronglyMeasurable (fun x ↦
      detElasticityMatrix C₀ ε δc χ q p.1 p.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) (volume.restrict (Ω : Set Space3)) :=
    (continuous_matrix fun a' b' ↦
      (continuous_apply b').comp (continuous_apply a')).comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun a' ↦ aemeasurable_pi_iff.mpr fun b' ↦
        (((hcb_p.1.matrix_elem a' b').sub
          (hcb₀.1.matrix_elem a' b')).measurable.aemeasurable.mono_measure
          Measure.restrict_le_self)).aestronglyMeasurable
  let u_p := detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 ℓ r
  have hstrain_diff : strainNorm Ω (u_p - u₀) < δu :=
    (strainNorm_le_norm Ω (u_p - u₀)).trans_lt (by rwa [← dist_eq_norm])
  have hc_p_bdd : ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x) ≤ B₀ + 1 := fun x hx ↦ by
    have htri : frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x) ≤
        frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x -
          detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) +
        frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) := by
      have hsq_tri : ∀ A B : Matrix (Fin 6) (Fin 6) ℝ,
          frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := fun A B ↦ by
        refine le_of_sq_le_sq ?_ (add_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun r : Fin 6 × Fin 6 ↦ A r.1 r.2) (fun r : Fin 6 × Fin 6 ↦ B r.1 r.2)
        have hsq : ∀ C : Matrix (Fin 6) (Fin 6) ℝ,
            ∑ r : Fin 6 × Fin 6, (C r.1 r.2) ^ 2 = frobeniusNorm C ^ 2 := fun C ↦ by
          rw [Fintype.sum_prod_type, frobeniusNorm_sq]
        rw [hsq A, hsq B, ← mul_pow] at hcs
        have hdot : ∑ r : Fin 6 × Fin 6, A r.1 r.2 * B r.1 r.2 ≤
            frobeniusNorm A * frobeniusNorm B := by
          rcases le_or_gt 0 (∑ r : Fin 6 × Fin 6, A r.1 r.2 * B r.1 r.2) with hnn | hneg
          · rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg A)
              (frobeniusNorm_nonneg B))]
            exact Real.sqrt_le_sqrt hcs
          · exact hneg.le.trans (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))
        have hexp : frobeniusNorm (A + B) ^ 2 = frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 +
            2 * ∑ r : Fin 6 × Fin 6, A r.1 r.2 * B r.1 r.2 := by
          rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq, Fintype.sum_prod_type]
          simp_rw [Matrix.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          ring
        rw [hexp, add_sq]; linarith
      simpa only [sub_add_cancel] using hsq_tri
        (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x - detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x)
        (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x)
    exact htri.trans ((add_le_add ((hM x hx).trans (min_le_left _ _)) (hB₀ x)).trans_eq
      (add_comm 1 B₀))
  obtain ⟨L_diff, hL_diff⟩ : ∃ L : ℝ, L = elasticLinearFormOfField Ω hΩ
      (fun x ↦ detElasticityMatrix C₀ ε δc χ q p.1 p.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) hc_sub_m ⟨δ, hM⟩ i j u₀ :=
    ⟨_, rfl⟩
  have hLin_sub := (detElasticLinearForm_sub Ω hΩ C₀ ε δc χ q p p₀ (hcb_p.2.1 Ω) hc_p_bdd
    (hcb₀.2.1 Ω) (fun x _ ↦ hB₀ x) hc_sub_m δ hM i j u_p u₀).trans
    (congrArg _ hL_diff.symm)
  have h1 : |detElasticLinearForm Ω hΩ C₀ ε δc χ q p.1 p.2 i j (u_p - u₀)| ≤
      √2 * √((volume (Ω : Set Space3)).toReal) * (B₀ + 1) * strainNorm Ω (u_p - u₀) := by
    have heq := congrFun (congrArg DFunLike.coe
      (detElasticLinearForm_def Ω hΩ C₀ ε δc χ q p.1 p.2 i j)) (u_p - u₀)
    dsimp only at heq; rw [heq]
    exact elasticLinearFormOfField_abs_le Ω hΩ _ _ _ (by positivity) hc_p_bdd i j (u_p - u₀)
  have h2 : |L_diff| ≤ √2 * √((volume (Ω : Set Space3)).toReal) * δ * strainNorm Ω u₀ :=
    hL_diff ▸ elasticLinearFormOfField_abs_le Ω hΩ _ _ _ hδ.le hM i j u₀
  let I_p := ∫ x in (Ω : Set Space3),
    elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x) i j ℓ r
  let I_0 := ∫ x in (Ω : Set Space3),
    elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) i j ℓ r
  have hInt_diff : |I_p - I_0| ≤ (volume (Ω : Set Space3)).toReal * δ := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hΩ.measure_lt_top⟩
    have hi1 : Integrable (fun x ↦
        elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x) i j ℓ r)
        (volume.restrict (Ω : Set Space3)) := by
      have hc : Continuous fun x ↦
          elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x) i j ℓ r := by
        simp_rw [elasticityTensorOfMatrix_apply]; exact hcb_p.1.matrix_elem _ _
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure
    have hi2 : Integrable (fun x ↦
        elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) i j ℓ r)
        (volume.restrict (Ω : Set Space3)) := by
      have hc : Continuous fun x ↦
          elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) i j ℓ r := by
        simp_rw [elasticityTensorOfMatrix_apply]; exact hcb₀.1.matrix_elem _ _
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure
    dsimp only [I_p, I_0]; rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_ae (hi1.sub hi2).abs (integrable_const δ) ?_).trans ?_
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      let D := detElasticityMatrix C₀ ε δc χ q p.1 p.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x
      have hsq : |elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p.1 p.2 x) i j ℓ r -
          elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) i j ℓ r| ^ 2 ≤
          frobeniusNorm D ^ 2 := by
        rw [elasticityTensorOfMatrix_apply, elasticityTensorOfMatrix_apply, sq_abs,
          frobeniusNorm_sq]
        exact (Finset.single_le_sum (f := fun b' ↦ D (voigtPair i j) b' ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (voigtPair ℓ r))).trans
          (Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin 6, D a' b' ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (voigtPair i j)))
      exact (Real.sqrt_sq (abs_nonneg _)).symm ▸ (Real.sqrt_sq (frobeniusNorm_nonneg D) ▸
        Real.sqrt_le_sqrt hsq).trans (hM x hx)
    · rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
  rw [Real.dist_eq, detEffectiveTensor_eq_sub_linearForm_add_integral,
    detEffectiveTensor_eq_sub_linearForm_add_integral]
  exact effectiveTensor_continuity_arith hvol_pos hη (le_max_right _ _) hu₀_nn
    (strainNorm_nonneg _ _)
    ((min_le_right _ _).trans_eq (congrArg (fun x ↦ η / (3 * x)) (by dsimp only [K₂]; ring)))
    rfl hstrain_diff hLin_sub h1 h2 hInt_diff

/-- Joint continuity of `(S, ξ) ↦ λ(S, ξ)` (ordered eigenvalues of `[c^{eff}(S, ξ)]`) on
`U ×ˢ univ` for any bounded nonempty open domain `Ω ⊆ ℝ³` (Section 5.5). -/
theorem continuousOn_detEffectiveEigenvalues {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    {U : Set (SpectrumParam νh)} (hU_w : ∀ S ∈ U, ∀ j : Fin 3, S.1 j ≠ 0)
    (hU_amp : ∀ S ∈ U, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (hq : ∀ βh : HalfSpectralGrid νh, ContinuousOn (fun S : SpectrumParam νh ↦ q βh S.2) U) :
    ContinuousOn (fun p : SpectrumParam νh × XiCoord νh ↦
        detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q p.1 p.2)
      (U ×ˢ Set.univ) := by
  have hM := continuousOn_detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q hU_w hU_amp hq
  refine continuousOn_pi.mpr fun k ↦ ?_
  intro p₀ hp₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro η hη
  have hentry : ∀ a b : Fin 6, ContinuousOn (fun p : SpectrumParam νh × XiCoord νh ↦
      detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 a b) (U ×ˢ Set.univ) := fun a b ↦
    (continuous_id.matrix_elem a b).comp_continuousOn hM
  have hev : ∀ᶠ p in 𝓝[U ×ˢ Set.univ] p₀, ∀ a b : Fin 6,
      dist (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 a b)
        (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q p₀.1 p₀.2 a b) < η / 7 :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      Metric.tendsto_nhds.mp (hentry a b p₀ hp₀) (η / 7) (by positivity)
  filter_upwards [hev] with p hp
  have hle : ∀ a b : Fin 6,
      ‖detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 a b -
        detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q p₀.1 p₀.2 a b‖ ≤ η / 7 := fun a b ↦ by
    rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hp a b).le
  have hspec := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le
    (detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q p.1 p.2).isHermitian
    (detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q p₀.1 p₀.2).isHermitian hle k
  rw [detEffectiveEigenvalues_def, detEffectiveEigenvalues_def]
  rw [Real.dist_eq]
  have h6 : (↑(Fintype.card (Fin 6)) : ℝ) * (η / 7) < η := by
    rw [Fintype.card_fin]; linarith
  exact hspec.trans_lt h6

private lemma aestronglyMeasurable_of_continuousOn_paramSpaceS_here {νh : ℕ} {Θ β : Type*}
    [MeasurableSpace Θ] {P : Measure Θ} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [PseudoMetrizableSpace β] [SecondCountableTopology β] [Zero β] {wMin wMax : Fin 3 → ℝ}
    {f : SpectrumParam νh × XiCoord νh → β}
    (hf : ContinuousOn f (paramSpaceS νh wMin wMax ×ˢ Set.univ))
    {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β', pdf.IsUniform (Ψ mn β') (Icc 0 1) P)
    (hΦ : ∀ mn β', pdf.IsUniform (Φ mn β') (Icc 0 (2 * Real.pi)) P) :
    AEStronglyMeasurable (fun ω ↦ f (S_rv ω, xiRandomVec Ψ Φ ω)) P := by
  classical
  let K : Set (SpectrumParam νh × XiCoord νh) := paramSpaceS νh wMin wMax ×ˢ Set.univ
  have hK_closed : IsClosed K := (isCompact_paramSpaceS νh wMin wMax).isClosed.prod isClosed_univ
  let g : SpectrumParam νh × XiCoord νh → β := K.piecewise f (fun _ ↦ 0)
  have hg_meas : Measurable g :=
    ContinuousOn.measurable_piecewise hf continuousOn_const hK_closed.measurableSet
  refine (hg_meas.comp_aemeasurable
    (hS_meas.prodMk (aemeasurable_xiRandomVec hΨ hΦ))).aestronglyMeasurable.congr ?_
  filter_upwards [hS_mem] with ω hω
  exact Set.piecewise_eq_of_mem K f (fun _ ↦ 0) ⟨hω, trivial⟩

/-- Strong measurability of `[ℂ^{eff}(S)]` for fixed `S` (Section 5.5). -/
theorem aestronglyMeasurable_givenSEffectiveMatrix {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hS_w : ∀ j : Fin 3, S.1 j ≠ 0)
    (hS_amp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    AEStronglyMeasurable (givenSEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S Ψ Φ) P := by
  have hcont := continuousOn_detEffectiveMatrix (U := ({S} : Set (SpectrumParam νh))) Ω hΩ C₀
    hε hδ₀ hδ₁ χ q (fun S' hS' ↦ by rcases hS' with rfl; exact hS_w)
    (fun S' hS' ↦ by rcases hS' with rfl; exact hS_amp) (fun _ ↦ continuousOn_singleton _ S)
  have hcont_xi : Continuous fun ξ : XiCoord νh ↦
      detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun ξ ↦ ⟨Set.mem_singleton S, Set.mem_univ ξ⟩
  have hentry : ∀ a b : Fin 6, AEStronglyMeasurable (fun ω ↦
      givenSEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S Ψ Φ ω a b) P := fun a b ↦ by
    have hcont_ab : Continuous fun ξ : XiCoord νh ↦
        detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ a b :=
      (continuous_id.matrix_elem a b).comp hcont_xi
    simp_rw [funext (givenSEffectiveMatrix_def Ω hΩ C₀ hε hδ₀ hδ₁ χ q S Ψ Φ)]
    exact (hcont_ab.measurable.comp_aemeasurable
      (aemeasurable_xiRandomVec hΨ hΦ)).aestronglyMeasurable
  exact (continuous_matrix fun a b ↦
    (continuous_apply b).comp (continuous_apply a)).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun a ↦ aemeasurable_pi_iff.mpr fun b ↦
      (hentry a b).aemeasurable).aestronglyMeasurable

/-- Strong measurability of `[ℂ̃^{eff}]` under random `S(ω)` (Section 5.5). -/
theorem aestronglyMeasurable_uncertainEffectiveMatrix {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh))
    (hAmpY : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {wMin wMax : Fin 3 → ℝ} (hwMin : ∀ j : Fin 3, 0 < wMin j)
    {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    AEStronglyMeasurable (uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ) P := by
  have hcont := continuousOn_detEffectiveMatrix (U := paramSpaceS νh wMin wMax) Ω hΩ C₀ hε hδ₀
    hδ₁ χ q
    (fun S hS j ↦
      (lt_of_lt_of_le (hwMin j) ((mem_paramSpaceW_iff _ _ _).mp ((mem_paramSpaceS_iff _ _ _ _).mp
        hS).1 j).1).ne')
    (fun S hS ↦ hAmpY S.2 ((mem_paramSpaceS_iff _ _ _ _).mp hS).2)
    (fun βh ↦ (hq βh).comp continuous_snd.continuousOn fun S hS ↦
      ((mem_paramSpaceS_iff _ _ _ _).mp hS).2)
  have hentry : ∀ a b : Fin 6, AEStronglyMeasurable (fun ω ↦
      uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω a b) P := fun a b ↦ by
    have hcont_ab : ContinuousOn (fun p : SpectrumParam νh × XiCoord νh ↦
        detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 a b)
        (paramSpaceS νh wMin wMax ×ˢ Set.univ) :=
      (continuous_id.matrix_elem a b).comp_continuousOn hcont
    simp_rw [funext (uncertainEffectiveMatrix_def Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ)]
    exact aestronglyMeasurable_of_continuousOn_paramSpaceS_here hcont_ab hS_meas hS_mem hΨ hΦ
  exact (continuous_matrix fun a b ↦
    (continuous_apply b).comp (continuous_apply a)).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun a ↦ aemeasurable_pi_iff.mpr fun b ↦
      (hentry a b).aemeasurable).aestronglyMeasurable

/-- Strong measurability of ordered eigenvalues `ω ↦ λ(S, Ξ(ω))` for fixed `S` (Section 5.5). -/
theorem aestronglyMeasurable_givenSEffectiveEigenvalues {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (hΩ_ne : (Ω : Set Space3).Nonempty) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hS_w : ∀ j : Fin 3, S.1 j ≠ 0)
    (hS_amp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    AEStronglyMeasurable (givenSEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S Ψ Φ) P := by
  have hcont := continuousOn_detEffectiveEigenvalues (U := ({S} : Set (SpectrumParam νh))) Ω hΩ
    hΩ_ne C₀ hε hδ₀ hδ₁ χ q (fun S' hS' ↦ by rcases hS' with rfl; exact hS_w)
    (fun S' hS' ↦ by rcases hS' with rfl; exact hS_amp) (fun _ ↦ continuousOn_singleton _ S)
  have hcont_xi : Continuous fun ξ : XiCoord νh ↦
      detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun ξ ↦ ⟨Set.mem_singleton S, Set.mem_univ ξ⟩
  simp_rw [funext (givenSEffectiveEigenvalues_def Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S Ψ Φ)]
  exact (hcont_xi.measurable.comp_aemeasurable
    (aemeasurable_xiRandomVec hΨ hΦ)).aestronglyMeasurable

/-- Strong measurability of random ordered eigenvalues `Λ̃(ω) = λ(S(ω), Ξ(ω))` (Section 5.5). -/
theorem aestronglyMeasurable_uncertainEffectiveEigenvalues {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (hΩ_ne : (Ω : Set Space3).Nonempty) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh))
    (hAmpY : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {wMin wMax : Fin 3 → ℝ} (hwMin : ∀ j : Fin 3, 0 < wMin j)
    {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    AEStronglyMeasurable
      (uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ) P := by
  have hcont := continuousOn_detEffectiveEigenvalues (U := paramSpaceS νh wMin wMax) Ω hΩ hΩ_ne
    C₀ hε hδ₀ hδ₁ χ q
    (fun S hS j ↦
      (lt_of_lt_of_le (hwMin j) ((mem_paramSpaceW_iff _ _ _).mp ((mem_paramSpaceS_iff _ _ _ _).mp
        hS).1 j).1).ne')
    (fun S hS ↦ hAmpY S.2 ((mem_paramSpaceS_iff _ _ _ _).mp hS).2)
    (fun βh ↦ (hq βh).comp continuous_snd.continuousOn fun S hS ↦
      ((mem_paramSpaceS_iff _ _ _ _).mp hS).2)
  have hk : ∀ k : Fin 6, AEStronglyMeasurable (fun ω ↦
      uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω k) P := fun k ↦ by
    simp_rw [funext (uncertainEffectiveEigenvalues_def Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ)]
    exact aestronglyMeasurable_of_continuousOn_paramSpaceS_here
      ((continuous_apply k).comp_continuousOn hcont) hS_meas hS_mem hΨ hΦ
  exact (aemeasurable_pi_iff.mpr fun k ↦ (hk k).aemeasurable).aestronglyMeasurable

end Papers.arxiv_2106_07706
end
