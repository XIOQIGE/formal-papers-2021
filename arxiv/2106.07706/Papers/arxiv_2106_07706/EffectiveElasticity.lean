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

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2106_07706.EllipticHomogenization
public import Papers.arxiv_2106_07706.UncertainElasticityRegularity

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Effective Elasticity Tensor, Proposition 5(iii), and Ordered Eigenvalues

This module formalizes Sections 5.2, 5.4(ii), and 5.5 (effective tensor, Proposition 5(iii), and
ordered eigenvalues) of Christian Soize, *Stochastic elliptic operators defined by non-gaussian
random fields with uncertain spectrum* (`arXiv:2106.07706v1`), proved under standard Lean axioms.
See `Papers.arxiv_2106_07706.EffectiveElasticityContinuity` for joint `(S, ξ)` continuity and
measurability.

## Main declarations

* `Papers.arxiv_2106_07706.detNonhomogSolution`,
  `Papers.arxiv_2106_07706.detEffectiveTensor`,
  `Papers.arxiv_2106_07706.detEffectiveMatrix`,
  `Papers.arxiv_2106_07706.detEffectiveMatrix_isSymm`,
  `Papers.arxiv_2106_07706.detEffectiveMatrix_rayleigh_coercive`,
  `Papers.arxiv_2106_07706.detEffectiveMatrix_posDef`,
  `Papers.arxiv_2106_07706.uncertainEffectiveMatrix`:
  nonhomogeneous weak solution (`Eq. (53)`), effective elasticity tensor and `6 × 6` Voigt matrix
  (`Eq. (52)`), variational energy identity, major symmetry, sharp Rayleigh coercivity `c̲_ε`, and
  `𝕄₆⁺` positive definiteness.
* `Papers.arxiv_2106_07706.continuous_detHomogSolution_xi`,
  `Papers.arxiv_2106_07706.memLp_strainNorm_homogSolution_givenS`,
  `Papers.arxiv_2106_07706.memLp_strainNorm_homogSolution_uncertain`:
  parameter continuity and Proposition 5(iii) (`Eq. (64)`) finite second-order strain moments for
  both fixed `S` and random `S(ω)`.
* `Papers.arxiv_2106_07706.detEffectiveEigenvalues`,
  `Papers.arxiv_2106_07706.uncertainEffectiveEigenvalues`,
  `Papers.arxiv_2106_07706.matrixOpNorm_detEffectiveMatrix`,
  `Papers.arxiv_2106_07706.sum_detEffectiveEigenvalues_sq`,
  `Papers.arxiv_2106_07706.matrixOpNorm_uncertainEffectiveMatrix`:
  ordered positive eigenvalues `λ₁ ≥ … ≥ λ₆ > 0`, Frobenius identity, and operator norm
  `‖[ℂ̃^{eff}]‖₂ = Λ̃₁`.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 948–1147):
  Section 5.2, Section 5.4(ii), `\label{proposition:5}`-(iii), and Section 5.5 eigenvalue
  definitions.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in other modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Bornology Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Nonhomogeneous BVP Solution and Effective Elasticity Tensor (`Eq. (52)`) -/

/-- Unique nonhomogeneous Dirichlet solution `ũ^{ℓ r}(·; S, ξ) = u^{ℓ r}(·; S, ξ) + ũ₀^{ℓ r}` in
`H¹(Ω; ℝ³)`. -/
def detNonhomogSolution {νh : ℕ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) : TauCeti.PDE.SobolevH1Vec Ω :=
  TauCeti.PDE.sobolevH10VecInclL (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) +
    affineBoundaryDisp Ω hΩ ℓ r

theorem detNonhomogSolution_def {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (ℓ r : Fin 3) :
    detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r =
      TauCeti.PDE.sobolevH10VecInclL (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) +
        affineBoundaryDisp Ω hΩ ℓ r := by
  unfold detNonhomogSolution; rfl

/-- `detNonhomogSolution` solves the weak nonhomogeneous Dirichlet BVP (`\label{eq:eq50}`–
`\label{eq:eq51}`). -/
theorem detNonhomogSolution_spec {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (ℓ r : Fin 3) :
    IsWeakNonhomogElasticSolution Ω hΩ (detElasticityMatrix C₀ ε δc χ q S ξ) ℓ r
      (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) := by
  rw [detNonhomogSolution_def, ← isWeakHomogElasticSolution_iff_isWeakNonhomogElasticSolution]
  exact detHomogSolution_spec Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r

/-- Index symmetry `ũ^{r ℓ}(·; S, ξ) = ũ^{ℓ r}(·; S, ξ)` of `detNonhomogSolution`. -/
theorem detNonhomogSolution_symm {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (ℓ r : Fin 3) :
    detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ r ℓ =
      detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r := by
  rw [detNonhomogSolution_def, detNonhomogSolution_def]
  congr 1
  · exact congrArg _ (detHomogSolution_symm Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r)
  · exact affineBoundaryDisp_symm Ω hΩ ℓ r

/-- Deterministic homogenized effective fourth-order elasticity tensor `c^{eff}_{ijℓr}(S, ξ)`. -/
def detEffectiveTensor {νh : ℕ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (i j ℓ r : Fin 3) : ℝ :=
  (volume (Ω : Set Space3)).toReal⁻¹ *
    ∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q S ξ x) i j p q' *
        TauCeti.PDE.sobolevSymmStrainL (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r)
          p q' x

theorem detEffectiveTensor_def {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (i j ℓ r : Fin 3) :
    detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j ℓ r =
      (volume (Ω : Set Space3)).toReal⁻¹ *
        ∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
          elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q S ξ x) i j p q' *
            TauCeti.PDE.sobolevSymmStrainL
              (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) p q' x := by
  unfold detEffectiveTensor; rfl

/-- Minor left symmetry `c^{eff}_{jiℓr}(S, ξ) = c^{eff}_{ijℓr}(S, ξ)`. -/
theorem detEffectiveTensor_swap_left {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (i j ℓ r : Fin 3) :
    detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ j i ℓ r =
      detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j ℓ r := by
  rw [detEffectiveTensor_def, detEffectiveTensor_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ by
    rw [elasticityTensorOfMatrix_swap_left]

/-- Minor right symmetry `c^{eff}_{ijrℓ}(S, ξ) = c^{eff}_{ijℓr}(S, ξ)`. -/
theorem detEffectiveTensor_swap_right {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (i j ℓ r : Fin 3) :
    detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j r ℓ =
      detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j ℓ r := by
  rw [detEffectiveTensor_def, detEffectiveTensor_def, detNonhomogSolution_symm]

/-- Deterministic `6 × 6` Voigt effective elasticity matrix `[c^{eff}(S, ξ)]`
(`\label{eq:eq52}`, Section 5.2). -/
def detEffectiveMatrix {νh : ℕ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦
    let ij := (voigtEquiv.symm a).1
    let lr := (voigtEquiv.symm b).1
    detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ij.1 ij.2 lr.1 lr.2

theorem detEffectiveMatrix_def {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) :
    detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ = fun a b ↦
      let ij := (voigtEquiv.symm a).1
      let lr := (voigtEquiv.symm b).1
      detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ij.1 ij.2 lr.1 lr.2 := by
  unfold detEffectiveMatrix; rfl

@[simp]
theorem detEffectiveMatrix_apply {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (a b : Fin 6) :
    detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ a b =
      detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
        (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2
        (voigtEquiv.symm b).1.1 (voigtEquiv.symm b).1.2 := by
  unfold detEffectiveMatrix; rfl

private lemma voigtPair_fst_snd {i j : Fin 3} :
    ((voigtEquiv.symm (voigtPair i j)).1.1 = i ∧ (voigtEquiv.symm (voigtPair i j)).1.2 = j) ∨
    ((voigtEquiv.symm (voigtPair i j)).1.1 = j ∧ (voigtEquiv.symm (voigtPair i j)).1.2 = i) := by
  rw [voigtPair_def, Equiv.symm_apply_apply]
  rcases le_total i j with hij | hji
  · exact Or.inl ⟨min_eq_left hij, max_eq_right hij⟩
  · exact Or.inr ⟨min_eq_right hji, max_eq_left hji⟩

/-- Compatibility between `detEffectiveMatrix` and `detEffectiveTensor` via Voigt indexing. -/
theorem elasticityTensorOfMatrix_detEffectiveMatrix {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (i j ℓ r : Fin 3) :
    elasticityTensorOfMatrix (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ) i j ℓ r =
      detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j ℓ r := by
  rw [elasticityTensorOfMatrix_apply, detEffectiveMatrix_apply]
  rcases voigtPair_fst_snd (i := i) (j := j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases voigtPair_fst_snd (i := ℓ) (j := r) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4]
  · rw [detEffectiveTensor_swap_right]
  · rw [detEffectiveTensor_swap_left]
  · rw [detEffectiveTensor_swap_left, detEffectiveTensor_swap_right]

private lemma fin3_sum_swap4 (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, f i j p q) =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j p q := by
  calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, f i j p q)
      = ∑ i : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3, f i j p q :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ p : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3, f i j p q := Finset.sum_comm
    _ = ∑ p : Fin 3, ∑ i : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, f i j p q :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j p q :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm

private abbrev StrainLp (Ω : Opens Space3) : Type :=
  PiLp 2 fun _ : Fin 3 ↦ PiLp 2 fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set Space3))

private lemma integrable_strainLp_bilinear_term (Ω : Opens Space3)
    {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (E₁ E₂ : StrainLp Ω) (i j p q : Fin 3) :
    Integrable (fun x ↦ elasticityTensorOfMatrix (c x) i j p q * E₁ p q x * E₂ i j x)
      (volume.restrict (Ω : Set Space3)) := by
  obtain ⟨M, hM⟩ := hc_bdd
  have hcm : AEStronglyMeasurable (fun x ↦ elasticityTensorOfMatrix (c x) i j p q)
      (volume.restrict (Ω : Set Space3)) := by
    simp only [elasticityTensorOfMatrix_apply]
    exact (continuous_id.matrix_elem (voigtPair i j) (voigtPair p q)).comp_aestronglyMeasurable
      hc_meas
  have hcb : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      ‖elasticityTensorOfMatrix (c x) i j p q‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, elasticityTensorOfMatrix_apply]
    exact (abs_entry_le_frobeniusNorm (c x) _ _).trans ((hM x hx).trans (le_max_left M 0))
  have hint := ((Lp.memLp (E₁ p q)).integrable_mul (Lp.memLp (E₂ i j))).bdd_mul hcm hcb
  exact hint.congr (Eventually.of_forall fun x ↦ by dsimp; ring)

private lemma volume_mul_detEffectiveTensor_strainLp (Ω : Opens Space3)
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (hc_symm : ∀ x ∈ (Ω : Set Space3), (c x).IsSymm) (i j : Fin 3)
    (E_ij E_aff E_tot E_lr : StrainLp Ω)
    (hEtot : E_tot = E_ij + E_aff)
    (hEaff : ∀ a b : Fin 3, ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      E_aff a b x = affineBoundaryStrainMatrix i j a b)
    (hweak : (∫ x in (Ω : Set Space3), ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_ij a b x) = 0) :
    (∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) i j p q' * E_lr p q' x) =
      ∫ x in (Ω : Set Space3), ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_tot a b x := by
  subst hEtot
  have hint1 : Integrable (fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_ij a b x)
      (volume.restrict (Ω : Set Space3)) :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q' _ ↦
        integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E_lr E_ij a b p q'
  have hint2 : Integrable (fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_aff a b x)
      (volume.restrict (Ω : Set Space3)) :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q' _ ↦
        integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E_lr E_aff a b p q'
  have hsplit : (∫ x in (Ω : Set Space3), ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * (E_ij + E_aff) a b x) =
      (∫ x in (Ω : Set Space3), ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_ij a b x) +
      ∫ x in (Ω : Set Space3), ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_aff a b x := by
    refine Eq.trans (integral_congr_ae ?_) (integral_add hint1 hint2)
    filter_upwards [ae_all_iff.mpr fun a : Fin 3 ↦ ae_all_iff.mpr fun b : Fin 3 ↦
      Lp.coeFn_add (E_ij a b) (E_aff a b)] with x hx
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [PiLp.add_apply, PiLp.add_apply, hx a b, Pi.add_apply]; ring
  have haff : (∫ x in (Ω : Set Space3), ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_aff a b x) =
      ∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q' * E_lr p q' x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_all_iff.mpr fun a : Fin 3 ↦ ae_all_iff.mpr fun b : Fin 3 ↦ hEaff a b]
      with x hx_mem hx
    have hsymm := hc_symm x hx_mem
    calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
          elasticityTensorOfMatrix (c x) a b p q' * E_lr p q' x * E_aff a b x
        = ∑ p : Fin 3, ∑ q' : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            elasticityTensorOfMatrix (c x) p q' a b *
              affineBoundaryStrainMatrix i j a b * E_lr p q' x := by
          rw [fin3_sum_swap4]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hx a b, elasticityTensorOfMatrix_major_symm hsymm p q' a b]; ring
      _ = ∑ p : Fin 3, ∑ q' : Fin 3,
            (∑ a : Fin 3, ∑ b : Fin 3,
              elasticityTensorOfMatrix (c x) p q' a b * affineBoundaryStrainMatrix i j a b) *
              E_lr p q' x := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ p : Fin 3, ∑ q' : Fin 3,
            elasticityTensorOfMatrix (c x) i j p q' * E_lr p q' x := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [sum_elasticityTensor_mul_affineStrain hsymm p q' i j]
  rw [hsplit, hweak, zero_add, haff]

/-- Variational energy identity
`|Ω| c^{eff}_{ijℓr}(S, ξ) = ∫_Ω ∑_{a,b,p,q'} c_{abpq'}(x) ε_{pq'}(ũ^{ℓr}) ε_{ab}(ũ^{ij}) dx`. -/
theorem volume_mul_detEffectiveTensor {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (i j ℓ r : Fin 3) :
    (volume (Ω : Set Space3)).toReal * detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j ℓ r =
      ∫ x in (Ω : Set Space3), ∑ a : Fin 3, ∑ b : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q S ξ x) a b p q' *
          TauCeti.PDE.sobolevSymmStrainL
            (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) p q' x *
          TauCeti.PDE.sobolevSymmStrainL
            (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j) a b x := by
  rw [detEffectiveTensor_def]
  by_cases hvol : (volume (Ω : Set Space3)).toReal = 0
  · have hmeas0 : volume (Ω : Set Space3) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hvol |>.resolve_right hΩ.measure_lt_top.ne
    have hres0 : volume.restrict (Ω : Set Space3) = 0 := Measure.restrict_eq_zero.mpr hmeas0
    simp [hvol, hres0]
  · rw [← mul_assoc, mul_inv_cancel₀ hvol, one_mul]
    have hcb := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
    refine volume_mul_detEffectiveTensor_strainLp Ω (detElasticityMatrix C₀ ε δc χ q S ξ)
      (hcb.2.1 Ω) ⟨hcb.2.2.choose, fun x _ ↦ hcb.2.2.choose_spec x⟩
      (fun x _ ↦ elasticBilinear_detElasticityMatrix_isSymm C₀ ε δc χ q S ξ x) i j
      (TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL
        (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j)))
      (TauCeti.PDE.sobolevSymmStrainL (affineBoundaryDisp Ω hΩ i j)) _ _ ?_ ?_ ?_
    · simp only [detNonhomogSolution_def, map_add]
    · exact affineBoundaryDisp_strain_ae Ω hΩ i j
    · exact ((isWeakNonhomogElasticSolution_iff Ω hΩ (detElasticityMatrix C₀ ε δc χ q S ξ) ℓ r
        (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r)).mp
        (detNonhomogSolution_spec Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r)).2
        (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j)

/-- Major symmetry `c^{eff}_{ijℓr}(S, ξ) = c^{eff}_{ℓrij}(S, ξ)` of `detEffectiveTensor`. -/
theorem detEffectiveTensor_major_symm {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (i j ℓ r : Fin 3) :
    detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ i j ℓ r =
      detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r i j := by
  by_cases hvol : (volume (Ω : Set Space3)).toReal = 0
  · rw [detEffectiveTensor_def, detEffectiveTensor_def, hvol, inv_zero, zero_mul, zero_mul]
  · refine mul_left_cancel₀ hvol ?_
    rw [volume_mul_detEffectiveTensor, volume_mul_detEffectiveTensor]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    have hsymm := elasticBilinear_detElasticityMatrix_isSymm C₀ ε δc χ q S ξ x
    rw [fin3_sum_swap4]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [elasticityTensorOfMatrix_major_symm hsymm a b p q']; ring

/-- Symmetry `(detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).IsSymm` of `[c^{eff}(S, ξ)]`. -/
theorem detEffectiveMatrix_isSymm {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) :
    (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, detEffectiveMatrix_apply]
  exact detEffectiveTensor_major_symm Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ _ _ _ _

private lemma strainVoigtVec_add (E₁ E₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    strainVoigtVec (E₁ + E₂) = strainVoigtVec E₁ + strainVoigtVec E₂ := by
  ext k; simp only [strainVoigtVec_apply, PiLp.add_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma strainVoigtVec_smul (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    strainVoigtVec (a • E) = a • strainVoigtVec E := by
  ext k; simp only [strainVoigtVec_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma strainVoigtVec_finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    strainVoigtVec (∑ i ∈ s, f i) = ∑ i ∈ s, strainVoigtVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp [strainVoigtVec_apply]
  | @insert a s ha ih => rw [Finset.sum_insert ha, strainVoigtVec_add, ih, Finset.sum_insert ha]

private lemma strainLp_finsetSum_apply_ae {Ω : Opens Space3} {ι : Type*} (s : Finset ι)
    (g : ι → StrainLp Ω) (p q : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      (∑ i ∈ s, g i) p q x = ∑ i ∈ s, g i p q x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set Space3))] with x hx
    simp only [Finset.sum_empty, PiLp.zero_apply, hx, Pi.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, PiLp.add_apply]
    filter_upwards [Lp.coeFn_add (g a p q) ((∑ i ∈ s, g i) p q), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma strain_finsetSum_apply_ae {Ω : Opens Space3} {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.PDE.SobolevH1Vec Ω) (p q : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.PDE.sobolevSymmStrainL (∑ i ∈ s, f i) p q x =
        ∑ i ∈ s, TauCeti.PDE.sobolevSymmStrainL (f i) p q x := by
  rw [_root_.map_sum (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)) f s]
  exact strainLp_finsetSum_apply_ae s (fun i ↦ TauCeti.PDE.sobolevSymmStrainL (f i)) p q

private lemma strain_smul_apply_ae {Ω : Opens Space3} (c : ℝ)
    (f : TauCeti.PDE.SobolevH1Vec Ω) (p q : Fin 3) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      TauCeti.PDE.sobolevSymmStrainL (c • f) p q x =
        c * TauCeti.PDE.sobolevSymmStrainL f p q x := by
  rw [TauCeti.PDE.sobolevSymmStrainL.map_smul c f, PiLp.smul_apply, PiLp.smul_apply]
  filter_upwards [Lp.coeFn_smul c (TauCeti.PDE.sobolevSymmStrainL f p q)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

private lemma integrable_strainVoigtVec_norm_sq (Ω : Opens Space3) (E : StrainLp Ω) :
    Integrable (fun x ↦ ‖strainVoigtVec (Matrix.of fun p q' ↦ E p q' x)‖ ^ 2)
      (volume.restrict (Ω : Set Space3)) := by
  have hcon : (fun x ↦ ‖strainVoigtVec (Matrix.of fun p q' ↦ E p q' x)‖ ^ 2) =
      fun x ↦ ∑ k : Fin 6, (if (voigtEquiv.symm k).1.1 = (voigtEquiv.symm k).1.2 then (1 : ℝ)
        else 2) ^ 2 * (E (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2 x) ^ 2 := funext fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, strainVoigtVec_apply]; simp only [Matrix.of_apply]
    split_ifs <;> ring
  rw [hcon]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  exact (Lp.memLp (E (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2)).integrable_sq.const_mul _

private lemma integrable_elastic_quad_form (Ω : Opens Space3)
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (E : StrainLp Ω) (hEsymm : ∀ x : Space3, (Matrix.of fun p q' ↦ E p q' x).IsSymm) :
    Integrable (fun x ↦
      ⟪(c x).toEuclideanLin (strainVoigtVec (Matrix.of fun p q' ↦ E p q' x)),
        strainVoigtVec (Matrix.of fun p q' ↦ E p q' x)⟫_ℝ)
      (volume.restrict (Ω : Set Space3)) := by
  have hcon : (fun x ↦
      ⟪(c x).toEuclideanLin (strainVoigtVec (Matrix.of fun p q' ↦ E p q' x)),
        strainVoigtVec (Matrix.of fun p q' ↦ E p q' x)⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q' * E p q' x * E i j x := funext fun x ↦
    (voigt_tensor_contraction (c x) (hEsymm x) (hEsymm x)).symm
  rw [hcon]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q' _ ↦
      integrable_strainLp_bilinear_term Ω hc_meas hc_bdd E E i j p q'

private lemma strainVoigtVec_affineBoundary_sum_ae (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (ω : VoigtVec) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      strainVoigtVec (Matrix.of fun p q' ↦ TauCeti.PDE.sobolevSymmStrainL
        (∑ a : Fin 6, (ω a) • affineBoundaryDisp Ω hΩ
          (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2) p q' x) = ω := by
  let pPair : Fin 6 → Fin 3 × Fin 3 := fun a ↦ (voigtEquiv.symm a).1
  filter_upwards [ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
      strain_finsetSum_apply_ae Finset.univ (fun a ↦
        (ω a) • affineBoundaryDisp Ω hΩ (pPair a).1 (pPair a).2) p q',
    ae_all_iff.mpr fun a : Fin 6 ↦ ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
      strain_smul_apply_ae (ω a) (affineBoundaryDisp Ω hΩ (pPair a).1 (pPair a).2) p q',
    ae_all_iff.mpr fun a : Fin 6 ↦ ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
      affineBoundaryDisp_strain_ae Ω hΩ (pPair a).1 (pPair a).2 p q'] with x hsum hsmul haff
  have hE : (Matrix.of fun p q' ↦ TauCeti.PDE.sobolevSymmStrainL
      (∑ a : Fin 6, (ω a) • affineBoundaryDisp Ω hΩ (pPair a).1 (pPair a).2) p q' x) =
      ∑ a : Fin 6, ω a • affineBoundaryStrainMatrix (pPair a).1 (pPair a).2 := by
    ext p q'; simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsum p q']; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hsmul a p q', haff a p q']
  rw [hE, strainVoigtVec_finsetSum]
  have hterm : ∀ a : Fin 6, strainVoigtVec
      (ω a • affineBoundaryStrainMatrix (pPair a).1 (pPair a).2) =
      ω a • EuclideanSpace.single a (1 : ℝ) := fun a ↦ by
    rw [strainVoigtVec_smul, affineBoundaryStrainMatrix_strainVoigtVec]
    congr 1; ext k
    have hvp : voigtPair (pPair a).1 (pPair a).2 = a := by
      dsimp only [pPair]
      rw [voigtPair_of_le (voigtEquiv.symm a).2, voigtEquiv.apply_symm_apply]
    rw [hvp]
  simp_rw [hterm]
  ext k; change (∑ a : Fin 6, ω a • EuclideanSpace.single a (1 : ℝ)).ofLp k = ω.ofLp k
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  simp

private lemma strainVoigtVec_homog_coord_eq {Ω : Opens Space3} (Eω : StrainLp Ω) (ω : VoigtVec)
    (k : Fin 6) (x : Space3) :
    strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x) k * ω k =
      ((if (voigtEquiv.symm k).1.1 = (voigtEquiv.symm k).1.2 then (1 : ℝ) else 2) * ω k) *
        Eω (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2 x := by
  rw [strainVoigtVec_apply]; simp only [Matrix.of_apply]; split_ifs <;> ring

private lemma strainVoigtVec_homog_coord_int_zero (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (Eω : StrainLp Ω)
    (hZero : ∀ p q : Fin 3, ∫ x in (Ω : Set Space3), Eω p q x = 0) (ω : VoigtVec) (k : Fin 6) :
    Integrable (fun x ↦ strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x) k * ω k)
        (volume.restrict (Ω : Set Space3)) ∧
      ∫ x in (Ω : Set Space3), strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x) k * ω k = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  let p := (voigtEquiv.symm k).1.1
  let q := (voigtEquiv.symm k).1.2
  have hfun : (fun x ↦ strainVoigtVec (Matrix.of fun p' q' ↦ Eω p' q' x) k * ω k) =
      fun x ↦ ((if p = q then (1 : ℝ) else 2) * ω k) * Eω p q x :=
    funext fun x ↦ strainVoigtVec_homog_coord_eq Eω ω k x
  rw [hfun]
  refine ⟨((Lp.memLp (Eω p q)).integrable one_le_two).const_mul _, ?_⟩
  rw [integral_const_mul, hZero p q, mul_zero]

private lemma two_mul_inner_voigt_eq (v ω : VoigtVec) :
    2 * ⟪v, ω⟫_ℝ = 2 * ∑ k : Fin 6, v k * ω k := by
  congr 1; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma strainVoigtVec_homog_cross_integral (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (Eω : StrainLp Ω)
    (hZero : ∀ p q : Fin 3, ∫ x in (Ω : Set Space3), Eω p q x = 0) (ω : VoigtVec) :
    Integrable (fun x ↦ 2 * ⟪strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x), ω⟫_ℝ +
        ‖ω‖ ^ 2) (volume.restrict (Ω : Set Space3)) ∧
      ∫ x in (Ω : Set Space3), (2 * ⟪strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x), ω⟫_ℝ +
        ‖ω‖ ^ 2) = (volume (Ω : Set Space3)).toReal * ‖ω‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  have hk : ∀ k : Fin 6,
      Integrable (fun x ↦ strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x) k * ω k)
        (volume.restrict (Ω : Set Space3)) ∧
      ∫ x in (Ω : Set Space3), strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x) k * ω k = 0 :=
    fun k ↦ strainVoigtVec_homog_coord_int_zero Ω hΩ Eω hZero ω k
  have hCross2 : Integrable
      (fun x ↦ 2 * ⟪strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x), ω⟫_ℝ)
      (volume.restrict (Ω : Set Space3)) :=
    ((integrable_finsetSum _ fun k _ ↦ (hk k).1).const_mul 2).congr
      (Eventually.of_forall fun x ↦ (two_mul_inner_voigt_eq _ ω).symm)
  refine ⟨hCross2.add (integrable_const _), ?_⟩
  rw [integral_add hCross2 (integrable_const _),
    show ∫ x in (Ω : Set Space3),
        2 * ⟪strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x), ω⟫_ℝ = 0 by
      simp_rw [two_mul_inner_voigt_eq]
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hk k).1,
        Finset.sum_eq_zero fun k _ ↦ (hk k).2, mul_zero], zero_add, integral_const,
    Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]

private lemma strain_rayleigh_of_homog_add_ae (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (Eω Eaff : StrainLp Ω)
    (hZero : ∀ p q : Fin 3, ∫ x in (Ω : Set Space3), Eω p q x = 0) (ω : VoigtVec)
    (hAff_ae : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      strainVoigtVec (Matrix.of fun p q' ↦ Eaff p q' x) = ω) :
    (volume (Ω : Set Space3)).toReal * ‖ω‖ ^ 2 ≤
      ∫ x in (Ω : Set Space3),
        ‖strainVoigtVec (Matrix.of fun p q' ↦ (Eω + Eaff) p q' x)‖ ^ 2 := by
  obtain ⟨hCross_int, hCross_eq⟩ := strainVoigtVec_homog_cross_integral Ω hΩ Eω hZero ω
  rw [← hCross_eq]
  refine integral_mono_ae hCross_int (integrable_strainVoigtVec_norm_sq Ω (Eω + Eaff)) ?_
  filter_upwards [hAff_ae, ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
    Lp.coeFn_add (Eω p q') (Eaff p q')] with x hxaff hadd
  have hEt : (Matrix.of fun p q' ↦ (Eω + Eaff) p q' x) =
      (Matrix.of fun p q' ↦ Eω p q' x) + (Matrix.of fun p q' ↦ Eaff p q' x) := by
    ext p q'; simp only [Matrix.of_apply, Matrix.add_apply]
    rw [PiLp.add_apply, PiLp.add_apply, hadd p q', Pi.add_apply]
  rw [hEt, strainVoigtVec_add, hxaff, norm_add_sq_real]
  linarith [sq_nonneg ‖strainVoigtVec (Matrix.of fun p q' ↦ Eω p q' x)‖]

private lemma strainLp_finsetSum_smul_ae (Ω : Opens Space3) (ω : VoigtVec)
    (Etilde : Fin 6 → StrainLp Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      strainVoigtVec (Matrix.of fun p q' ↦ (∑ a : Fin 6, ω a • Etilde a) p q' x) =
        ∑ a : Fin 6, ω a • strainVoigtVec (Matrix.of fun p q' ↦ Etilde a p q' x) := by
  filter_upwards [ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
      strainLp_finsetSum_apply_ae Finset.univ (fun b ↦ ω b • Etilde b) p q',
    ae_all_iff.mpr fun b : Fin 6 ↦ ae_all_iff.mpr fun p : Fin 3 ↦ ae_all_iff.mpr fun q' : Fin 3 ↦
      (by rw [PiLp.smul_apply, PiLp.smul_apply]; exact Lp.coeFn_smul (ω b) (Etilde b p q') :
        ∀ᵐ x ∂volume.restrict (Ω : Set Space3), (ω b • Etilde b) p q' x =
          ω b * Etilde b p q' x)] with x hsum hsmul
  have hmat : (Matrix.of fun p q' ↦ (∑ a : Fin 6, ω a • Etilde a) p q' x) =
      ∑ a : Fin 6, ω a • Matrix.of (fun p q' ↦ Etilde a p q' x) := by
    ext p q'; simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsum p q']; exact Finset.sum_congr rfl fun a _ ↦ hsmul a p q'
  rw [hmat, strainVoigtVec_finsetSum]
  exact Finset.sum_congr rfl fun a _ ↦ strainVoigtVec_smul (ω a) _

private lemma effective_quad_form_eq_integral (Ω : Opens Space3)
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (effMat : Matrix (Fin 6) (Fin 6) ℝ) (ω : VoigtVec)
    (Etilde : Fin 6 → StrainLp Ω) (Etot : StrainLp Ω)
    (hSymm : ∀ a : Fin 6, ∀ x : Space3, (Matrix.of fun p q' ↦ Etilde a p q' x).IsSymm)
    (hEtot : Etot = ∑ a : Fin 6, ω a • Etilde a)
    (heff : ∀ a b : Fin 6, (volume (Ω : Set Space3)).toReal * effMat a b =
      ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q' * Etilde b p q' x * Etilde a i j x) :
    (volume (Ω : Set Space3)).toReal * ⟪effMat.toEuclideanLin ω, ω⟫_ℝ =
      ∫ x in (Ω : Set Space3), ⟪(c x).toEuclideanLin (strainVoigtVec (Matrix.of fun p q' ↦
        Etot p q' x)), strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)⟫_ℝ := by
  subst hEtot
  let μ := volume.restrict (Ω : Set Space3)
  have hinner : ⟪effMat.toEuclideanLin ω, ω⟫_ℝ =
      ∑ a : Fin 6, ∑ b : Fin 6, (ω a * ω b) * effMat a b := by
    rw [PiLp.inner_apply]
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  let vBasis : Fin 6 → Space3 → VoigtVec := fun a x ↦
    strainVoigtVec (Matrix.of fun p q' ↦ Etilde a p q' x)
  have hterm_eq : ∀ a b : Fin 6, ∀ x : Space3,
      (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ =
      (ω a * ω b) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q' * Etilde b p q' x * Etilde a i j x :=
    fun a b x ↦ by
      dsimp only [vBasis]
      rw [← voigt_tensor_contraction (c x) (hSymm b x) (hSymm a x)]
      simp only [Matrix.of_apply]
  have hint_ab : ∀ a b : Fin 6, Integrable (fun x ↦
      (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ) μ := fun a b ↦ by
    rw [show (fun x ↦ (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ) =
        fun x ↦ (ω a * ω b) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q' : Fin 3,
          elasticityTensorOfMatrix (c x) i j p q' * Etilde b p q' x * Etilde a i j x from
        funext (hterm_eq a b)]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q' _ ↦
        integrable_strainLp_bilinear_term Ω hc_meas hc_bdd (Etilde b) (Etilde a)
          i j p q').const_mul _
  rw [hinner, Finset.mul_sum]
  have hsum_ab : (∑ a : Fin 6, (volume (Ω : Set Space3)).toReal *
      ∑ b : Fin 6, (ω a * ω b) * effMat a b) =
      ∑ a : Fin 6, ∑ b : Fin 6, ∫ x in (Ω : Set Space3),
        (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (volume (Ω : Set Space3)).toReal * ((ω a * ω b) * effMat a b) =
        (ω a * ω b) * ((volume (Ω : Set Space3)).toReal * effMat a b) by ring,
      heff a b, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hterm_eq a b x).symm)
  have hsum_in1 : ∀ a : Fin 6, (∑ b : Fin 6, ∫ x in (Ω : Set Space3),
      (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ) =
      ∫ x in (Ω : Set Space3), ∑ b : Fin 6,
        (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ :=
    fun a ↦ (integral_finsetSum Finset.univ fun b _ ↦ hint_ab a b).symm
  have hsum_in2 : (∑ a : Fin 6, ∫ x in (Ω : Set Space3), ∑ b : Fin 6,
      (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ) =
      ∫ x in (Ω : Set Space3), ∑ a : Fin 6, ∑ b : Fin 6,
        (ω a * ω b) * ⟪(c x).toEuclideanLin (vBasis b x), vBasis a x⟫_ℝ :=
    (integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint_ab a b).symm
  rw [hsum_ab]; simp_rw [hsum_in1]; rw [hsum_in2]
  refine integral_congr_ae ?_
  filter_upwards [strainLp_finsetSum_smul_ae Ω ω Etilde] with x hvTot
  dsimp only [vBasis] at *
  rw [hvTot, map_sum, sum_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]; ring

private lemma detEffectiveMatrix_rayleigh_coercive_strainLp {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (ω : VoigtVec) (Eω Eaff Etot : StrainLp Ω)
    (hEtot : Etot = Eω + Eaff)
    (hSymmTot : ∀ x : Space3, (Matrix.of fun p q' ↦ Etot p q' x).IsSymm)
    (hZero : ∀ p q' : Fin 3, ∫ x in (Ω : Set Space3), Eω p q' x = 0)
    (hAff_ae : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      strainVoigtVec (Matrix.of fun p q' ↦ Eaff p q' x) = ω)
    (hQuad_eq : (volume (Ω : Set Space3)).toReal *
        ⟪(detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).toEuclideanLin ω, ω⟫_ℝ =
      ∫ x in (Ω : Set Space3), ⟪(detElasticityMatrix C₀ ε δc χ q S ξ x).toEuclideanLin
        (strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)),
        strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)⟫_ℝ) :
    coercivityConst c₀ ε * ‖ω‖ ^ 2 ≤
      ⟪(detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).toEuclideanLin ω, ω⟫_ℝ := by
  have hvol_pos : 0 < (volume (Ω : Set Space3)).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ.measure_lt_top.ne
  have hcb := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
  have hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ≤ M :=
    ⟨hcb.2.2.choose, fun x _ ↦ hcb.2.2.choose_spec x⟩
  have hStrain_ge : (volume (Ω : Set Space3)).toReal * ‖ω‖ ^ 2 ≤
      ∫ x in (Ω : Set Space3), ‖strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)‖ ^ 2 := by
    rw [hEtot]; exact strain_rayleigh_of_homog_add_ae Ω hΩ Eω Eaff hZero ω hAff_ae
  have hcε_pos : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  have hLower_pt : ∀ x : Space3, coercivityConst c₀ ε *
        ‖strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)‖ ^ 2 ≤
      ⟪(detElasticityMatrix C₀ ε δc χ q S ξ x).toEuclideanLin
        (strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)),
        strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)⟫_ℝ := fun x ↦ by
    have hpos : (detUnitMatrixField δc χ q S ξ x).PosDef := by
      rw [detUnitMatrixField_def]; exact (posDef_gramMatrixField hδ₀ hδ₁ _).2.2
    let sv : VoigtVec := strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)
    have h1 := rayleigh_lower_bound_elasticityFieldMatrix C₀ hε hpos sv
    rw [← detElasticityMatrix_def] at h1
    calc coercivityConst c₀ ε * ‖sv‖ ^ 2
        = (ε / (1 + ε)) * (c₀ * ‖sv‖ ^ 2) := by rw [coercivityConst_apply]; ring
      _ ≤ (ε / (1 + ε)) * ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin sv, sv⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hC₀ sv) (by positivity)
      _ ≤ _ := h1
  have hMain : (volume (Ω : Set Space3)).toReal * (coercivityConst c₀ ε * ‖ω‖ ^ 2) ≤
      (volume (Ω : Set Space3)).toReal *
        ⟪(detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).toEuclideanLin ω, ω⟫_ℝ := by
    calc (volume (Ω : Set Space3)).toReal * (coercivityConst c₀ ε * ‖ω‖ ^ 2)
        = coercivityConst c₀ ε * ((volume (Ω : Set Space3)).toReal * ‖ω‖ ^ 2) := by ring
      _ ≤ coercivityConst c₀ ε * ∫ x in (Ω : Set Space3),
            ‖strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hStrain_ge hcε_pos.le
      _ = ∫ x in (Ω : Set Space3), coercivityConst c₀ ε *
            ‖strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)‖ ^ 2 :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ x in (Ω : Set Space3), ⟪(detElasticityMatrix C₀ ε δc χ q S ξ x).toEuclideanLin
            (strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)),
            strainVoigtVec (Matrix.of fun p q' ↦ Etot p q' x)⟫_ℝ :=
          integral_mono ((integrable_strainVoigtVec_norm_sq Ω Etot).const_mul _)
            (integrable_elastic_quad_form Ω _ (hcb.2.1 Ω) hc_bdd Etot hSymmTot) hLower_pt
      _ = _ := hQuad_eq.symm
  exact le_of_mul_le_mul_left hMain hvol_pos

/-- Sharp Rayleigh coercivity bound
`c̲_ε ‖ω‖₂² ≤ ⟨[c^{eff}(S, ξ)] ω, ω⟩₂` for any bounded nonempty open domain `Ω ⊆ ℝ³`. -/
theorem detEffectiveMatrix_rayleigh_coercive {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (ω : VoigtVec) :
    coercivityConst c₀ ε * ‖ω‖ ^ 2 ≤
      ⟪(detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).toEuclideanLin ω, ω⟫_ℝ := by
  have hcb := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
  have hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ≤ M :=
    ⟨hcb.2.2.choose, fun x _ ↦ hcb.2.2.choose_spec x⟩
  let uω : TauCeti.PDE.SobolevH10Vec Ω := ∑ a : Fin 6,
    (ω a) • detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
      (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2
  let uAff : TauCeti.PDE.SobolevH1Vec Ω := ∑ a : Fin 6,
    (ω a) • affineBoundaryDisp Ω hΩ (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2
  let uTot : TauCeti.PDE.SobolevH1Vec Ω := TauCeti.PDE.sobolevH10VecInclL uω + uAff
  have huTot_eq : uTot = ∑ a : Fin 6,
      (ω a) • detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
        (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 := by
    dsimp only [uTot, uω, uAff]
    rw [_root_.map_sum (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)) _ Finset.univ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [(TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)).map_smul,
      detNonhomogSolution_def Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
        (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2]
    exact (smul_add _ _ _).symm
  let Etilde : Fin 6 → StrainLp Ω := fun a ↦ TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)
    (detNonhomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
      (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2)
  have hEtot_sum :
      TauCeti.PDE.sobolevSymmStrainL (Ω := Ω) uTot = ∑ a : Fin 6, ω a • Etilde a := by
    rw [huTot_eq, _root_.map_sum (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)) _ Finset.univ]
    exact Finset.sum_congr rfl fun a _ ↦ (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)).map_smul _ _
  have hQuad_eq := effective_quad_form_eq_integral Ω (detElasticityMatrix C₀ ε δc χ q S ξ)
    (hcb.2.1 Ω) hc_bdd (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ) ω Etilde
    (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω) uTot) (fun a x ↦ strain_matrix_isSymm _ x) hEtot_sum
    fun a b ↦ by
      rw [detEffectiveMatrix_apply]
      exact volume_mul_detEffectiveTensor Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ _ _ _ _
  exact detEffectiveMatrix_rayleigh_coercive_strainLp Ω hΩ hΩ_ne C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S ξ ω
    (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω) (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω) uω))
    (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω) uAff)
    (TauCeti.PDE.sobolevSymmStrainL (Ω := Ω) uTot)
    ((TauCeti.PDE.sobolevSymmStrainL (Ω := Ω)).map_add _ _) (strain_matrix_isSymm uTot)
    (strain_integral_sobolevSymmStrainL_eq_zero Ω hΩ uω)
    (strainVoigtVec_affineBoundary_sum_ae Ω hΩ ω) hQuad_eq

/-- Positive-definiteness `(detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).PosDef`
(`∈ 𝕄₆⁺`, Section 5.2) for any bounded nonempty open domain `Ω ⊆ ℝ³`. -/
theorem detEffectiveMatrix_posDef {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).PosDef := by
  obtain ⟨c₀, hc₀, hC₀⟩ := exists_rayleigh_lower_bound_posDefMatrix6 C₀
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (detEffectiveMatrix_isSymm Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ) fun v hv ↦ ?_
  let ω : VoigtVec := WithLp.toLp 2 v
  have hω_ne : ω ≠ 0 := fun h0 ↦ hv (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
  have hcoer := detEffectiveMatrix_rayleigh_coercive Ω hΩ hΩ_ne C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S ξ ω
  have hpos : 0 < coercivityConst c₀ ε * ‖ω‖ ^ 2 :=
    mul_pos hcε (sq_pos_of_pos (norm_pos_iff.mpr hω_ne))
  have hdot : star v ⬝ᵥ ((detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ) *ᵥ v) =
      ⟪(detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).toEuclideanLin ω, ω⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [ω, Matrix.toLpLin_apply, dotProduct]
  rw [hdot]; exact hpos.trans_le hcoer

/-- Deterministic effective elasticity matrix packaged in `𝕄₆⁺ = TauCeti.PosDefMatrix 6`. -/
def detEffectiveMatrixPosDef {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) : PosDefMatrix6 :=
  ⟨⟨detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ,
      detEffectiveMatrix_isSymm Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ⟩,
    detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ⟩

/-- Parameterized random effective elasticity matrix `[ℂ^{eff}(S)](ω) = [c^{eff}(S, Ξ(ω))]`. -/
def givenSEffectiveMatrix {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S (xiRandomVec Ψ Φ ω)

theorem givenSEffectiveMatrix_def {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    givenSEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S Ψ Φ ω =
      detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S (xiRandomVec Ψ Φ ω) := by
  unfold givenSEffectiveMatrix; rfl

/-- Random effective elasticity matrix `[ℂ̃^{eff}](ω) = [c^{eff}(S(ω), Ξ(ω))]` under uncertain
spectral measure (Sections 2 & 5.5). -/
def uncertainEffectiveMatrix {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S_rv : Θ → SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω)

theorem uncertainEffectiveMatrix_def {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S_rv : Θ → SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω =
      detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω) := by
  unfold uncertainEffectiveMatrix; rfl

/-- Pointwise positive-definiteness of `[ℂ^{eff}(S)](ω)` and `[ℂ̃^{eff}](ω)`. -/
theorem uncertainEffectiveMatrix_posDef {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S_rv : Θ → SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (ω : Θ) :
    (uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω).PosDef :=
  detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω)

/-! ### 2. Continuity, Measurability, and Proposition 5(iii) (`Eq. (64)`) -/

/-- Continuity of `ξ ↦ u^{ℓ r}(·; S, ξ)` in `ℋ = H¹₀(Ω; ℝ³)` for fixed `S` with nonzero
wavelength scales and positive spectral weight sum (Section 5.4(ii), Borel measurability). -/
theorem continuous_detHomogSolution_xi {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hS_w : ∀ j : Fin 3, S.1 j ≠ 0)
    (hS_amp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2) (ℓ r : Fin 3) :
    Continuous fun ξ : XiCoord νh ↦ detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r := by
  have hcont := detHomogSolution_continuousOn (U := ({S} : Set (SpectrumParam νh))) Ω hΩ C₀ hε hδ₀
    hδ₁ χ q (fun S' hS' ↦ by rcases hS' with rfl; exact hS_w)
    (fun S' hS' ↦ by rcases hS' with rfl; exact hS_amp) (fun _ ↦ continuousOn_singleton _ S) ℓ r
  exact hcont.comp_continuous (continuous_const.prodMk continuous_id)
    fun ξ ↦ ⟨Set.mem_singleton S, Set.mem_univ ξ⟩

/-- Joint continuity of `(S, ξ) ↦ ‖u^{ℓ r}(·; S, ξ)‖_ℋ` on `U ×ˢ univ`. -/
theorem continuousOn_strainNorm_detHomogSolution {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) {U : Set (SpectrumParam νh)}
    (hU_w : ∀ S ∈ U, ∀ j : Fin 3, S.1 j ≠ 0)
    (hU_amp : ∀ S ∈ U, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (hq : ∀ βh : HalfSpectralGrid νh, ContinuousOn (fun S : SpectrumParam νh ↦ q βh S.2) U)
    (ℓ r : Fin 3) :
    ContinuousOn (fun p : SpectrumParam νh × XiCoord νh ↦
        strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 ℓ r))
      (U ×ˢ Set.univ) := by
  have hcont_norm : Continuous (strainNorm Ω) := by
    rw [funext (strainNorm_def Ω)]
    exact continuous_norm.comp
      (TauCeti.PDE.sobolevSymmStrainL.continuous.comp TauCeti.PDE.sobolevH10VecInclL.continuous)
  exact hcont_norm.comp_continuousOn
    (detHomogSolution_continuousOn Ω hΩ C₀ hε hδ₀ hδ₁ χ q hU_w hU_amp hq ℓ r)

private lemma aestronglyMeasurable_of_continuousOn_paramSpaceS {νh : ℕ} {Θ β : Type*}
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

/-- **Proposition 5(iii)** for fixed `S` (`\label{proposition:5}`-(iii)):
`U^{ℓ r}(·; S) = u^{ℓ r}(·; S, Ξ)` has finite second-order strain norm in `L²(P)` with
`E{‖U^{ℓ r}(·; S)‖_ℋ²} ≤ 2 |Ω| c̲_ε⁻² E{Γ_ℂ²} < ∞`. -/
theorem memLp_strainNorm_homogSolution_givenS {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsFiniteMeasure P] (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hS_w : ∀ j : Fin 3, S.1 j ≠ 0)
    (hS_amp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) (ℓ r : Fin 3) :
    MemLp (fun ω ↦ strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S
        (xiRandomVec Ψ Φ ω) ℓ r)) 2 P ∧
      ∫ ω, strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S
          (xiRandomVec Ψ Φ ω) ℓ r) ^ 2 ∂P ≤
        (2 * (volume (Ω : Set Space3)).toReal / coercivityConst c₀ ε ^ 2) *
          ∫ ω, gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2 ∂P ∧
      ∃ γu : ℝ, 0 ≤ γu ∧
        ∫ ω, strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S
          (xiRandomVec Ψ Φ ω) ℓ r) ^ 2 ∂P = γu ^ 2 := by
  let uN : Θ → ℝ :=
    fun ω ↦ strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S (xiRandomVec Ψ Φ ω) ℓ r)
  have hcont_norm : Continuous (strainNorm Ω) := by
    rw [funext (strainNorm_def Ω)]
    exact continuous_norm.comp
      (TauCeti.PDE.sobolevSymmStrainL.continuous.comp TauCeti.PDE.sobolevH10VecInclL.continuous)
  have hcont_u : Continuous fun ξ : XiCoord νh ↦
      strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) :=
    hcont_norm.comp (continuous_detHomogSolution_xi Ω hΩ C₀ hε hδ₀ hδ₁ χ q S hS_w hS_amp ℓ r)
  have haesm : AEStronglyMeasurable uN P :=
    (hcont_u.measurable.comp_aemeasurable (aemeasurable_xiRandomVec hΨ hΦ)).aestronglyMeasurable
  let K : ℝ := √2 * √((volume (Ω : Set Space3)).toReal) / coercivityConst c₀ ε
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  have hK0 : 0 ≤ K := by positivity
  have hγ_mem := memLp_gammaBoundElasticityRV_four C₀ (Φ := Φ) hε hδ₀ hδ₁ hΨ
  have hpt : ∀ ω, ‖uN ω‖ ≤ K * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω := fun ω ↦ by
    dsimp only [K]
    rw [Real.norm_of_nonneg (strainNorm_nonneg _ _), gammaBoundElasticityRV_def]
    exact detHomogSolution_strainNorm_le Ω hΩ C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S hS_amp
      (xiRandomVec Ψ Φ ω) ℓ r
  have hLp : MemLp uN 2 P :=
    (hγ_mem.2.2.1.const_mul K).mono' haesm (Eventually.of_forall hpt)
  have hKsq : K ^ 2 = 2 * (volume (Ω : Set Space3)).toReal / coercivityConst c₀ ε ^ 2 := by
    dsimp only [K]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hint_bd : ∫ ω, uN ω ^ 2 ∂P ≤
      (2 * (volume (Ω : Set Space3)).toReal / coercivityConst c₀ ε ^ 2) *
        ∫ ω, gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2 ∂P := by
    rw [← hKsq, ← integral_const_mul]
    refine integral_mono hLp.integrable_sq (hγ_mem.2.2.2.1.const_mul (K ^ 2)) fun ω ↦ ?_
    have h1 := hpt ω
    rw [Real.norm_of_nonneg (strainNorm_nonneg _ _)] at h1
    nlinarith [pow_le_pow_left₀ (strainNorm_nonneg _ _) h1 2,
      show (K * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω) ^ 2 =
        K ^ 2 * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2 by ring]
  refine ⟨hLp, hint_bd, √(∫ ω, uN ω ^ 2 ∂P), Real.sqrt_nonneg _, ?_⟩
  exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm

/-- **Proposition 5(iii)** with random uncertain spectrum parameter `S(ω)`:
`ω ↦ ‖u^{ℓ r}(·; S(ω), Ξ(ω))‖_ℋ` belongs to `L²(P)` with the same uniform second-moment bound
`2 |Ω| c̲_ε⁻² E{Γ_ℂ²} < ∞`. -/
theorem memLp_strainNorm_homogSolution_uncertain {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsFiniteMeasure P] (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh))
    (hAmpY : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {wMin wMax : Fin 3 → ℝ} (hwMin : ∀ j : Fin 3, 0 < wMin j)
    {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) (ℓ r : Fin 3) :
    MemLp (fun ω ↦ strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q (S_rv ω)
        (xiRandomVec Ψ Φ ω) ℓ r)) 2 P ∧
      ∫ ω, strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q (S_rv ω)
          (xiRandomVec Ψ Φ ω) ℓ r) ^ 2 ∂P ≤
        (2 * (volume (Ω : Set Space3)).toReal / coercivityConst c₀ ε ^ 2) *
          ∫ ω, gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2 ∂P := by
  let uN : Θ → ℝ := fun ω ↦
    strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω) ℓ r)
  have hcont_on := continuousOn_strainNorm_detHomogSolution (U := paramSpaceS νh wMin wMax) Ω hΩ C₀
    hε hδ₀ hδ₁ χ q
    (fun S hS j ↦
      (lt_of_lt_of_le (hwMin j) ((mem_paramSpaceW_iff _ _ _).mp ((mem_paramSpaceS_iff _ _ _ _).mp
        hS).1 j).1).ne')
    (fun S hS ↦ hAmpY S.2 ((mem_paramSpaceS_iff _ _ _ _).mp hS).2)
    (fun βh ↦ (hq βh).comp continuous_snd.continuousOn fun S hS ↦
      ((mem_paramSpaceS_iff _ _ _ _).mp hS).2) ℓ r
  have haesm : AEStronglyMeasurable uN P :=
    aestronglyMeasurable_of_continuousOn_paramSpaceS hcont_on hS_meas hS_mem hΨ hΦ
  let K : ℝ := √2 * √((volume (Ω : Set Space3)).toReal) / coercivityConst c₀ ε
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  have hK0 : 0 ≤ K := by positivity
  have hγ_mem := memLp_gammaBoundElasticityRV_four C₀ (Φ := Φ) hε hδ₀ hδ₁ hΨ
  have hpt : ∀ᵐ ω ∂P, ‖uN ω‖ ≤ K * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω := by
    filter_upwards [hS_mem] with ω hS
    dsimp only [K]
    rw [Real.norm_of_nonneg (strainNorm_nonneg _ _), gammaBoundElasticityRV_def]
    exact detHomogSolution_strainNorm_le Ω hΩ C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q (S_rv ω)
      (hAmpY _ ((mem_paramSpaceS_iff _ _ _ _).mp hS).2) (xiRandomVec Ψ Φ ω) ℓ r
  have hLp : MemLp uN 2 P := (hγ_mem.2.2.1.const_mul K).mono' haesm hpt
  have hKsq : K ^ 2 = 2 * (volume (Ω : Set Space3)).toReal / coercivityConst c₀ ε ^ 2 := by
    dsimp only [K]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt ENNReal.toReal_nonneg]
  refine ⟨hLp, ?_⟩
  rw [← hKsq, ← integral_const_mul]
  refine integral_mono_ae hLp.integrable_sq (hγ_mem.2.2.2.1.const_mul (K ^ 2)) ?_
  filter_upwards [hpt] with ω hω
  rw [Real.norm_of_nonneg (strainNorm_nonneg _ _)] at hω
  nlinarith [pow_le_pow_left₀ (strainNorm_nonneg _ _) hω 2,
    show (K * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω) ^ 2 =
      K ^ 2 * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2 by ring]

/-! ### 3. Ordered Eigenvalues and Operator Norm -/

/-- Decreasing ordered positive eigenvalues `λ₁(S, ξ) ≥ … ≥ λ₆(S, ξ) > 0` of the effective
elasticity matrix `[c^{eff}(S, ξ)] ∈ 𝕄₆⁺` (Section 5.5). -/
def detEffectiveEigenvalues {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) : Fin 6 → ℝ :=
  (detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ).isHermitian.eigenvalues₀

theorem detEffectiveEigenvalues_def {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ =
      (detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ).isHermitian.eigenvalues₀ := by
  unfold detEffectiveEigenvalues; rfl

/-- Strict positivity `0 < λ_k(S, ξ)` for all `k ∈ Fin 6`. -/
theorem detEffectiveEigenvalues_pos {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (k : Fin 6) :
    0 < detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ k := by
  have hpd := detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ
  let k' : Fin (Fintype.card (Fin 6)) := Fin.cast (Fintype.card_fin 6).symm k
  rw [detEffectiveEigenvalues_def]
  change 0 < hpd.isHermitian.eigenvalues₀ k'
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hpd.isHermitian k']
  exact hpd.eigenvalues_pos _

/-- Nonincreasing ordering `λ₁(S, ξ) ≥ … ≥ λ₆(S, ξ)` of `detEffectiveEigenvalues`. -/
theorem detEffectiveEigenvalues_antitone {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    Antitone (detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ) :=
  (detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ).isHermitian.eigenvalues₀_antitone

private lemma matrixOpNorm_posDef {A : Matrix (Fin 6) (Fin 6) ℝ} (hA : A.PosDef) :
    matrixOpNorm A = hA.isHermitian.eigenvalues₀ 0 := by
  let hS := hA.isHermitian
  let b := hS.eigenvectorBasis
  let e : Fin (Fintype.card (Fin 6)) ≃ Fin 6 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
  have hl0_pos : 0 < hS.eigenvalues₀ 0 := by
    rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hS 0]
    exact hA.eigenvalues_pos _
  refine le_antisymm ?_ ?_
  · rw [matrixOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hl0_pos.le fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hl0_pos.le (norm_nonneg x))
    rw [mul_pow, ← b.repr.norm_map x]
    change ‖A.toEuclideanLin x‖ ^ 2 ≤ (hS.eigenvalues₀ 0) ^ 2 * ‖b.repr x‖ ^ 2
    rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis A.toEuclideanLin b
      hS.toEuclideanLin_eigenvectorBasis x, EuclideanSpace.norm_sq_eq (b.repr x), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : hS.eigenvalues j ≤ hS.eigenvalues₀ 0 := by
      have h1 := hS.eigenvalues₀_antitone (Fin.zero_le (e.symm j))
      simpa only [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hS (e.symm j), e,
        Equiv.apply_symm_apply] using h1
    have hnn : 0 < hS.eigenvalues j := hA.eigenvalues_pos j
    have hsq : ‖hS.eigenvalues j‖ ^ 2 ≤ (hS.eigenvalues₀ 0) ^ 2 := by
      rw [Real.norm_of_nonneg hnn.le]
      exact pow_le_pow_left₀ hnn.le hle 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · let j₀ := e 0
    let x : VoigtVec := b j₀
    have hx_norm : ‖x‖ = 1 := b.orthonormal.norm_eq_one j₀
    have hAx : A.toEuclideanLin.toContinuousLinearMap x = (hS.eigenvalues₀ 0) • x := by
      change A.toEuclideanLin (b j₀) = (hS.eigenvalues₀ 0) • (b j₀)
      rw [hS.toEuclideanLin_eigenvectorBasis j₀,
        Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hS 0, RCLike.ofReal_real_eq_id, id_eq]
    have hbound := ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap x
    rw [hAx, norm_smul, hx_norm, mul_one, mul_one, Real.norm_of_nonneg hl0_pos.le,
      ← matrixOpNorm_def] at hbound
    exact hbound

private lemma sum_eigenvalues₀_sq_posDef {A : Matrix (Fin 6) (Fin 6) ℝ} (hA : A.PosDef) :
    ∑ k : Fin 6, hA.isHermitian.eigenvalues₀ k ^ 2 = frobeniusNorm A ^ 2 := by
  let hS := hA.isHermitian
  let e : Fin (Fintype.card (Fin 6)) ≃ Fin 6 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
  have h1 : ∑ k : Fin 6, hS.eigenvalues₀ k ^ 2 = ∑ j : Fin 6, hS.eigenvalues j ^ 2 :=
    Fintype.sum_equiv e (fun k ↦ hS.eigenvalues₀ k ^ 2) (fun j ↦ hS.eigenvalues j ^ 2) fun k ↦ by
      rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hS k]
  have htr : (A ^ 2).trace = ∑ j : Fin 6, hS.eigenvalues j ^ 2 :=
    hS.trace_pow_eq_sum_eigenvalues_pow 2
  have hA2 : (A ^ 2).trace = frobeniusNorm A ^ 2 := by
    have hsymm : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
    rw [sq]; nth_rw 1 [← hsymm]
    rw [← frobeniusInner_def, frobeniusInner_apply, frobeniusNorm_sq]; simp_rw [sq]
  rw [h1, ← htr, hA2]

/-- Operator norm identity `‖[c^{eff}(S, ξ)]‖₂ = λ₁(S, ξ)` (Section 5.5). -/
theorem matrixOpNorm_detEffectiveMatrix {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    matrixOpNorm (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ) =
      detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ 0 :=
  matrixOpNorm_posDef (detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ)

/-- Spectral Frobenius norm identity `∑_{k=1}⁶ λ_k(S, ξ)² = ‖[c^{eff}(S, ξ)]‖_F²`. -/
theorem sum_detEffectiveEigenvalues_sq {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    ∑ k : Fin 6, detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ k ^ 2 =
      frobeniusNorm (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ) ^ 2 :=
  sum_eigenvalues₀_sq_posDef (detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ)

/-- Random ordered eigenvalues `λ_j(S, Ξ(ω))` of `[ℂ^{eff}(S)](ω)` for fixed `S`. -/
def givenSEffectiveEigenvalues {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (ω : Θ) : Fin 6 → ℝ :=
  detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S (xiRandomVec Ψ Φ ω)

theorem givenSEffectiveEigenvalues_def {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (ω : Θ) :
    givenSEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S Ψ Φ ω =
      detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S (xiRandomVec Ψ Φ ω) := by
  unfold givenSEffectiveEigenvalues; rfl

/-- Random ordered eigenvalues `Λ̃_j(ω) = λ_j(S(ω), Ξ(ω))` of `[ℂ̃^{eff}](ω)` (Section 5.5). -/
def uncertainEffectiveEigenvalues {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S_rv : Θ → SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (ω : Θ) : Fin 6 → ℝ :=
  detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω)

theorem uncertainEffectiveEigenvalues_def {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S_rv : Θ → SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (ω : Θ) :
    uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω =
      detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω) := by
  unfold uncertainEffectiveEigenvalues; rfl

/-- Random operator norm `‖[ℂ̃^{eff}]‖₂ = Λ̃₁` (Section 5.5). -/
theorem matrixOpNorm_uncertainEffectiveMatrix {νh : ℕ} {Θ : Type*} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S_rv : Θ → SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (ω : Θ) :
    matrixOpNorm (uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω) =
      uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω 0 :=
  matrixOpNorm_detEffectiveMatrix Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω)

end Papers.arxiv_2106_07706
end
