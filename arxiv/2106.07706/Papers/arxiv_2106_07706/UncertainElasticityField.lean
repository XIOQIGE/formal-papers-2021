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
public import Papers.arxiv_2106_07706.GammaTransform
public import Papers.arxiv_2106_07706.GaussianField
public import Papers.arxiv_2106_07706.MatrixRandomField

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Stochastic Germ, Parameterized Fields, and Uniform Bound `Γ_C`

This module formalizes the stochastic germ `Ξ`, the parameterized coordinate and matrix fields
`[C(·; S)]` and `[ℂ(·; S)]`, the uniform Frobenius bound `Γ_C`, and exact moment / Jensen
comparisons for Proposition 4 of Christian Soize, *Stochastic elliptic operators defined by
non-gaussian random fields with uncertain spectrum* (`arXiv:2106.07706v1`), proved under standard
Lean axioms. See `Papers.arxiv_2106_07706.UncertainElasticityRegularity` for spatial regularity,
Corollary 1, and Definition 8 (`[ℂ̃]`).

## Main declarations

* `xiGermFamily`, `xiRandomVec`, `iIndepFun_slice_of_xiGermFamily`, `aemeasurable_xiRandomVec`,
  `measurableSet_paramSpaceXi`, `ae_mem_paramSpaceXi`, `memLp_xiToEuclidean_two`
* `gaussianCoordField`, `unitMatrixFieldGivenS`, `elasticityFieldGivenS`,
  `iIndepFun_gaussianCoordField`, `gaussianCoordField_gaussian_and_normalized`
* `gaussianSynthesisMap_sq_le`, `frobeniusNorm_gramMatrixField_le`,
  `frobeniusNorm_detUnitMatrixField_le`, `gammaBoundCRV`, `gammaBoundCRV_pos`,
  `ae_frobeniusNorm_unitMatrixFieldGivenS_le`, `memLp_gammaBoundCRV_four`,
  `integral_gammaBoundCRV`, `integral_sq_gammaBoundCRV`,
  `integral_sq_gammaBoundCRV_lt_rayleigh_integral`, `exists_probSpace_gammaBoundCRV_sq_lt`

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 776–854 and
  988–994): `\label{definition:7}`, and Section
  5.4(i).

## Formalization Notes

* In `arXiv:2106.07706v1`, `\label{proposition:4}` (line 852) writes `E{Γ_C^p}` (`p = 2, 4`) as
  `2 (2 σ_c²)^p ∫_0^{+∞} (2 ∑_m α_m + 27 ν z²)^p z exp(-z²) dz`. Since `Γ_C` sums `21 × ν`
  independent copies `(Z_β^{mn})²`, strict convexity makes the single-variable integral a strict
  upper bound (`>`) for `νh ≥ 1`, `δ_c > 0`, while preserving `E{Γ_C^2}, E{Γ_C^4} < ∞`; see
  `integral_sq_gammaBoundCRV`,
  `integral_sq_gammaBoundCRV_lt_rayleigh_integral`, `exists_probSpace_gammaBoundCRV_sq_lt`, and
  `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Stochastic Germ `Ξ` and Parameterized Coordinate Fields -/

/-- Indexed family of `2 × 21 × ν` uniform variables `(Ψ^{mn}_β, Φ^{mn}_β)` generating `Ξ`. -/
def xiGermFamily {νh : ℕ} {Θ : Type*} (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (p : TauCeti.upperTriangle 6 × (SpectralGrid νh ⊕ SpectralGrid νh)) (ω : Θ) : ℝ :=
  Sum.elim (Ψ p.1) (Φ p.1) p.2 ω
theorem xiGermFamily_def {νh : ℕ} {Θ : Type*}
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (p : TauCeti.upperTriangle 6 × (SpectralGrid νh ⊕ SpectralGrid νh)) (ω : Θ) :
    xiGermFamily Ψ Φ p ω = Sum.elim (Ψ p.1) (Φ p.1) p.2 ω := by unfold xiGermFamily; rfl
@[simp] theorem xiGermFamily_inl {νh : ℕ} {Θ : Type*}
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (mn : TauCeti.upperTriangle 6)
    (β : SpectralGrid νh) (ω : Θ) :
    xiGermFamily Ψ Φ (mn, Sum.inl β) ω = Ψ mn β ω := by unfold xiGermFamily; rfl
@[simp] theorem xiGermFamily_inr {νh : ℕ} {Θ : Type*}
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (mn : TauCeti.upperTriangle 6)
    (β : SpectralGrid νh) (ω : Θ) :
    xiGermFamily Ψ Φ (mn, Sum.inr β) ω = Φ mn β ω := by unfold xiGermFamily; rfl

/-- Dimension count `n_ξ = 2 × 21 × (2 ν̂_s)³` of the stochastic germ index type. -/
theorem card_xiGermIndex (νh : ℕ) :
    Fintype.card (TauCeti.upperTriangle 6 × (SpectralGrid νh ⊕ SpectralGrid νh)) =
      2 * 21 * (2 * νh) ^ 3 := by
  have h21 : Fintype.card (TauCeti.upperTriangle 6) = 21 := by decide
  rw [Fintype.card_prod, Fintype.card_sum, h21, card_spectralGrid]; ring

/-- Stochastic germ vector `Ξ(ω) = ((√(-log Ψ^{mn}_β(ω))), (Φ^{mn}_β(ω))) ∈ ℝ^{n_ξ}`. -/
def xiRandomVec {νh : ℕ} {Θ : Type*} (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (ω : Θ) : XiCoord νh := (fun mn β ↦ rayleighAmplitude (Ψ mn β ω), fun mn β ↦ Φ mn β ω)
theorem xiRandomVec_def {νh : ℕ} {Θ : Type*}
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) : xiRandomVec Ψ Φ ω =
      (fun mn β ↦ rayleighAmplitude (Ψ mn β ω), fun mn β ↦ Φ mn β ω) := by unfold xiRandomVec; rfl
@[simp] theorem xiRandomVec_fst {νh : ℕ} {Θ : Type*}
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ)
    (mn : TauCeti.upperTriangle 6) (β : SpectralGrid νh) :
    (xiRandomVec Ψ Φ ω).1 mn β = rayleighAmplitude (Ψ mn β ω) := by unfold xiRandomVec; rfl
@[simp] theorem xiRandomVec_snd {νh : ℕ} {Θ : Type*}
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ)
    (mn : TauCeti.upperTriangle 6) (β : SpectralGrid νh) :
    (xiRandomVec Ψ Φ ω).2 mn β = Φ mn β ω := by unfold xiRandomVec; rfl

/-- Coordinate slice independence `(Ψ_{mn}, Φ_{mn})` extracted from `xiGermFamily`. -/
theorem iIndepFun_slice_of_xiGermFamily {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (mn : TauCeti.upperTriangle 6) :
    iIndepFun (Sum.elim (Ψ mn) (Φ mn)) P :=
  (show Sum.elim (Ψ mn) (Φ mn) = fun s ↦ xiGermFamily Ψ Φ (mn, s) by ext (_ | _) _ <;> rfl) ▸
    hIndep.precomp (Prod.mk_right_injective mn)

private lemma measurable_rayleighAmplitude : Measurable rayleighAmplitude :=
  (funext rayleighAmplitude_apply).symm ▸
    measurable_id.sqrt.comp (measurable_neg.comp Real.measurable_log)

/-- Almost-everywhere measurability of the stochastic germ `Ξ = ((Z^{mn}), (Φ^{mn}))`. -/
theorem aemeasurable_xiRandomVec {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    AEMeasurable (xiRandomVec Ψ Φ) P :=
  AEMeasurable.prodMk (AEMeasurable.of_eval fun mn ↦ AEMeasurable.of_eval fun β ↦
      measurable_rayleighAmplitude.comp_aemeasurable (hΨ mn β).aemeasurable)
    (AEMeasurable.of_eval fun mn ↦ AEMeasurable.of_eval fun β ↦ (hΦ mn β).aemeasurable)

/-- Measurability of the support domain `𝒞_ξ = (𝒞_z)^{21} × (𝒞_φ)^{21}` in `XiCoord νh`. -/
theorem measurableSet_paramSpaceXi (νh : ℕ) : MeasurableSet (paramSpaceXi νh) := by
  have hbox : ∀ s : Set ℝ, MeasurableSet s →
      MeasurableSet {f : TauCeti.upperTriangle 6 → SpectralGrid νh → ℝ | ∀ mn β, f mn β ∈ s} :=
    fun s hs ↦ (show {f : TauCeti.upperTriangle 6 → SpectralGrid νh → ℝ | ∀ mn β, f mn β ∈ s} =
        ⋂ mn, ⋂ β, (fun f : TauCeti.upperTriangle 6 → SpectralGrid νh → ℝ ↦ f mn β) ⁻¹' s by
      ext f; simp) ▸ MeasurableSet.iInter fun mn ↦ MeasurableSet.iInter fun β ↦
      hs.preimage ((measurable_pi_apply β).comp (measurable_pi_apply mn))
  exact (show paramSpaceXi νh =
      {z | ∀ mn β, z mn β ∈ Ioi 0} ×ˢ {φ | ∀ mn β, φ mn β ∈ Icc 0 (2 * Real.pi)} by
        ext ξ; simp [mem_paramSpaceXi_iff, mem_paramSpaceZ_iff, mem_paramSpacePhi_iff]) ▸
    (hbox _ measurableSet_Ioi).prod (hbox _ measurableSet_Icc)

/-- Almost-sure concentration `Ξ(ω) ∈ 𝒞_ξ` for uniform amplitude/phase germs. -/
theorem ae_mem_paramSpaceXi {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ ω ∂P, xiRandomVec Ψ Φ ω ∈ paramSpaceXi νh := by
  simp_rw [mem_paramSpaceXi_iff]; exact (ae_all_iff.mpr fun mn ↦ ae_mem_paramSpaceZ (hΨ mn)).and
    (ae_all_iff.mpr fun mn ↦ ae_mem_paramSpacePhi (hΦ mn))

/-- Embedding of `XiCoord νh` into the Euclidean space `ℝ^{n_ξ}`. -/
def xiToEuclidean {νh : ℕ} (ξ : XiCoord νh) :
    EuclideanSpace ℝ (TauCeti.upperTriangle 6 × (SpectralGrid νh ⊕ SpectralGrid νh)) :=
  WithLp.toLp 2 fun p ↦ Sum.elim (ξ.1 p.1) (ξ.2 p.1) p.2
theorem xiToEuclidean_def {νh : ℕ} (ξ : XiCoord νh) : xiToEuclidean ξ =
    WithLp.toLp 2 fun p ↦ Sum.elim (ξ.1 p.1) (ξ.2 p.1) p.2 := by unfold xiToEuclidean; rfl
@[simp] theorem xiToEuclidean_inl {νh : ℕ} (ξ : XiCoord νh) (mn : TauCeti.upperTriangle 6)
    (β : SpectralGrid νh) : xiToEuclidean ξ (mn, Sum.inl β) = ξ.1 mn β := by
  unfold xiToEuclidean; rfl
@[simp] theorem xiToEuclidean_inr {νh : ℕ} (ξ : XiCoord νh) (mn : TauCeti.upperTriangle 6)
    (β : SpectralGrid νh) : xiToEuclidean ξ (mn, Sum.inr β) = ξ.2 mn β := by
  unfold xiToEuclidean; rfl

/-- Squared Euclidean norm `‖ξ‖₂² = ∑_{m ≤ n} ∑_β ((z^{mn}_β)² + (φ^{mn}_β)²)` on `XiCoord νh`. -/
def xiEuclideanNormSq {νh : ℕ} (ξ : XiCoord νh) : ℝ :=
  ∑ mn : TauCeti.upperTriangle 6, ∑ β : SpectralGrid νh, ((ξ.1 mn β) ^ 2 + (ξ.2 mn β) ^ 2)
theorem xiEuclideanNormSq_def {νh : ℕ} (ξ : XiCoord νh) : xiEuclideanNormSq ξ =
    ∑ mn : TauCeti.upperTriangle 6, ∑ β : SpectralGrid νh, ((ξ.1 mn β) ^ 2 + (ξ.2 mn β) ^ 2) :=
  by unfold xiEuclideanNormSq; rfl
@[simp] theorem norm_xiToEuclidean_sq {νh : ℕ} (ξ : XiCoord νh) :
    ‖xiToEuclidean ξ‖ ^ 2 = xiEuclideanNormSq ξ := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, xiEuclideanNormSq_def]
  refine Finset.sum_congr rfl fun mn _ ↦ ?_
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]; simp [Real.norm_eq_abs, sq_abs]

private lemma continuous_xiToEuclidean (νh : ℕ) : Continuous (xiToEuclidean (νh := νh)) := by
  refine (EuclideanSpace.equiv _ ℝ).symm.continuous.comp (continuous_pi fun ⟨mn, s⟩ ↦ ?_)
  rcases s with β | β
  · exact (continuous_apply β).comp ((continuous_apply mn).comp continuous_fst)
  · exact (continuous_apply β).comp ((continuous_apply mn).comp continuous_snd)

/-- Second-order Euclidean integrability and support-restricted second moment of `Ξ`. -/
theorem memLp_xiToEuclidean_two {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    MemLp (fun ω ↦ xiToEuclidean (xiRandomVec Ψ Φ ω)) 2 P ∧
      Integrable (fun ω ↦ ‖xiToEuclidean (xiRandomVec Ψ Φ ω)‖ ^ 2) P ∧
      (∫ ω, ‖xiToEuclidean (xiRandomVec Ψ Φ ω)‖ ^ 2 ∂P =
        ∫ ξ, ‖xiToEuclidean ξ‖ ^ 2 ∂(P.map (xiRandomVec Ψ Φ))) ∧
      (∫ ξ, ‖xiToEuclidean ξ‖ ^ 2 ∂(P.map (xiRandomVec Ψ Φ)) =
        ∫ ξ in paramSpaceXi νh, ‖xiToEuclidean ξ‖ ^ 2 ∂(P.map (xiRandomVec Ψ Φ))) := by
  have hmeas := aemeasurable_xiRandomVec hΨ hΦ; have hcont := continuous_xiToEuclidean νh
  have hint : Integrable (fun ω ↦ ‖xiToEuclidean (xiRandomVec Ψ Φ ω)‖ ^ 2) P := by
    by_cases hne : Nonempty (SpectralGrid νh)
    · obtain ⟨β₀⟩ := hne
      have : IsProbabilityMeasure P := (hΨ ⟨(0, 0), le_rfl⟩ β₀).isProbabilityMeasure
        (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
      simp_rw [norm_xiToEuclidean_sq, xiEuclideanNormSq_def]
      refine integrable_finsetSum _ fun mn _ ↦ integrable_finsetSum _ fun β _ ↦
        (integrable_pow_rayleighAmplitude (hΨ mn β) 2).add ((integrable_const ((2 * Real.pi) ^ 2)
          ).mono' ((hΦ mn β).aemeasurable.pow_const 2).aestronglyMeasurable ?_)
      filter_upwards [ae_mem_paramSpacePhi (hΦ mn)] with ω hω
      have hb := (mem_paramSpacePhi_iff νh _).mp hω β
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hb.1 hb.2 2
    · have : IsEmpty (SpectralGrid νh) := not_nonempty_iff.mp hne
      simp_rw [norm_xiToEuclidean_sq, xiEuclideanNormSq_def, Finset.univ_eq_empty,
        Finset.sum_empty, Finset.sum_const_zero]; exact integrable_zero _ _ _
  exact ⟨(memLp_two_iff_integrable_sq_norm
      (hcont.measurable.comp_aemeasurable hmeas).aestronglyMeasurable).mpr hint, hint,
    (integral_map hmeas (hcont.norm.pow 2).aestronglyMeasurable).symm,
    by rw [Measure.restrict_eq_self_of_ae_mem
      ((ae_map_iff hmeas (measurableSet_paramSpaceXi νh)).mpr (ae_mem_paramSpaceXi hΨ hΦ))]⟩

/-- Parameterized Gaussian coordinate random field `G^ν_{mn}(x; S) = g^ν(x; S, Z^{mn}, Φ^{mn})`. -/
def gaussianCoordField {νh : ℕ} {Θ : Type*} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (mn : TauCeti.upperTriangle 6) (x : Space3) (ω : Θ) : ℝ :=
  gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ mn β θ)) (Φ mn) x ω
theorem gaussianCoordField_def {νh : ℕ} {Θ : Type*} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (mn : TauCeti.upperTriangle 6)
    (x : Space3) (ω : Θ) : gaussianCoordField χ q S Ψ Φ mn x ω =
      gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ mn β θ)) (Φ mn) x ω := by
  unfold gaussianCoordField; rfl
@[simp] theorem gaussianCoordField_apply {νh : ℕ} {Θ : Type*} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (mn : TauCeti.upperTriangle 6) (x : Space3) (ω : Θ) : gaussianCoordField χ q S Ψ Φ mn x ω =
      gaussianSynthesisMap χ q x S ((xiRandomVec Ψ Φ ω).1 mn) ((xiRandomVec Ψ Φ ω).2 mn) := by
  rw [gaussianCoordField_def, gaussianSpectralField_apply]; rfl

/-- Parameterized unit-mean positive-definite `6 × 6` matrix field `[C(x; S)] = [c₀(x; S, Ξ)]`. -/
def unitMatrixFieldGivenS {νh : ℕ} {Θ : Type*} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    Matrix (Fin 6) (Fin 6) ℝ := detUnitMatrixField δc χ q S (xiRandomVec Ψ Φ ω) x
theorem unitMatrixFieldGivenS_def {νh : ℕ} {Θ : Type*} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    unitMatrixFieldGivenS δc χ q S Ψ Φ x ω =
      detUnitMatrixField δc χ q S (xiRandomVec Ψ Φ ω) x := by unfold unitMatrixFieldGivenS; rfl
theorem unitMatrixFieldGivenS_eq_gramMatrixField {νh : ℕ} {Θ : Type*} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    unitMatrixFieldGivenS δc χ q S Ψ Φ x ω =
      gramMatrixField δc (fun mn ↦ gaussianCoordField χ q S Ψ Φ mn x ω) := by
  rw [unitMatrixFieldGivenS_def, detUnitMatrixField_def]; simp only [gaussianCoordField_apply]

/-- Parameterized positive-definite elasticity random matrix field `[ℂ(x; S)] = [c(x; S, Ξ)]`. -/
def elasticityFieldGivenS {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6) (ε δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    Matrix (Fin 6) (Fin 6) ℝ := detElasticityMatrix C₀ ε δc χ q S (xiRandomVec Ψ Φ ω) x
theorem elasticityFieldGivenS_def {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3)
    (ω : Θ) : elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω =
      detElasticityMatrix C₀ ε δc χ q S (xiRandomVec Ψ Φ ω) x := by
  unfold elasticityFieldGivenS; rfl
theorem elasticityFieldGivenS_eq_elasticityFieldMatrix {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6)
    (ε δc : ℝ) (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3)
    (ω : Θ) : elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω =
      elasticityFieldMatrix C₀ ε (unitMatrixFieldGivenS δc χ q S Ψ Φ x ω) := by
  rw [elasticityFieldGivenS_def, detElasticityMatrix_def, unitMatrixFieldGivenS_def]

/-- Fourth-order elasticity tensor representation `ℂ_{ijpr}(x; S)(ω) = c_{ijpr}(x; S, Ξ(ω))`. -/
theorem elasticityTensor_elasticityFieldGivenS {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6)
    (ε δc : ℝ) (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (x : Space3) (ω : Θ) (i j p r : Fin 3) :
    elasticityTensorOfMatrix (elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω) i j p r =
      elasticityTensorOfMatrix
        (detElasticityMatrix C₀ ε δc χ q S (xiRandomVec Ψ Φ ω) x) i j p r := by
  rw [elasticityFieldGivenS_def]

/-- Mutual independence of the 21 coordinate fields `(x ↦ G^ν_{mn}(x; S)(ω))_{1 ≤ m ≤ n ≤ 6}`. -/
theorem iIndepFun_gaussianCoordField {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    iIndepFun (fun (mn : TauCeti.upperTriangle 6) ω (x : Space3) ↦
      gaussianCoordField χ q S Ψ Φ mn x ω) P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hmeas : ∀ p, AEMeasurable (xiGermFamily Ψ Φ p) P := by
    rintro ⟨mn, β | β⟩; exacts [(hΨ mn β).aemeasurable, (hΦ mn β).aemeasurable]
  let B : TauCeti.upperTriangle 6 →
      Finset (TauCeti.upperTriangle 6 × (SpectralGrid νh ⊕ SpectralGrid νh)) :=
    fun mn ↦ Finset.univ.map ⟨fun s ↦ (mn, s), Prod.mk_right_injective mn⟩
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun mn₁ mn₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
    simp only [B, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hp1 hp2
    rcases hp1 with ⟨_, rfl⟩; rcases hp2 with ⟨_, heq⟩; exact hne (Prod.mk.inj heq).1.symm
  let g : ∀ mn : TauCeti.upperTriangle 6, (B mn → ℝ) → (Space3 → ℝ) := fun mn u x ↦
    gaussianSynthesisMap χ q x S (fun β ↦ rayleighAmplitude (u ⟨(mn, Sum.inl β), by simp [B]⟩))
      (fun β ↦ u ⟨(mn, Sum.inr β), by simp [B]⟩)
  have hg_meas : ∀ mn, Measurable (g mn) := fun mn ↦ measurable_pi_iff.mpr fun x ↦ by
    simp_rw [g, gaussianSynthesisMap_def]; refine Finset.measurable_sum _ fun β _ ↦ ?_
    exact (measurable_const.mul (measurable_rayleighAmplitude.comp (measurable_pi_apply _))).mul
      (Real.continuous_cos.measurable.comp ((measurable_pi_apply _).add measurable_const))
  exact (show (fun (mn : TauCeti.upperTriangle 6) ω (x : Space3) ↦
      gaussianCoordField χ q S Ψ Φ mn x ω) = fun mn ↦ g mn ∘ fun ω k ↦ xiGermFamily Ψ Φ k.1 ω by
        ext mn ω x; rw [Function.comp_apply, gaussianCoordField_apply]; rfl) ▸
    (iIndepFun.finsets_comp hmeas hIndep B hdisj).comp g hg_meas

/-- Joint Gaussianity, normalization, strict homogeneity, and MS continuity of `G^ν_{mn}(·; S)`. -/
theorem gaussianCoordField_gaussian_and_normalized {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) (mn : TauCeti.upperTriangle 6) :
    IsGaussianScalarField P (gaussianCoordField χ q S Ψ Φ mn) ∧
      IsNormalizedScalarField P (gaussianCoordField χ q S Ψ Φ mn) ∧
      IsStrictlyHomogeneousScalar P (gaussianCoordField χ q S Ψ Φ mn) ∧
      IsMeanSquareContinuousScalar P (gaussianCoordField χ q S Ψ Φ mn) := by
  have hSlice := iIndepFun_slice_of_xiGermFamily hIndep mn
  rw [funext₂ fun x ω ↦ gaussianCoordField_def χ q S Ψ Φ mn x ω]
  exact ⟨isGaussianScalarField_gaussianSpectralField χ q S hSlice (hΨ mn) (hΦ mn),
    isNormalizedScalarField_gaussianSpectralField χ q S hAmp hSlice (hΨ mn) (hΦ mn),
    isStrictlyHomogeneousScalar_gaussianSpectralField χ q S hSlice (hΨ mn) (hΦ mn),
    isMeanSquareContinuousScalar_gaussianSpectralField χ q S hSlice (hΨ mn) (hΦ mn)⟩

/-! ### 2. Uniform Bound `Γ_C`, Moments, Jensen Comparison, and Spatial Regularity -/

/-- Uniform `(x, S, φ)`-independent Cauchy–Schwarz bound `g^ν(x; S, z, φ)² ≤ 2 ∑_β z_β²`. -/
theorem gaussianSynthesisMap_sq_le {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (x : Space3) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {z : SpectralGrid νh → ℝ} (hz : z ∈ paramSpaceZ νh) (φ : SpectralGrid νh → ℝ) :
    (gaussianSynthesisMap χ q x S z φ) ^ 2 ≤ 2 * ∑ β : SpectralGrid νh, (z β) ^ 2 := by
  rw [mem_paramSpaceZ_iff] at hz
  have hw0 : ∀ β, 0 ≤ perturbedSampleWeight χ q S.2 β := fun β ↦ by
    rw [perturbedSampleWeight_def]
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have habs : |gaussianSynthesisMap χ q x S z φ| ≤
      ∑ β : SpectralGrid νh, √(2 * perturbedSampleWeight χ q S.2 β) * z β := by
    rw [gaussianSynthesisMap_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (hz β)]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (hz β).le) (Real.abs_cos_le_one _)
  have hw : (∑ β : SpectralGrid νh, (√(2 * perturbedSampleWeight χ q S.2 β)) ^ 2) = 2 := by
    simp_rw [fun β ↦ Real.sq_sqrt (mul_nonneg zero_le_two (hw0 β)), ← Finset.mul_sum,
      perturbedSampleWeight_def, ← Finset.sum_mul, mul_inv_cancel₀ hAmp.ne', mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun β ↦ √(2 * perturbedSampleWeight χ q S.2 β)) z
  rw [hw] at hcs
  linarith [sq_abs (gaussianSynthesisMap χ q x S z φ), pow_le_pow_left₀ (abs_nonneg _) habs 2]

private lemma sum_upperTriangle_split (f : TauCeti.upperTriangle 6 → ℝ) :
    (∑ mn : TauCeti.upperTriangle 6, f mn) = (∑ m : Fin 6, f ⟨(m, m), le_rfl⟩) +
      ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2), f mn := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 = ij.1.2)]
  refine congrArg₂ (· + ·) (Finset.sum_nbij (fun m : Fin 6 ↦ (⟨(m, m), le_rfl⟩ :
        TauCeti.upperTriangle 6)) (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ by simpa using h)
      (fun ij hij ↦ ⟨ij.1.1, Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp hij).2)⟩) (fun _ _ ↦ rfl)).symm
    (Finset.sum_congr (by ext ij; simp [lt_iff_le_and_ne, ij.2]) fun _ _ ↦ rfl)

/-- Pointwise quadratic Frobenius norm bound on `gramMatrixField δc g` for `δ_c ∈ (0, √(7/11))`. -/
theorem frobeniusNorm_gramMatrixField_le {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (g : TauCeti.upperTriangle 6 → ℝ) :
    frobeniusNorm (gramMatrixField δc g) ≤ sigmaC δc ^ 2 *
      (4 * ∑ m : Fin 6, alphaShape δc m + 2 * ∑ m : Fin 6, (g ⟨(m, m), le_rfl⟩) ^ 2 +
        ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
          (g mn) ^ 2) := by
  have h1 : frobeniusNorm (gramMatrixField δc g) ≤ frobeniusNorm (upperFactorMatrix δc g) ^ 2 := by
    rw [gramMatrixField_def, sq]; simpa only [frobeniusNorm_transpose] using
      frobeniusNorm_mul_le (upperFactorMatrix δc g)ᵀ (upperFactorMatrix δc g)
  have h2 : frobeniusNorm (upperFactorMatrix δc g) ^ 2 =
      ∑ mn : TauCeti.upperTriangle 6, (upperFactorMatrix δc g mn.1.1 mn.1.2) ^ 2 := by
    rw [frobeniusNorm_sq,
      ← Fintype.sum_prod_type (f := fun p : Fin 6 × Fin 6 ↦ (upperFactorMatrix δc g p.1 p.2) ^ 2),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2)]
    have hz : (∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ ¬p.1 ≤ p.2),
        (upperFactorMatrix δc g p.1 p.2) ^ 2) = 0 := Finset.sum_eq_zero fun p hp ↦ by
      simp [upperFactorMatrix_of_gt δc g (not_le.mp (Finset.mem_filter.mp hp).2)]
    rw [hz, add_zero]; exact Finset.sum_subtype (p := fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2)
      (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 ≤ p.2) (fun _ ↦ by simp)
      (fun p ↦ (upperFactorMatrix δc g p.1 p.2) ^ 2)
  rw [h2, sum_upperTriangle_split] at h1
  have hdiag : (∑ m : Fin 6, (upperFactorMatrix δc g m m) ^ 2) ≤ sigmaC δc ^ 2 *
      (4 * ∑ m : Fin 6, alphaShape δc m + 2 * ∑ m : Fin 6, (g ⟨(m, m), le_rfl⟩) ^ 2) := by
    rw [mul_add, ← mul_assoc, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hα3 := three_lt_alphaShape hδ₀ hδ₁ m
    have hpos := gammaTransform_pos (zero_lt_three.trans hα3) (g ⟨(m, m), le_rfl⟩)
    rw [upperFactorMatrix_diag, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [gammaTransform_le_two_mul_add_sq hα3 (g ⟨(m, m), le_rfl⟩), sq_nonneg (sigmaC δc)]
  have hoff : (∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
      (upperFactorMatrix δc g mn.1.1 mn.1.2) ^ 2) = sigmaC δc ^ 2 *
        ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
          (g mn) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mn hmn ↦ ?_
    have hlt : mn.1.1 < mn.1.2 := (Finset.mem_filter.mp hmn).2
    rw [upperFactorMatrix_of_lt δc g hlt, show (⟨(mn.1.1, mn.1.2), hlt.le⟩ : _) = mn from
      Subtype.ext rfl, mul_pow]
  linarith

/-- Deterministic `(x, S)`-uniform Frobenius upper bound `‖[c₀(x; S, ξ)]‖_F ≤ γ_C(ξ)`. -/
theorem frobeniusNorm_detUnitMatrixField_le {νh : ℕ} {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {ξ : XiCoord νh} (hξ : ξ ∈ paramSpaceXi νh) (x : Space3) :
    frobeniusNorm (detUnitMatrixField δc χ q S ξ x) ≤ detGammaBoundC δc ξ := by
  rw [detUnitMatrixField_def, detGammaBoundC_def]
  have hZ := ((mem_paramSpaceXi_iff νh ξ).mp hξ).1
  refine (frobeniusNorm_gramMatrixField_le hδ₀ hδ₁ _).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hle : (∑ m : Fin 6, (gaussianSynthesisMap χ q x S (ξ.1 ⟨(m, m), le_rfl⟩)
      (ξ.2 ⟨(m, m), le_rfl⟩)) ^ 2) ≤
      2 * ∑ m : Fin 6, ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦
      gaussianSynthesisMap_sq_le χ q x S hAmp (hZ ⟨(m, m), le_rfl⟩) (ξ.2 ⟨(m, m), le_rfl⟩)
  have ho : (∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
      (gaussianSynthesisMap χ q x S (ξ.1 mn) (ξ.2 mn)) ^ 2) ≤
      2 * ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
        ∑ β : SpectralGrid νh, (ξ.1 mn β) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun mn _ ↦
      gaussianSynthesisMap_sq_le χ q x S hAmp (hZ mn) (ξ.2 mn)
  linarith

/-- Positive `(x, S)`-independent random variable `Γ_C = γ_C(Ξ)` bounding `‖[C(x; S)]‖_F`. -/
def gammaBoundCRV {νh : ℕ} {Θ : Type*} (δc : ℝ)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) : ℝ :=
  detGammaBoundC δc (xiRandomVec Ψ Φ ω)
theorem gammaBoundCRV_def {νh : ℕ} {Θ : Type*} (δc : ℝ)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    gammaBoundCRV δc Ψ Φ ω = detGammaBoundC δc (xiRandomVec Ψ Φ ω) := by unfold gammaBoundCRV; rfl
@[simp] theorem gammaBoundCRV_apply {νh : ℕ} {Θ : Type*} (δc : ℝ)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    gammaBoundCRV δc Ψ Φ ω = detGammaBoundC δc (xiRandomVec Ψ Φ ω) := by unfold gammaBoundCRV; rfl

/-- Strict positivity `0 < Γ_C(ω)` for `δ_c ∈ (0, √(7 / 11))`. -/
theorem gammaBoundCRV_pos {νh : ℕ} {Θ : Type*} {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    0 < gammaBoundCRV δc Ψ Φ ω := by
  rw [gammaBoundCRV_def, detGammaBoundC_def]
  have hσ : 0 < sigmaC δc ^ 2 := by rw [sigmaC_apply]; positivity
  have hα := Finset.sum_pos (fun m _ ↦ zero_lt_three.trans (three_lt_alphaShape hδ₀ hδ₁ m))
    Finset.univ_nonempty
  have hd : 0 ≤ ∑ m : Fin 6, ∑ β : SpectralGrid νh,
      ((xiRandomVec Ψ Φ ω).1 ⟨(m, m), le_rfl⟩ β) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ho : 0 ≤ ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
      ∑ β : SpectralGrid νh, ((xiRandomVec Ψ Φ ω).1 mn β) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_pos hσ (by linarith)

/-- Almost-sure uniform Frobenius bound `∀ x ∈ ℝ³, ‖[C(x; S)]‖_F ≤ Γ_C`. -/
theorem ae_frobeniusNorm_unitMatrixFieldGivenS_le {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ ω ∂P, ∀ x : Space3,
      frobeniusNorm (unitMatrixFieldGivenS δc χ q S Ψ Φ x ω) ≤ gammaBoundCRV δc Ψ Φ ω := by
  filter_upwards [ae_mem_paramSpaceXi hΨ hΦ] with ω hω x
  exact frobeniusNorm_detUnitMatrixField_le hδ₀ hδ₁ χ q S hAmp hω x

private lemma detGammaBoundC_eq_weighted_sum {νh : ℕ} (δc : ℝ) (ξ : XiCoord νh) :
    detGammaBoundC δc ξ = 2 * sigmaC δc ^ 2 * (2 * ∑ m : Fin 6, alphaShape δc m +
      ∑ p : TauCeti.upperTriangle 6 × SpectralGrid νh,
        (if p.1.1.1 = p.1.1.2 then (2 : ℝ) else 1) * (ξ.1 p.1 p.2) ^ 2) := by
  rw [detGammaBoundC_def, Fintype.sum_prod_type, sum_upperTriangle_split]
  have hd : (∑ m : Fin 6, ∑ β : SpectralGrid νh,
      (if (⟨(m, m), le_rfl⟩ : TauCeti.upperTriangle 6).1.1 =
          (⟨(m, m), le_rfl⟩ : TauCeti.upperTriangle 6).1.2 then (2 : ℝ) else 1) *
        (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2) =
      2 * ∑ m : Fin 6, ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2 := by
    simp [Finset.mul_sum]
  have ho : (∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
      ∑ β : SpectralGrid νh, (if mn.1.1 = mn.1.2 then (2 : ℝ) else 1) * (ξ.1 mn β) ^ 2) =
      ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
        ∑ β : SpectralGrid νh, (ξ.1 mn β) ^ 2 :=
    Finset.sum_congr rfl fun mn hmn ↦ Finset.sum_congr rfl fun β _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((Finset.mem_filter.mp hmn).2).ne, one_mul]
  rw [hd, ho]; ring

private lemma memLp_sq_rayleighAmplitude_nat {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) (k : ℕ) (hk : k ≠ 0) :
    MemLp (fun ω ↦ (rayleighAmplitude (Ψ ω)) ^ 2) (k : ℝ≥0∞) P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ (rayleighAmplitude (Ψ ω)) ^ 2) P :=
    ((measurable_rayleighAmplitude.pow_const 2).comp_aemeasurable
      hΨ.aemeasurable).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff haesm (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact (integrable_pow_rayleighAmplitude hΨ (2 * k)).congr (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul])

/-- Integrability of `Γ_C`, `Γ_C²`, and `Γ_C⁴` under a finite measure `P`. -/
theorem memLp_gammaBoundCRV_four {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsFiniteMeasure P] (δc : ℝ) {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P) :
    MemLp (gammaBoundCRV δc Ψ Φ) 4 P ∧ MemLp (gammaBoundCRV δc Ψ Φ) 2 P ∧
      Integrable (gammaBoundCRV δc Ψ Φ) P ∧ Integrable (fun ω ↦ (gammaBoundCRV δc Ψ Φ ω) ^ 2) P ∧
      Integrable (fun ω ↦ (gammaBoundCRV δc Ψ Φ ω) ^ 4) P := by
  have hLp4 : MemLp (gammaBoundCRV δc Ψ Φ) 4 P := by
    rw [funext fun ω ↦ gammaBoundCRV_def δc Ψ Φ ω,
      funext fun ω ↦ detGammaBoundC_eq_weighted_sum δc (xiRandomVec Ψ Φ ω)]
    exact ((memLp_const _).add (memLp_finsetSum _ fun p _ ↦
      (memLp_sq_rayleighAmplitude_nat (hΨ p.1 p.2) 4 (by norm_num)).const_mul _)).const_mul _
  have hLp2 : MemLp (gammaBoundCRV δc Ψ Φ) 2 P := hLp4.mono_exponent (by norm_num)
  refine ⟨hLp4, hLp2, hLp2.integrable one_le_two, hLp2.integrable_sq,
    (hLp4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun ω ↦ ?_)⟩
  dsimp only; rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_eq_abs, show |gammaBoundCRV δc Ψ Φ ω| ^ 4 =
      (|gammaBoundCRV δc Ψ Φ ω| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma sum_prod_spectralGrid_weight {νh : ℕ} :
    (∑ p : TauCeti.upperTriangle 6 × SpectralGrid νh,
        if p.1.1.1 = p.1.1.2 then (2 : ℝ) else 1) = 27 * ((2 * (νh : ℝ)) ^ 3) ∧
      (∑ p : TauCeti.upperTriangle 6 × SpectralGrid νh,
        (if p.1.1.1 = p.1.1.2 then (2 : ℝ) else 1) ^ 2) = 39 * ((2 * (νh : ℝ)) ^ 3) := by
  have h27 : (∑ mn : TauCeti.upperTriangle 6, if mn.1.1 = mn.1.2 then (2 : ℕ) else 1) = 27 := by
    decide
  have h39 : (∑ mn : TauCeti.upperTriangle 6, if mn.1.1 = mn.1.2 then (4 : ℕ) else 1) = 39 := by
    decide
  have hc1 : (∑ mn : TauCeti.upperTriangle 6, if mn.1.1 = mn.1.2 then (2 : ℝ) else 1) = 27 := by
    simp_rw [show ∀ mn : TauCeti.upperTriangle 6, (if mn.1.1 = mn.1.2 then (2 : ℝ) else 1) =
      ((if mn.1.1 = mn.1.2 then (2 : ℕ) else 1 : ℕ) : ℝ) from fun _ ↦ by split_ifs <;> norm_num]
    exact_mod_cast h27
  have hc2 : (∑ mn : TauCeti.upperTriangle 6,
      (if mn.1.1 = mn.1.2 then (2 : ℝ) else 1) ^ 2) = 39 := by
    simp_rw [show ∀ mn : TauCeti.upperTriangle 6, (if mn.1.1 = mn.1.2 then (2 : ℝ) else 1) ^ 2 =
      ((if mn.1.1 = mn.1.2 then (4 : ℕ) else 1 : ℕ) : ℝ) from fun _ ↦ by split_ifs <;> norm_num]
    exact_mod_cast h39
  have hcard : (Fintype.card (SpectralGrid νh) : ℝ) = (2 * (νh : ℝ)) ^ 3 := by
    exact_mod_cast card_spectralGrid νh
  have hrow : ∀ f : TauCeti.upperTriangle 6 → ℝ,
      (∑ p : TauCeti.upperTriangle 6 × SpectralGrid νh, f p.1) =
        (∑ mn : TauCeti.upperTriangle 6, f mn) * ((2 * (νh : ℝ)) ^ 3) := fun f ↦ by
    rw [Fintype.sum_prod_type (f := fun p : TauCeti.upperTriangle 6 × SpectralGrid νh ↦ f p.1),
      Finset.sum_mul]; refine Finset.sum_congr rfl fun mn _ ↦ ?_
    change ∑ _ : SpectralGrid νh, f mn = f mn * (2 * (νh : ℝ)) ^ 3
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_comm]
  exact ⟨(hrow _).trans (by rw [hc1]), (hrow _).trans (by rw [hc2])⟩

/-- Exact first moment `E{Γ_C} = σ_c² (4 ∑_{m=1}⁶ α_m + 54 (2 ν̂_s)³)`. -/
theorem integral_gammaBoundCRV {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] (δc : ℝ) {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P) :
    ∫ ω, gammaBoundCRV δc Ψ Φ ω ∂P =
      sigmaC δc ^ 2 * (4 * ∑ m : Fin 6, alphaShape δc m + 54 * ((2 * (νh : ℝ)) ^ 3)) := by
  have hEq : (fun ω ↦ gammaBoundCRV δc Ψ Φ ω) = fun ω ↦ 2 * sigmaC δc ^ 2 *
      (2 * ∑ m : Fin 6, alphaShape δc m + ∑ p : TauCeti.upperTriangle 6 × SpectralGrid νh,
        (if p.1.1.1 = p.1.1.2 then (2 : ℝ) else 1) * (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2) :=
    funext fun ω ↦ detGammaBoundC_eq_weighted_sum δc (xiRandomVec Ψ Φ ω)
  have hIntP : ∀ p : TauCeti.upperTriangle 6 × SpectralGrid νh, Integrable (fun ω ↦
      (if p.1.1.1 = p.1.1.2 then (2 : ℝ) else 1) * (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2) P :=
    fun p ↦ (integrable_pow_rayleighAmplitude (hΨ p.1 p.2) 2).const_mul _
  rw [hEq, integral_const_mul, integral_add (integrable_const _)
    (integrable_finsetSum _ fun p _ ↦ hIntP p), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun p _ ↦ hIntP p]
  have hsum : (∑ p : TauCeti.upperTriangle 6 × SpectralGrid νh, ∫ ω,
      (if p.1.1.1 = p.1.1.2 then (2 : ℝ) else 1) * (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2 ∂P) =
      27 * ((2 * (νh : ℝ)) ^ 3) :=
    (Finset.sum_congr rfl fun p _ ↦ by
      rw [integral_const_mul, integral_sq_rayleighAmplitude (hΨ p.1 p.2), mul_one]).trans
      sum_prod_spectralGrid_weight.1
  rw [hsum]; ring

/-- Exact closed-form second moment `E{Γ_C²} = (2 σ_c²)² ((2 ∑_m α_m + 27 ν)² + 39 ν)`. -/
theorem integral_sq_gammaBoundCRV {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    (δc : ℝ) {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P) :
    ∫ ω, (gammaBoundCRV δc Ψ Φ ω) ^ 2 ∂P = (2 * sigmaC δc ^ 2) ^ 2 *
      ((2 * ∑ m : Fin 6, alphaShape δc m + 27 * ((2 * (νh : ℝ)) ^ 3)) ^ 2 +
        39 * ((2 * (νh : ℝ)) ^ 3)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let Idx := TauCeti.upperTriangle 6 × SpectralGrid νh
  let w : Idx → ℝ := fun p ↦ if p.1.1.1 = p.1.1.2 then 2 else 1
  let Y : Idx → Θ → ℝ := fun p ω ↦ w p * ((rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2 - 1)
  have hinj : Function.Injective
      (fun p : Idx ↦ (p.1, (Sum.inl p.2 : SpectralGrid νh ⊕ SpectralGrid νh))) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  have hYIndep : iIndepFun Y P := (hIndep.precomp hinj).comp
    (fun p u ↦ w p * ((rayleighAmplitude u) ^ 2 - 1)) fun _ ↦
      measurable_const.mul ((measurable_rayleighAmplitude.pow_const 2).sub measurable_const)
  have hYLp : ∀ p : Idx, MemLp (Y p) 2 P := fun p ↦
    ((memLp_sq_rayleighAmplitude_nat (hΨ p.1 p.2) 2 (by norm_num)).sub (memLp_const 1)).const_mul _
  have hYMean : ∀ p : Idx, ∫ ω, Y p ω ∂P = 0 := fun p ↦ by
    dsimp only [Y]; rw [integral_const_mul,
      integral_sub (integrable_pow_rayleighAmplitude (hΨ p.1 p.2) 2) (integrable_const 1),
      integral_sq_rayleighAmplitude (hΨ p.1 p.2), integral_const, probReal_univ, one_smul,
      sub_self, mul_zero]
  have hYSq : ∀ p : Idx, ∫ ω, (Y p ω) ^ 2 ∂P = (w p) ^ 2 := fun p ↦ by
    have hexp : (fun ω ↦ (Y p ω) ^ 2) = fun ω ↦ (w p) ^ 2 *
        (((rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 4 -
          2 * (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2) + 1) := by ext ω; dsimp only [Y]; ring
    have hi4 := integrable_pow_rayleighAmplitude (hΨ p.1 p.2) 4
    have hi2 := integrable_pow_rayleighAmplitude (hΨ p.1 p.2) 2
    have hsub : Integrable (fun ω ↦ (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 4 -
        2 * (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2) P := hi4.sub (hi2.const_mul 2)
    rw [hexp, integral_const_mul, integral_add hsub (integrable_const 1),
      integral_sub hi4 (hi2.const_mul 2), integral_const_mul,
      integral_pow_four_rayleighAmplitude (hΨ p.1 p.2),
      integral_sq_rayleighAmplitude (hΨ p.1 p.2), integral_const, probReal_univ, one_smul]; ring
  have hSumSq : ∫ ω, (∑ p : Idx, Y p ω) ^ 2 ∂P = 39 * ((2 * (νh : ℝ)) ^ 3) := by
    rw [show (fun ω ↦ (∑ p : Idx, Y p ω) ^ 2) = fun ω ↦ ∑ q : Idx × Idx, Y q.1 ω * Y q.2 ω from
        funext fun ω ↦ by
          rw [sq, Finset.sum_mul, Fintype.sum_prod_type
            (f := fun q : Idx × Idx ↦ Y q.1 ω * Y q.2 ω)]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _,
      integral_finsetSum _ fun q _ ↦ (hYLp q.1).integrable_mul (hYLp q.2), Fintype.sum_prod_type]
    have hrow : ∀ p : Idx, (∑ r : Idx, ∫ ω, Y p ω * Y r ω ∂P) = (w p) ^ 2 := fun p ↦
      Finset.sum_eq_single p (fun r _ hrp ↦ by
          rw [(hYIndep.indepFun hrp.symm).integral_fun_mul_eq_mul_integral
            (hYLp p).aestronglyMeasurable (hYLp r).aestronglyMeasurable, hYMean p, zero_mul])
        (fun hnot ↦ absurd (Finset.mem_univ p) hnot) |>.trans (by simpa only [sq] using hYSq p)
    simp_rw [hrow]; exact sum_prod_spectralGrid_weight.2
  let B : ℝ := 2 * ∑ m : Fin 6, alphaShape δc m + 27 * ((2 * (νh : ℝ)) ^ 3)
  have hSqDecomp : (fun ω ↦ (gammaBoundCRV δc Ψ Φ ω) ^ 2) = fun ω ↦ (2 * sigmaC δc ^ 2) ^ 2 *
      ((B ^ 2 + 2 * B * (∑ p : Idx, Y p ω)) + (∑ p : Idx, Y p ω) ^ 2) := funext fun ω ↦ by
    have h1 : (∑ p : Idx, w p * (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2) =
        (∑ p : Idx, w p) + ∑ p : Idx, Y p ω := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [Y]; ring
    have hD : gammaBoundCRV δc Ψ Φ ω = 2 * sigmaC δc ^ 2 * (B + ∑ p : Idx, Y p ω) := by
      rw [gammaBoundCRV_def, detGammaBoundC_eq_weighted_sum]; congr 1
      change 2 * ∑ m : Fin 6, alphaShape δc m +
          ∑ p : Idx, w p * (rayleighAmplitude (Ψ p.1 p.2 ω)) ^ 2 = B + ∑ p : Idx, Y p ω
      rw [h1, sum_prod_spectralGrid_weight.1]; dsimp only [B]; ring
    rw [hD]; ring
  have hSumLp : MemLp (fun ω ↦ ∑ p : Idx, Y p ω) 2 P := memLp_finsetSum _ fun p _ ↦ hYLp p
  have hiLin : Integrable (fun ω ↦ B ^ 2 + 2 * B * ∑ p : Idx, Y p ω) P :=
    (integrable_const _).add ((hSumLp.integrable one_le_two).const_mul _)
  rw [hSqDecomp, integral_const_mul, integral_add hiLin hSumLp.integrable_sq,
    integral_add (integrable_const _) ((hSumLp.integrable one_le_two).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun p _ ↦ (hYLp p).integrable one_le_two, hSumSq]
  simp [hYMean, B]

/-- Closed-form Rayleigh integral and strict Jensen bound for `E{Γ_C²}` when `1 ≤ νh`, `0 < δ_c`. -/
theorem integral_sq_gammaBoundCRV_lt_rayleigh_integral {νh : ℕ} (hνh : 1 ≤ νh)
    {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} {δc : ℝ} (hδ₀ : 0 < δc)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P) :
    let A := 2 * ∑ m : Fin 6, alphaShape δc m; let ν := (2 * (νh : ℝ)) ^ 3
    (2 * ∫ z in Ioi (0 : ℝ), (A + 27 * ν * z ^ 2) ^ 2 * z * Real.exp (-z ^ 2) =
        (A + 27 * ν) ^ 2 + 729 * ν ^ 2) ∧
      ∫ ω, (gammaBoundCRV δc Ψ Φ ω) ^ 2 ∂P < 2 * (2 * sigmaC δc ^ 2) ^ 2 *
        ∫ z in Ioi (0 : ℝ), (A + 27 * ν * z ^ 2) ^ 2 * z * Real.exp (-z ^ 2) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  dsimp only; set A := 2 * ∑ m : Fin 6, alphaShape δc m; set ν := (2 * (νh : ℝ)) ^ 3
  let Ψ₀ : Θ → ℝ := Ψ ⟨(0, 0), le_rfl⟩ (fun _ ↦ ⟨0, by omega⟩)
  have hΨ₀ : pdf.IsUniform Ψ₀ (Icc 0 1) P := hΨ ⟨(0, 0), le_rfl⟩ _
  have hLawZ : HasLaw (rayleighAmplitude ∘ Ψ₀) ((volume.restrict (Ioi 0)).withDensity
      fun z ↦ ENNReal.ofReal (2 * z * Real.exp (-z ^ 2))) P :=
    ⟨measurable_rayleighAmplitude.comp_aemeasurable hΨ₀.aemeasurable,
      map_rayleighAmplitude_eq_withDensity hΨ₀⟩
  let g : ℝ → ℝ := fun z ↦ (A + 27 * ν * z ^ 2) ^ 2
  have hZ_eval : ∫ ω, g (rayleighAmplitude (Ψ₀ ω)) ∂P = (A + 27 * ν) ^ 2 + 729 * ν ^ 2 := by
    have hexp : (fun ω ↦ g (rayleighAmplitude (Ψ₀ ω))) = fun ω ↦
        (A ^ 2 + (2 * A * (27 * ν)) * (rayleighAmplitude (Ψ₀ ω)) ^ 2) +
          (27 * ν) ^ 2 * (rayleighAmplitude (Ψ₀ ω)) ^ 4 := funext fun ω ↦ by dsimp only [g]; ring
    have hi2 := integrable_pow_rayleighAmplitude hΨ₀ 2
    have hi4 := integrable_pow_rayleighAmplitude hΨ₀ 4
    have hi12 : Integrable (fun ω ↦
        A ^ 2 + (2 * A * (27 * ν)) * (rayleighAmplitude (Ψ₀ ω)) ^ 2) P :=
      (integrable_const _).add (hi2.const_mul _)
    rw [hexp, integral_add hi12 (hi4.const_mul _),
      integral_add (integrable_const _) (hi2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, integral_sq_rayleighAmplitude hΨ₀,
      integral_pow_four_rayleighAmplitude hΨ₀]; ring
  have hRayleighInt : 2 * ∫ z in Ioi (0 : ℝ), (A + 27 * ν * z ^ 2) ^ 2 * z * Real.exp (-z ^ 2) =
      (A + 27 * ν) ^ 2 + 729 * ν ^ 2 := by
    have hgc : Continuous g := by dsimp only [g]; fun_prop
    have hcomp := hLawZ.integral_comp hgc.aestronglyMeasurable
    simp only [Function.comp_def] at hcomp; rw [hZ_eval] at hcomp
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hcomp
    have hcongr : ∫ z in Ioi (0 : ℝ),
        (ENNReal.ofReal (2 * z * Real.exp (-z ^ 2))).toReal • g z =
        2 * ∫ z in Ioi (0 : ℝ), (A + 27 * ν * z ^ 2) ^ 2 * z * Real.exp (-z ^ 2) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦
        by rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; dsimp only [g]; ring
    linarith
  refine ⟨hRayleighInt, ?_⟩
  rw [integral_sq_gammaBoundCRV δc hIndep hΨ, show 2 * (2 * sigmaC δc ^ 2) ^ 2 *
      (∫ z in Ioi (0 : ℝ), (A + 27 * ν * z ^ 2) ^ 2 * z * Real.exp (-z ^ 2)) =
    (2 * sigmaC δc ^ 2) ^ 2 *
      (2 * ∫ z in Ioi (0 : ℝ), (A + 27 * ν * z ^ 2) ^ 2 * z * Real.exp (-z ^ 2)) by ring,
    hRayleighInt]
  have hσ_pos : 0 < (2 * sigmaC δc ^ 2) ^ 2 := by rw [sigmaC_apply]; positivity
  have hν_ge : (1 : ℝ) ≤ ν := by
    have h1 : (1 : ℝ) ≤ (νh : ℝ) := by exact_mod_cast hνh
    dsimp only [ν]; rw [pow_succ]; nlinarith [show (1 : ℝ) ≤ (2 * (νh : ℝ)) ^ 2 by nlinarith]
  exact mul_lt_mul_of_pos_left (by nlinarith) hσ_pos

/-- Concrete probability space at `ν̂_s = 1`, `δ_c = 1 / 2` witnessing the strict Jensen gap. -/
theorem exists_probSpace_gammaBoundCRV_sq_lt :
    ∃ (P : Measure (TauCeti.upperTriangle 6 × (SpectralGrid 1 ⊕ SpectralGrid 1) → ℝ))
      (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid 1 →
        (TauCeti.upperTriangle 6 × (SpectralGrid 1 ⊕ SpectralGrid 1) → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun (xiGermFamily Ψ Φ) P ∧
      (∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P) ∧
      (∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < √(7 / 11) ∧
      ∫ ω, (gammaBoundCRV (1 / 2) Ψ Φ ω) ^ 2 ∂P < 2 * (2 * sigmaC (1 / 2) ^ 2) ^ 2 *
        ∫ z in Ioi (0 : ℝ),
          (2 * ∑ m : Fin 6, alphaShape (1 / 2) m + 27 * ((2 * ((1 : ℕ) : ℝ)) ^ 3) * z ^ 2) ^ 2 *
            z * Real.exp (-z ^ 2) := by
  let Ω := TauCeti.upperTriangle 6 × (SpectralGrid 1 ⊕ SpectralGrid 1) → ℝ
  let μ : TauCeti.upperTriangle 6 × (SpectralGrid 1 ⊕ SpectralGrid 1) → Measure ℝ := fun p ↦
    match p.2 with
    | Sum.inl _ => ProbabilityTheory.cond (volume : Measure ℝ) (Icc 0 1)
    | Sum.inr _ => ProbabilityTheory.cond (volume : Measure ℝ) (Icc 0 (2 * Real.pi))
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := by
    rintro ⟨_, _ | _⟩
    · exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
        (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
    · exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
        (by rw [Real.volume_Icc, sub_zero]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let P : Measure Ω := Measure.pi μ
  let Ψ : TauCeti.upperTriangle 6 → SpectralGrid 1 → Ω → ℝ := fun mn β ω ↦ ω (mn, Sum.inl β)
  let Φ : TauCeti.upperTriangle 6 → SpectralGrid 1 → Ω → ℝ := fun mn β ω ↦ ω (mn, Sum.inr β)
  have hIndep : iIndepFun (xiGermFamily Ψ Φ) P :=
    (show xiGermFamily Ψ Φ = fun p (ω : Ω) ↦ id (ω p) by ext ⟨_, _ | _⟩ _ <;> rfl) ▸
      iIndepFun_pi fun _ ↦ aemeasurable_id
  have hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P := fun _ _ ↦
    ⟨(measurable_pi_apply _).aemeasurable, by simpa [P, Ψ, μ] using Measure.pi_map_eval μ _⟩
  have hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P := fun _ _ ↦
    ⟨(measurable_pi_apply _).aemeasurable, by simpa [P, Φ, μ] using Measure.pi_map_eval μ _⟩
  have hδ₁ : (1 / 2 : ℝ) < √(7 / 11) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨P, Ψ, Φ, inferInstance, hIndep, hΨ, hΦ, by norm_num, hδ₁,
    (integral_sq_gammaBoundCRV_lt_rayleigh_integral (δc := 1 / 2) (Φ := Φ) le_rfl (by norm_num)
      hIndep hΨ).2⟩

end Papers.arxiv_2106_07706
end
