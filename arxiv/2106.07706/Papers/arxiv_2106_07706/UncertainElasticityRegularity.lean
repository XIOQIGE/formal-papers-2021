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
public import Papers.arxiv_2106_07706.UncertainElasticityField

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Spatial Regularity, Uniform Coercivity, and Random-Spectrum Field `[ℂ̃]`

This module formalizes spatial second-order regularity and wide-sense homogeneity of `[C(·; S)]`
and `[ℂ(·; S)]` (Proposition 4, Corollary 1) together with the random-spectrum elasticity field
`[ℂ̃]` (Definition 8, Remark 2, and small-dispersion limit) of Christian Soize, *Stochastic
elliptic operators defined by non-gaussian random fields with uncertain spectrum*
(`arXiv:2106.07706v1`), proved under standard Lean axioms.

## Main declarations

* `ae_abs_inner_unitMatrixFieldGivenS_le`, `isSecondOrderMatrixField_unitMatrixFieldGivenS`,
  `isWideSenseHomogeneousMatrix_unitMatrixFieldGivenS`,
  `isMeanSquareContinuousMatrix_unitMatrixFieldGivenS`,
  `isPosDefMatrixRandomField_unitMatrixFieldGivenS`,
  `isPosDefMatrixRandomField_elasticityFieldGivenS`
* `frobeniusNorm_detElasticityMatrix_le`, `gammaBoundElasticityRV`,
  `memLp_gammaBoundElasticityRV_four`, `corollary_elasticityFieldGivenS_bounds`
* `uncertainUnitMatrixField`, `uncertainElasticityField`,
  `uncertainElasticityField_bounds_and_regularity`, `tendsto_integral_uncertainElasticityField`

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 808–920 and
  995–1005): `\label{proposition:4}`, `\label{corollary:1}`
  (`\label{eq:eq47}`–`\label{eq:eq49bis}`), `\label{eq:eq58}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in other modules.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

private lemma abs_inner_le_frobeniusNorm_of_le {M : Matrix (Fin 6) (Fin 6) ℝ} {b : ℝ}
    (hb : frobeniusNorm M ≤ b) (u v : VoigtVec) :
    |inner ℝ (M.toEuclideanLin u) v| ≤ b * ‖u‖ * ‖v‖ :=
  (abs_inner_toEuclideanLin_le_matrixOpNorm M u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((matrixOpNorm_le_frobeniusNorm M).trans hb) (norm_nonneg u))
    (norm_nonneg v))

/-- Bilinear Euclidean bound `|⟨[C(x; S)] u, v⟩₂| ≤ Γ_C ‖u‖₂ ‖v‖₂` a.s. -/
theorem ae_abs_inner_unitMatrixFieldGivenS_le {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) (x : Space3) (u v : VoigtVec) :
    ∀ᵐ ω ∂P, |inner ℝ ((unitMatrixFieldGivenS δc χ q S Ψ Φ x ω).toEuclideanLin u) v| ≤
      gammaBoundCRV δc Ψ Φ ω * ‖u‖ * ‖v‖ := by
  filter_upwards [ae_frobeniusNorm_unitMatrixFieldGivenS_le hδ₀ hδ₁ χ q S hAmp hΨ hΦ] with ω hω
  exact abs_inner_le_frobeniusNorm_of_le (hω x) u v

private lemma abs_apply_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ frobeniusNorm A := by
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (frobeniusNorm_nonneg A)]
  refine Real.sqrt_le_sqrt ?_; rw [sq_abs, frobeniusNorm_sq]
  exact (Finset.single_le_sum (f := fun l ↦ (A i l) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k ↦ ∑ l : n, (A k l) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma frobeniusNorm_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg (A + B)),
    ← Real.sqrt_sq (add_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))]
  refine Real.sqrt_le_sqrt ?_
  have hcross : ∑ p : m × n, A p.1 p.2 * B p.1 p.2 ≤ frobeniusNorm A * frobeniusNorm B := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : m × n ↦ A p.1 p.2) (fun p : m × n ↦ B p.1 p.2)
    have hsq : ∀ C : Matrix m n ℝ, ∑ p : m × n, (C p.1 p.2) ^ 2 = frobeniusNorm C ^ 2 := fun C ↦ by
      rw [Fintype.sum_prod_type, frobeniusNorm_sq]
    rw [hsq A, hsq B, ← mul_pow] at hcs
    rcases le_or_gt 0 (∑ p : m × n, A p.1 p.2 * B p.1 p.2) with hnn | hneg
    · rw [← Real.sqrt_sq hnn,
        ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))]
      exact Real.sqrt_le_sqrt hcs
    · exact hneg.le.trans (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))
  have hexp : frobeniusNorm (A + B) ^ 2 =
      frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 + 2 * ∑ p : m × n, A p.1 p.2 * B p.1 p.2 := by
    rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq, Fintype.sum_prod_type]
    have hrow : ∀ i : m, (∑ j : n, (A i j + B i j) ^ 2) =
        (∑ j : n, A i j ^ 2) + (∑ j : n, B i j ^ 2) + 2 * ∑ j : n, A i j * B i j := fun i ↦ by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    simp only [Matrix.add_apply, hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith

private lemma msCont_of_ae_frobeniusNorm_le {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {M : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ}
    (hAESM : ∀ x m n, AEStronglyMeasurable (fun ω ↦ M x ω m n) P) {B : Θ → ℝ} (hBLp : MemLp B 2 P)
    (hBdd : ∀ᵐ ω ∂P, ∀ x, frobeniusNorm (M x ω) ≤ B ω) (hCont : ∀ ω, Continuous fun y ↦ M y ω) :
    IsSecondOrderMatrixField P M ∧ IsMeanSquareContinuousMatrix P M := by
  refine ⟨(isSecondOrderMatrixField_iff P M).mpr fun x m n ↦ hBLp.mono' (hAESM x m n) (by
      filter_upwards [hBdd] with ω hω
      rw [Real.norm_eq_abs]; exact (abs_apply_le_frobeniusNorm _ m n).trans (hω x)),
    (isMeanSquareContinuousMatrix_iff P M).mpr fun x ↦ ?_⟩
  let F : Space3 → Θ → ℝ := fun y ω ↦ frobeniusNorm (M y ω - M x ω) ^ 2
  have hF_meas : ∀ y, AEStronglyMeasurable (F y) P := fun y ↦ by
    dsimp only [F]; simp_rw [frobeniusNorm_sq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ((hAESM y i j).sub (hAESM x i j)).pow 2
  have hF_le : ∀ y, ∀ᵐ ω ∂P, ‖F y ω‖ ≤ 4 * (B ω) ^ 2 := fun y ↦ by
    filter_upwards [hBdd] with ω hω; dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hneg : frobeniusNorm (-M x ω) = frobeniusNorm (M x ω) := by
      rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq (frobeniusNorm_nonneg (M x ω)),
        frobeniusNorm_sq, frobeniusNorm_sq]; simp
    have htri := (sub_eq_add_neg (M y ω) (M x ω) ▸ frobeniusNorm_add_le (M y ω) (-M x ω)).trans
      (hneg ▸ add_le_add (hω y) (hω x))
    linarith [pow_le_pow_left₀ (frobeniusNorm_nonneg _) htri 2]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun y : Space3 ↦ F y ω) (𝓝 x) (𝓝 (0 : ℝ)) :=
    Eventually.of_forall fun ω ↦ by
      have hce : ∀ i j : Fin 6, Continuous fun y : Space3 ↦ M y ω i j := fun i j ↦
        (continuous_apply j).comp ((continuous_apply i).comp (hCont ω))
      have hcf : Continuous fun y : Space3 ↦ F y ω := by
        dsimp only [F]; simp_rw [frobeniusNorm_sq]; fun_prop
      simpa [show F x ω = 0 by dsimp only [F]; rw [sub_self, frobeniusNorm_sq]; simp] using
        hcf.tendsto x
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ 4 * (B ω) ^ 2) (Eventually.of_forall hF_meas) (Eventually.of_forall hF_le)
    (hBLp.integrable_sq.const_mul 4) hlim

private lemma measurable_gramMatrixField (δc : ℝ) :
    Measurable (gramMatrixField δc : (TauCeti.upperTriangle 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp_rw [gramMatrixField_def, Matrix.mul_apply, Matrix.transpose_apply]
  have hentry : ∀ a b : Fin 6,
      Measurable fun g : TauCeti.upperTriangle 6 → ℝ ↦ upperFactorMatrix δc g a b := fun a b ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp_rw [upperFactorMatrix_of_lt δc _ hab]; exact measurable_const.mul (measurable_pi_apply _)
    · simp_rw [upperFactorMatrix_diag]; exact measurable_const.mul
        (((measurable_gammaTransform _).comp (measurable_pi_apply _)).const_mul 2).sqrt
    · simp_rw [upperFactorMatrix_of_gt δc _ hba]; exact measurable_const
  exact Finset.measurable_sum _ fun k _ ↦ (hentry k i).mul (hentry k j)

private lemma continuous_gramMatrixField {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) :
    Continuous (gramMatrixField δc : (TauCeti.upperTriangle 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [gramMatrixField_def, Matrix.mul_apply, Matrix.transpose_apply]
  have hentry : ∀ a b : Fin 6,
      Continuous fun g : TauCeti.upperTriangle 6 → ℝ ↦ upperFactorMatrix δc g a b := fun a b ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp_rw [upperFactorMatrix_of_lt δc _ hab]; exact continuous_const.mul (continuous_apply _)
    · simp_rw [upperFactorMatrix_diag]; exact continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.mul ((continuous_gammaTransform
          (zero_lt_three.trans (three_lt_alphaShape hδ₀ hδ₁ a))).comp (continuous_apply _))))
    · simp_rw [upperFactorMatrix_of_gt δc _ hba]; exact continuous_const
  fun_prop

private lemma measurable_gaussianSynthesisMap_of_xi {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (x : Space3) (S : SpectrumParam νh) (mn : TauCeti.upperTriangle 6) :
    Measurable fun ξ : XiCoord νh ↦ gaussianSynthesisMap χ q x S (ξ.1 mn) (ξ.2 mn) := by
  simp_rw [gaussianSynthesisMap_def]; refine Finset.measurable_sum _ fun β _ ↦ ?_
  have h1 : Measurable fun ξ : XiCoord νh ↦ ξ.1 mn β :=
    (measurable_pi_apply β).comp ((measurable_pi_apply mn).comp measurable_fst)
  have h2 : Measurable fun ξ : XiCoord νh ↦ ξ.2 mn β :=
    (measurable_pi_apply β).comp ((measurable_pi_apply mn).comp measurable_snd)
  exact (measurable_const.mul h1).mul
    (Real.continuous_cos.measurable.comp (h2.add measurable_const))

private lemma aestronglyMeasurable_unitMatrixFieldGivenS {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) (x : Space3) (m n : Fin 6) :
    AEStronglyMeasurable (fun ω ↦ unitMatrixFieldGivenS δc χ q S Ψ Φ x ω m n) P := by
  have hmeas_g : AEMeasurable (fun ω mn ↦ gaussianCoordField χ q S Ψ Φ mn x ω) P :=
    AEMeasurable.of_eval fun mn ↦ by
      simp_rw [gaussianCoordField_apply]; exact (measurable_gaussianSynthesisMap_of_xi χ q x S
        mn).comp_aemeasurable (aemeasurable_xiRandomVec hΨ hΦ)
  simp_rw [unitMatrixFieldGivenS_eq_gramMatrixField]
  exact (((Matrix.measurable_iff.mp measurable_id m n).comp
    (measurable_gramMatrixField δc)).comp_aemeasurable hmeas_g).aestronglyMeasurable

private lemma continuous_detUnitMatrixField_path {νh : ℕ} {δc : ℝ} (hδ₀ : 0 < δc)
    (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) : Continuous fun y ↦ detUnitMatrixField δc χ q S ξ y := by
  simp_rw [detUnitMatrixField_def]
  exact (continuous_gramMatrixField hδ₀ hδ₁).comp (continuous_pi fun mn ↦ by
    simp_rw [gaussianSynthesisMap_def]; fun_prop)

private lemma continuous_unitMatrixFieldGivenS_path {νh : ℕ} {Θ : Type*} {δc : ℝ} (hδ₀ : 0 < δc)
    (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    Continuous fun y ↦ unitMatrixFieldGivenS δc χ q S Ψ Φ y ω := by
  simp_rw [unitMatrixFieldGivenS_def]
  exact continuous_detUnitMatrixField_path hδ₀ hδ₁ χ q S (xiRandomVec Ψ Φ ω)

/-- Second-order entrywise integrability `IsSecondOrderMatrixField P [C(·; S)]`. -/
theorem isSecondOrderMatrixField_unitMatrixFieldGivenS {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsFiniteMeasure P] {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    IsSecondOrderMatrixField P (unitMatrixFieldGivenS δc χ q S Ψ Φ) :=
  (msCont_of_ae_frobeniusNorm_le (aestronglyMeasurable_unitMatrixFieldGivenS δc χ q S hΨ hΦ)
    (memLp_gammaBoundCRV_four (Φ := Φ) δc hΨ).2.1
    (ae_frobeniusNorm_unitMatrixFieldGivenS_le hδ₀ hδ₁ χ q S hAmp hΨ hΦ) fun ω ↦
      continuous_unitMatrixFieldGivenS_path hδ₀ hδ₁ χ q S Ψ Φ ω).1

/-- Wide-sense spatial homogeneity of `unitMatrixFieldGivenS δc χ q S Ψ Φ`. -/
theorem isWideSenseHomogeneousMatrix_unitMatrixFieldGivenS {νh : ℕ} {Θ : Type*}
    [MeasurableSpace Θ] {P : Measure Θ} {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    IsWideSenseHomogeneousMatrix P (unitMatrixFieldGivenS δc χ q S Ψ Φ) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hGIndep := iIndepFun_gaussianCoordField χ q S hIndep hΨ hΦ
  have hProps := fun mn ↦ gaussianCoordField_gaussian_and_normalized χ q S hAmp hIndep hΨ hΦ mn
  have hMean1 : ∀ x m n, ∫ ω, unitMatrixFieldGivenS δc χ q S Ψ Φ x ω m n ∂P =
      (1 : Matrix (Fin 6) (Fin 6) ℝ) m n := fun x m n ↦ by
    simp_rw [unitMatrixFieldGivenS_eq_gramMatrixField]
    exact (gramMatrixField_spatial_properties hδ₀ hδ₁ hGIndep
      (fun mn ↦ (hProps mn).1) (fun mn ↦ (hProps mn).2.1) x).2.2.1 m n
  let F : Space3 → Space3 → Θ → (TauCeti.upperTriangle 6 → ℝ × ℝ) := fun x ζ ω mn ↦
    (gaussianCoordField χ q S Ψ Φ mn (x + ζ) ω, gaussianCoordField χ q S Ψ Φ mn x ω)
  have hCoordMeas : ∀ y mn, AEMeasurable (fun ω ↦ gaussianCoordField χ q S Ψ Φ mn y ω) P :=
    fun y mn ↦ by
      simp_rw [gaussianCoordField_apply]; exact (measurable_gaussianSynthesisMap_of_xi χ q y S
        mn).comp_aemeasurable (aemeasurable_xiRandomVec hΨ hΦ)
  have hPairMeas : ∀ x ζ mn, AEMeasurable (fun ω ↦ F x ζ ω mn) P := fun x ζ mn ↦
    (hCoordMeas (x + ζ) mn).prodMk (hCoordMeas x mn)
  have hMapEq : ∀ x ζ, P.map (F x ζ) = P.map (F 0 ζ) := fun x ζ ↦ by
    have hind : ∀ y, iIndepFun (fun mn ω ↦ F y ζ ω mn) P := fun y ↦ hGIndep.comp
      (fun _ f ↦ (f (y + ζ), f y)) fun _ ↦ (measurable_pi_apply (y + ζ)).prodMk
        (measurable_pi_apply y)
    rw [show F x ζ = (fun ω mn ↦ F x ζ ω mn) from rfl,
      (iIndepFun_iff_map_fun_eq_pi_map (hPairMeas x ζ)).mp (hind x),
      show F 0 ζ = (fun ω mn ↦ F 0 ζ ω mn) from rfl,
      (iIndepFun_iff_map_fun_eq_pi_map (hPairMeas 0 ζ)).mp (hind 0)]
    congr 1; funext mn
    have hstrict := (isStrictlyHomogeneousScalar_iff P _).mp (hProps mn).2.2.1 2 ![ζ, 0] x
    let toProd : (Fin 2 → ℝ) → ℝ × ℝ := fun u ↦ (u 0, u 1)
    have htm : Measurable toProd := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hm1 := (htm.aemeasurable.map_map_of_aemeasurable
        (AEMeasurable.of_eval fun r ↦ hCoordMeas (![ζ, 0] r + x) mn)).symm.trans
      ((congrArg (Measure.map toProd) hstrict).trans (htm.aemeasurable.map_map_of_aemeasurable
        (AEMeasurable.of_eval fun r ↦ hCoordMeas (![ζ, 0] r) mn)))
    rwa [show toProd ∘ (fun ω r ↦ gaussianCoordField χ q S Ψ Φ mn (![ζ, 0] r + x) ω) =
          fun ω ↦ F x ζ ω mn by ext ω <;> simp [toProd, F, add_comm],
        show toProd ∘ (fun ω r ↦ gaussianCoordField χ q S Ψ Φ mn (![ζ, 0] r) ω) =
          fun ω ↦ F 0 ζ ω mn by ext ω <;> simp [toProd, F]] at hm1
  rw [isWideSenseHomogeneousMatrix_iff]
  refine ⟨isSecondOrderMatrixField_unitMatrixFieldGivenS hδ₀ hδ₁ χ q S hAmp hΨ hΦ, ⟨1, hMean1⟩,
    ⟨fun ζ m n p r ↦ ∫ ω, unitMatrixFieldGivenS δc χ q S Ψ Φ ζ ω m n *
      unitMatrixFieldGivenS δc χ q S Ψ Φ 0 ω p r ∂P, fun x ζ m n p r ↦ ?_⟩⟩
  let φ : (TauCeti.upperTriangle 6 → ℝ × ℝ) → ℝ := fun uv ↦
    gramMatrixField δc (fun mn ↦ (uv mn).1) m n * gramMatrixField δc (fun mn ↦ (uv mn).2) p r
  have hφm : Measurable φ :=
    ((Matrix.measurable_iff.mp (measurable_gramMatrixField δc) m n).comp
      (measurable_pi_iff.mpr fun mn ↦ measurable_fst.comp (measurable_pi_apply mn))).mul
    ((Matrix.measurable_iff.mp (measurable_gramMatrixField δc) p r).comp
      (measurable_pi_iff.mpr fun mn ↦ measurable_snd.comp (measurable_pi_apply mn)))
  have hFM : ∀ y : Space3, AEMeasurable (F y ζ) P := fun y ↦
    AEMeasurable.of_eval fun mn ↦ hPairMeas y ζ mn
  have hlhs : ∫ ω, unitMatrixFieldGivenS δc χ q S Ψ Φ (x + ζ) ω m n *
      unitMatrixFieldGivenS δc χ q S Ψ Φ x ω p r ∂P = ∫ uv, φ uv ∂(P.map (F x ζ)) := by
    simp_rw [unitMatrixFieldGivenS_eq_gramMatrixField]
    exact (integral_map (hFM x) hφm.aestronglyMeasurable).symm
  have hrhs : ∫ ω, unitMatrixFieldGivenS δc χ q S Ψ Φ ζ ω m n *
      unitMatrixFieldGivenS δc χ q S Ψ Φ 0 ω p r ∂P = ∫ uv, φ uv ∂(P.map (F 0 ζ)) := by
    rw [show (fun ω ↦ unitMatrixFieldGivenS δc χ q S Ψ Φ ζ ω m n *
        unitMatrixFieldGivenS δc χ q S Ψ Φ 0 ω p r) = φ ∘ F 0 ζ by
      ext ω; simp [φ, F, unitMatrixFieldGivenS_eq_gramMatrixField]]
    exact (integral_map (hFM 0) hφm.aestronglyMeasurable).symm
  rw [hlhs, hMapEq x ζ, ← hrhs]

/-- Mean-square continuity of `unitMatrixFieldGivenS δc χ q S Ψ Φ` on `ℝ³`. -/
theorem isMeanSquareContinuousMatrix_unitMatrixFieldGivenS {νh : ℕ} {Θ : Type*}
    [MeasurableSpace Θ] {P : Measure Θ} [IsFiniteMeasure P] {δc : ℝ} (hδ₀ : 0 < δc)
    (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    IsMeanSquareContinuousMatrix P (unitMatrixFieldGivenS δc χ q S Ψ Φ) :=
  (msCont_of_ae_frobeniusNorm_le (aestronglyMeasurable_unitMatrixFieldGivenS δc χ q S hΨ hΦ)
    (memLp_gammaBoundCRV_four (Φ := Φ) δc hΨ).2.1
    (ae_frobeniusNorm_unitMatrixFieldGivenS_le hδ₀ hδ₁ χ q S hAmp hΨ hΦ) fun ω ↦
      continuous_unitMatrixFieldGivenS_path hδ₀ hδ₁ χ q S Ψ Φ ω).2

/-- Spatial and marginal properties of `[C(·; S)]`: positive-definite field with unit mean `I₆`,
marginal Wishart law `maxEntMatrixMeasure δc`, and square-integrable inverse Frobenius norm. -/
theorem isPosDefMatrixRandomField_unitMatrixFieldGivenS {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    IsPosDefMatrixRandomField P (unitMatrixFieldGivenS δc χ q S Ψ Φ) onePosDefMatrix6 ∧
      ∀ x : Space3,
        HasLaw (fun ω ↦ gramMatrixSym δc (fun mn ↦ gaussianCoordField χ q S Ψ Φ mn x ω))
          (maxEntMatrixMeasure δc) P ∧
        Integrable (fun ω ↦ frobeniusNorm (unitMatrixFieldGivenS δc χ q S Ψ Φ x ω)⁻¹ ^ 2) P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hProps := fun mn ↦ gaussianCoordField_gaussian_and_normalized χ q S hAmp hIndep hΨ hΦ mn
  have hSpat := fun x ↦ gramMatrixField_spatial_properties hδ₀ hδ₁
    (iIndepFun_gaussianCoordField χ q S hIndep hΨ hΦ)
    (fun mn ↦ (hProps mn).1) (fun mn ↦ (hProps mn).2.1) x
  refine ⟨?_, fun x ↦ ⟨(hSpat x).2.1, ?_⟩⟩
  · rw [isPosDefMatrixRandomField_iff]
    refine ⟨fun x ↦ ?_,
      isWideSenseHomogeneousMatrix_unitMatrixFieldGivenS hδ₀ hδ₁ χ q S hAmp hIndep hΨ hΦ,
      isMeanSquareContinuousMatrix_unitMatrixFieldGivenS hδ₀ hδ₁ χ q S hAmp hΨ hΦ, fun x m n ↦ ?_⟩
    · simp_rw [unitMatrixFieldGivenS_eq_gramMatrixField]; exact (hSpat x).1
    · simp_rw [unitMatrixFieldGivenS_eq_gramMatrixField, coe_onePosDefMatrix6]
      exact (hSpat x).2.2.1 m n
  · simp_rw [unitMatrixFieldGivenS_eq_gramMatrixField]; exact (hSpat x).2.2.2

/-- `[ℂ(·; S)]` is a positive-definite second-order matrix random field on `ℝ³` with mean `C₀`. -/
theorem isPosDefMatrixRandomField_elasticityFieldGivenS {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (C₀ : PosDefMatrix6) {ε δc : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δc)
    (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    IsPosDefMatrixRandomField P (elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ) C₀ ∧
      IsSecondOrderMatrixField P (elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hElast := isPosDefMatrixRandomField_elasticityFieldMatrix P C₀ hε
    (isPosDefMatrixRandomField_unitMatrixFieldGivenS hδ₀ hδ₁ χ q S hAmp hIndep hΨ hΦ).1
  rw [show elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ =
      fun x ω ↦ elasticityFieldMatrix C₀ ε (unitMatrixFieldGivenS δc χ q S Ψ Φ x ω) by
    ext x ω m n; rw [elasticityFieldGivenS_eq_elasticityFieldMatrix]]
  exact ⟨hElast.1, hElast.2.1⟩

/-! ### 3. Uniform Elasticity Bounds `Γ_ℂ` and Coercivity -/

private lemma frobeniusNorm_smul_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n ℝ) : frobeniusNorm (c • A) = c * frobeniusNorm A := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg hc (frobeniusNorm_nonneg A)), mul_pow, frobeniusNorm_sq,
    frobeniusNorm_sq]; congr 1; simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private lemma frobeniusNorm_conj_upperCholesky_le (C₀ : PosDefMatrix6)
    (M : Matrix (Fin 6) (Fin 6) ℝ) :
    frobeniusNorm ((upperCholesky C₀)ᵀ * M * upperCholesky C₀) ≤
      ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * frobeniusNorm M := by
  have hchol := frobeniusNorm_upperCholesky_sq C₀
  have hm := (frobeniusNorm_mul_le ((upperCholesky C₀)ᵀ * M) (upperCholesky C₀)).trans
    (mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le _ _) (frobeniusNorm_nonneg _))
  rw [hchol.2] at hm
  linarith [show frobeniusNorm (upperCholesky C₀) * frobeniusNorm M *
      frobeniusNorm (upperCholesky C₀) =
      ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * frobeniusNorm M by rw [← hchol.1]; ring]

/-- Deterministic uniform Frobenius upper bound `‖[c(x; S, ξ)]‖_F ≤ γ_ℂ(ξ)`. -/
theorem frobeniusNorm_detElasticityMatrix_le {νh : ℕ} (C₀ : PosDefMatrix6) {ε δc : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {ξ : XiCoord νh} (hξ : ξ ∈ paramSpaceXi νh) (x : Space3) :
    frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ≤
      detGammaBoundElasticity C₀ ε δc ξ := by
  have h1 : frobeniusNorm (1 : Matrix (Fin 6) (Fin 6) ℝ) = √6 := by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq]
    have hrow : ∀ i : Fin 6, (∑ j : Fin 6, ((1 : Matrix (Fin 6) (Fin 6) ℝ) i j) ^ 2) = 1 := fun i ↦
      Finset.sum_eq_single i (fun j _ hne ↦ by simp [Matrix.one_apply_ne (Ne.symm hne)])
        (fun hnot ↦ absurd (Finset.mem_univ i) hnot) |>.trans (by simp)
    simp [hrow]
  rw [detElasticityMatrix_def, elasticityFieldMatrix_def, detGammaBoundElasticity_def,
    frobeniusNorm_smul_nonneg (by positivity : 0 ≤ 1 / (1 + ε))]
  have hsum : frobeniusNorm (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + detUnitMatrixField δc χ q S ξ x) ≤
      ε * √6 + detGammaBoundC δc ξ := by
    refine (frobeniusNorm_add_le _ _).trans ?_; rw [frobeniusNorm_smul_nonneg hε.le, h1]
    exact add_le_add_right (frobeniusNorm_detUnitMatrixField_le hδ₀ hδ₁ χ q S hAmp hξ x) _
  have hmul : frobeniusNorm ((upperCholesky C₀)ᵀ *
      (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + detUnitMatrixField δc χ q S ξ x) * upperCholesky C₀) ≤
      ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * (ε * √6 + detGammaBoundC δc ξ) :=
    (frobeniusNorm_conj_upperCholesky_le C₀ _).trans
      (mul_le_mul_of_nonneg_left hsum (trace_pos_of_posDefMatrix6 C₀).le)
  exact (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / (1 + ε))).trans_eq (by ring)

/-- Positive `(x, S)`-independent random variable `Γ_ℂ = γ_ℂ(Ξ)` bounding `‖[ℂ(x; S)]‖_F`. -/
def gammaBoundElasticityRV {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) : ℝ :=
  detGammaBoundElasticity C₀ ε δc (xiRandomVec Ψ Φ ω)
theorem gammaBoundElasticityRV_def {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    gammaBoundElasticityRV C₀ ε δc Ψ Φ ω =
      detGammaBoundElasticity C₀ ε δc (xiRandomVec Ψ Φ ω) := by
  unfold gammaBoundElasticityRV; rfl
@[simp] theorem gammaBoundElasticityRV_apply {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (ω : Θ) :
    gammaBoundElasticityRV C₀ ε δc Ψ Φ ω = ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace *
      (1 + ε)⁻¹ * (ε * √6 + gammaBoundCRV δc Ψ Φ ω) := by
  rw [gammaBoundElasticityRV_def, detGammaBoundElasticity_def, gammaBoundCRV_def]

/-- Positivity and `L²`/`L⁴` integrability of `Γ_ℂ`. -/
theorem memLp_gammaBoundElasticityRV_four {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsFiniteMeasure P] (C₀ : PosDefMatrix6) {ε δc : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P) :
    (∀ ω : Θ, 0 < gammaBoundElasticityRV C₀ ε δc Ψ Φ ω) ∧
      MemLp (gammaBoundElasticityRV C₀ ε δc Ψ Φ) 4 P ∧
      MemLp (gammaBoundElasticityRV C₀ ε δc Ψ Φ) 2 P ∧
      Integrable (fun ω ↦ (gammaBoundElasticityRV C₀ ε δc Ψ Φ ω) ^ 2) P ∧
      Integrable (fun ω ↦ (gammaBoundElasticityRV C₀ ε δc Ψ Φ ω) ^ 4) P := by
  have hpos : ∀ ω : Θ, 0 < gammaBoundElasticityRV C₀ ε δc Ψ Φ ω := fun ω ↦ by
    rw [gammaBoundElasticityRV_apply]; have htr := trace_pos_of_posDefMatrix6 C₀
    have hg := gammaBoundCRV_pos hδ₀ hδ₁ Ψ Φ ω; positivity
  have hLp4 : MemLp (gammaBoundElasticityRV C₀ ε δc Ψ Φ) 4 P := by
    rw [funext fun ω ↦ gammaBoundElasticityRV_apply C₀ ε δc Ψ Φ ω]
    exact ((memLp_const _).add (memLp_gammaBoundCRV_four (Φ := Φ) δc hΨ).1).const_mul _
  have hLp2 : MemLp (gammaBoundElasticityRV C₀ ε δc Ψ Φ) 2 P := hLp4.mono_exponent (by norm_num)
  refine ⟨hpos, hLp4, hLp2, hLp2.integrable_sq,
    (hLp4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun ω ↦ ?_)⟩
  dsimp only; rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (hpos ω).le]

private lemma coercivity_of_gramMatrixField (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hRayleighC₀ : ∀ v : VoigtVec,
      c₀ * ‖v‖ ^ 2 ≤ inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin v) v)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (g : TauCeti.upperTriangle 6 → ℝ)
    (u : VoigtVec) : coercivityConst c₀ ε * ‖u‖ ^ 2 ≤
      inner ℝ ((elasticityFieldMatrix C₀ ε (gramMatrixField δc g)).toEuclideanLin u) u := by
  have hlow := rayleigh_lower_bound_elasticityFieldMatrix C₀ hε
    (posDef_gramMatrixField hδ₀ hδ₁ g).2.2 u
  have hc := mul_le_mul_of_nonneg_left (hRayleighC₀ u) (by positivity : 0 ≤ ε / (1 + ε))
  rw [coercivityConst_apply]
  linarith [show (ε / (1 + ε)) * (c₀ * ‖u‖ ^ 2) = (c₀ * ε / (1 + ε)) * ‖u‖ ^ 2 by ring]

/-- Upper/lower Rayleigh and bilinear bounds for `[ℂ(·; S)]`, uniform in `x ∈ ℝ³` and `S`. -/
theorem corollary_elasticityFieldGivenS_bounds {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hRayleighC₀ : ∀ v : VoigtVec,
      c₀ * ‖v‖ ^ 2 ≤ inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin v) v)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    0 < coercivityConst c₀ ε ∧
      (∀ᵐ ω ∂P, ∀ (x : Space3) {u : VoigtVec}, u ≠ 0 →
        inner ℝ ((elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω).toEuclideanLin u) u / ‖u‖ ^ 2 ≤
          frobeniusNorm (elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω) ∧
        frobeniusNorm (elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω) ≤
          gammaBoundElasticityRV C₀ ε δc Ψ Φ ω) ∧
      (∀ᵐ ω ∂P, ∀ (x : Space3) (u v : VoigtVec),
        |inner ℝ ((elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω).toEuclideanLin u) v| ≤
          gammaBoundElasticityRV C₀ ε δc Ψ Φ ω * ‖u‖ * ‖v‖) ∧
      (∀ (x : Space3) (ω : Θ) (u : VoigtVec),
        coercivityConst c₀ ε * ‖u‖ ^ 2 ≤
          inner ℝ ((elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω).toEuclideanLin u) u) := by
  have hAE_frob : ∀ᵐ ω ∂P, ∀ x : Space3,
      frobeniusNorm (elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω) ≤
        gammaBoundElasticityRV C₀ ε δc Ψ Φ ω := by
    filter_upwards [ae_mem_paramSpaceXi hΨ hΦ] with ω hω x
    rw [elasticityFieldGivenS_def, gammaBoundElasticityRV_def]
    exact frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hAmp hω x
  refine ⟨by rw [coercivityConst_apply]; positivity, ?_, ?_, fun x ω u ↦ by
    rw [elasticityFieldGivenS_eq_elasticityFieldMatrix, unitMatrixFieldGivenS_eq_gramMatrixField]
    exact coercivity_of_gramMatrixField C₀ hRayleighC₀ hε hδ₀ hδ₁ _ u⟩
  · filter_upwards [hAE_frob] with ω hω x u hu
    let M : Matrix (Fin 6) (Fin 6) ℝ := elasticityFieldGivenS C₀ ε δc χ q S Ψ Φ x ω
    refine ⟨(div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mpr ?_, hω x⟩
    linarith [le_abs_self (inner ℝ (M.toEuclideanLin u) u),
      abs_inner_le_frobeniusNorm_of_le (le_rfl : frobeniusNorm M ≤ frobeniusNorm M) u u,
      show frobeniusNorm M * ‖u‖ * ‖u‖ = frobeniusNorm M * ‖u‖ ^ 2 by ring]
  · filter_upwards [hAE_frob] with ω hω x u v; exact abs_inner_le_frobeniusNorm_of_le (hω x) u v

/-! ### 4. Random-Spectrum Field `[ℂ̃]` and Small-Dispersion Expectation -/

/-- Unit-mean counterpart `[C̃(x)](ω) = [C(x; S(ω))](ω)` with uncertain spectral measure. -/
def uncertainUnitMatrixField {νh : ℕ} {Θ : Type*} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S_rv : Θ → SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    Matrix (Fin 6) (Fin 6) ℝ := detUnitMatrixField δc χ q (S_rv ω) (xiRandomVec Ψ Φ ω) x
theorem uncertainUnitMatrixField_def {νh : ℕ} {Θ : Type*} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S_rv : Θ → SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω =
      detUnitMatrixField δc χ q (S_rv ω) (xiRandomVec Ψ Φ ω) x := by
  unfold uncertainUnitMatrixField; rfl
@[simp] theorem uncertainUnitMatrixField_eq_givenS {νh : ℕ} {Θ : Type*} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S_rv : Θ → SpectrumParam νh)
    (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω =
      unitMatrixFieldGivenS δc χ q (S_rv ω) Ψ Φ x ω := by
  rw [uncertainUnitMatrixField_def, unitMatrixFieldGivenS_def]

/-- Non-Gaussian elasticity random field `[ℂ̃(x)](ω) = [ℂ(x; S(ω))](ω)` with uncertain spectrum. -/
def uncertainElasticityField {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S_rv : Θ → SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (x : Space3) (ω : Θ) : Matrix (Fin 6) (Fin 6) ℝ :=
  detElasticityMatrix C₀ ε δc χ q (S_rv ω) (xiRandomVec Ψ Φ ω) x
theorem uncertainElasticityField_def {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S_rv : Θ → SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (x : Space3) (ω : Θ) : uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω =
      detElasticityMatrix C₀ ε δc χ q (S_rv ω) (xiRandomVec Ψ Φ ω) x := by
  unfold uncertainElasticityField; rfl
@[simp] theorem uncertainElasticityField_eq_givenS {νh : ℕ} {Θ : Type*} (C₀ : PosDefMatrix6)
    (ε δc : ℝ) (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S_rv : Θ → SpectrumParam νh) (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ)
    (x : Space3) (ω : Θ) : uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω =
      elasticityFieldGivenS C₀ ε δc χ q (S_rv ω) Ψ Φ x ω := by
  rw [uncertainElasticityField_def, elasticityFieldGivenS_def]

private def qPiecewise {νh : ℕ} (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (βh : HalfSpectralGrid νh) : Matrix (Fin 3) (Fin νh) ℝ → ℝ := by
  classical exact (paramSpaceY νh).piecewise (q βh) 0

private lemma measurableSet_paramSpaceY_local (νh : ℕ) : MeasurableSet (paramSpaceY νh) :=
  (show paramSpaceY νh = ⋂ j, ⋂ b,
      (fun y : Matrix (Fin 3) (Fin νh) ℝ ↦ y j b) ⁻¹' Icc 0 1 by
        ext y; simp [mem_paramSpaceY_iff]) ▸
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun b ↦
      measurableSet_Icc.preimage (Matrix.measurable_iff.mp measurable_id j b)

private lemma measurable_qPiecewise {νh : ℕ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh)) (βh : HalfSpectralGrid νh) :
    Measurable (qPiecewise q βh) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp (hq βh) U hU
  have hOfCont : Continuous (Matrix.of : (Fin 3 → Fin νh → ℝ) → Matrix (Fin 3) (Fin νh) ℝ) := by
    fun_prop
  have hV_meas : MeasurableSet V := (hV_open.preimage hOfCont).measurableSet.preimage
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Matrix.measurable_iff.mp measurable_id i j)
  refine (show qPiecewise q βh ⁻¹' U = (V ∩ paramSpaceY νh) ∪
      ((paramSpaceY νh)ᶜ ∩ ((0 : Matrix (Fin 3) (Fin νh) ℝ → ℝ) ⁻¹' U)) by
    ext y; by_cases hy : y ∈ paramSpaceY νh
    · simp [qPiecewise, hy, (by simpa [hy] using (show y ∈ q βh ⁻¹' U ∩ paramSpaceY νh ↔
        y ∈ V ∩ paramSpaceY νh by rw [hV_eq]) : q βh y ∈ U ↔ y ∈ V)]
    · simp [qPiecewise, hy]) ▸ (hV_meas.inter (measurableSet_paramSpaceY_local νh)).union
      ((measurableSet_paramSpaceY_local νh).compl.inter
        (hU.measurableSet.preimage measurable_const))

private lemma qPiecewise_eq_on_paramSpaceY {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    {s : SpectrumParam νh} (hs : s.2 ∈ paramSpaceY νh) (ξ : XiCoord νh) (x : Space3) :
    (∀ mn, gaussianSynthesisMap χ (qPiecewise q) x s (ξ.1 mn) (ξ.2 mn) =
        gaussianSynthesisMap χ q x s (ξ.1 mn) (ξ.2 mn)) ∧
      (∀ δc, detUnitMatrixField δc χ (qPiecewise q) s ξ x = detUnitMatrixField δc χ q s ξ x) := by
  have hqp : ∀ βh, qPiecewise q βh s.2 = q βh s.2 := fun βh ↦ by
    classical exact Set.piecewise_eq_of_mem _ _ _ hs
  have hw : ∀ β, perturbedSampleWeight χ (qPiecewise q) s.2 β =
      perturbedSampleWeight χ q s.2 β := fun β ↦ by
    simp [perturbedSampleWeight_def, fullAmplitude_def, halfAmplitude_def, hqp]
  have hg : ∀ mn, gaussianSynthesisMap χ (qPiecewise q) x s (ξ.1 mn) (ξ.2 mn) =
      gaussianSynthesisMap χ q x s (ξ.1 mn) (ξ.2 mn) := fun mn ↦ by
    simp [gaussianSynthesisMap_def, hw]
  exact ⟨hg, fun δc ↦ by simp [detUnitMatrixField_def, hg]⟩

private lemma measurable_gaussianSynthesisMap_joint {νh : ℕ} (χ : Space3 → ℝ)
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh)) (x : Space3)
    (mn : TauCeti.upperTriangle 6) :
    Measurable fun p : SpectrumParam νh × XiCoord νh ↦
      gaussianSynthesisMap χ (qPiecewise q) x p.1 (p.2.1 mn) (p.2.2 mn) := by
  have hfull : ∀ β : SpectralGrid νh,
      Measurable fun y : Matrix (Fin 3) (Fin νh) ℝ ↦ fullAmplitude χ (qPiecewise q) y β := fun β ↦
    by simp_rw [fullAmplitude_def, halfAmplitude_def]
       exact measurable_const.mul (measurable_qPiecewise hq _)
  have hw : ∀ β : SpectralGrid νh, Measurable fun p : SpectrumParam νh × XiCoord νh ↦
      perturbedSampleWeight χ (qPiecewise q) p.1.2 β := fun β ↦ by
    simp_rw [perturbedSampleWeight_def]
    exact (((hfull β).pow_const 2).comp (measurable_snd.comp measurable_fst)).mul
      ((Finset.measurable_sum _ fun β' _ ↦
        (hfull β').pow_const 2).inv.comp (measurable_snd.comp measurable_fst))
  simp_rw [gaussianSynthesisMap_def]; refine Finset.measurable_sum _ fun β _ ↦ ?_
  have hz : Measurable fun p : SpectrumParam νh × XiCoord νh ↦ p.2.1 mn β :=
    (measurable_pi_apply β).comp
      ((measurable_pi_apply mn).comp (measurable_fst.comp measurable_snd))
  have hφ : Measurable fun p : SpectrumParam νh × XiCoord νh ↦ p.2.2 mn β :=
    (measurable_pi_apply β).comp
      ((measurable_pi_apply mn).comp (measurable_snd.comp measurable_snd))
  have hθ : Measurable fun p : SpectrumParam νh × XiCoord νh ↦
      ∑ j : Fin 3, (Real.pi / p.1.1 j) * unitGridCoord νh (β j) * x j :=
    Finset.measurable_sum _ fun j _ ↦
      ((measurable_const.div ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp
        (measurable_fst.comp measurable_fst))).mul measurable_const).mul measurable_const
  exact ((((hw β).const_mul 2).sqrt).mul hz).mul (Real.continuous_cos.measurable.comp (hφ.add hθ))

/-- Positive-definiteness, second-order integrability, mean-square continuity, uniform `Γ_ℂ`
Frobenius bound, and uniform `c̲_ε = c̲₀ ε / (1 + ε)` coercivity of `[ℂ̃]`. -/
theorem uncertainElasticityField_bounds_and_regularity {νh : ℕ} {Θ : Type*}
    [MeasurableSpace Θ] {P : Measure Θ} [IsFiniteMeasure P] (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hc₀ : 0 < c₀) (hRayleighC₀ : ∀ v : VoigtVec,
      c₀ * ‖v‖ ^ 2 ≤ inner ℝ (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin v) v)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh))
    (hAmpY : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {wMin wMax : Fin 3 → ℝ} {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    0 < coercivityConst c₀ ε ∧
      (∀ (x : Space3) (ω : Θ), (uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω).PosDef) ∧
      IsSecondOrderMatrixField P (uncertainUnitMatrixField δc χ q S_rv Ψ Φ) ∧
      IsSecondOrderMatrixField P (uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ) ∧
      IsMeanSquareContinuousMatrix P (uncertainUnitMatrixField δc χ q S_rv Ψ Φ) ∧
      IsMeanSquareContinuousMatrix P (uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ) ∧
      (∀ᵐ ω ∂P, ∀ x : Space3,
        frobeniusNorm (uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω) ≤
          gammaBoundElasticityRV C₀ ε δc Ψ Φ ω) ∧
      (∀ᵐ ω ∂P, ∀ (x : Space3) (u v : VoigtVec),
        |inner ℝ ((uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω).toEuclideanLin u) v| ≤
          gammaBoundElasticityRV C₀ ε δc Ψ Φ ω * ‖u‖ * ‖v‖) ∧
      (∀ (x : Space3) (ω : Θ) (u : VoigtVec),
        coercivityConst c₀ ε * ‖u‖ ^ 2 ≤
          inner ℝ ((uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω).toEuclideanLin u) u) := by
  have hBddU : ∀ᵐ ω ∂P, ∀ x : Space3,
      frobeniusNorm (uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω) ≤ gammaBoundCRV δc Ψ Φ ω := by
    filter_upwards [hS_mem, ae_mem_paramSpaceXi hΨ hΦ] with ω hS hξ x
    rw [uncertainUnitMatrixField_def, gammaBoundCRV_def]
    exact frobeniusNorm_detUnitMatrixField_le hδ₀ hδ₁ χ q (S_rv ω)
      (hAmpY _ ((mem_paramSpaceS_iff _ _ _ _).mp hS).2) hξ x
  have hBddE : ∀ᵐ ω ∂P, ∀ x : Space3,
      frobeniusNorm (uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω) ≤
        gammaBoundElasticityRV C₀ ε δc Ψ Φ ω := by
    filter_upwards [hS_mem, ae_mem_paramSpaceXi hΨ hΦ] with ω hS hξ x
    rw [uncertainElasticityField_def, gammaBoundElasticityRV_def]
    exact frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q (S_rv ω)
      (hAmpY _ ((mem_paramSpaceS_iff _ _ _ _).mp hS).2) hξ x
  have hUnitAESM : ∀ x m n,
      AEStronglyMeasurable (fun ω ↦ uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω m n) P :=
    fun x m n ↦ by
      have hm_pw : Measurable fun p : SpectrumParam νh × XiCoord νh ↦
          detUnitMatrixField δc χ (qPiecewise q) p.1 p.2 x m n := by
        simp_rw [detUnitMatrixField_def]
        exact (Matrix.measurable_iff.mp (measurable_gramMatrixField δc) m n).comp
          (measurable_pi_iff.mpr fun mn ↦ measurable_gaussianSynthesisMap_joint χ hq x mn)
      refine (hm_pw.comp_aemeasurable
        (hS_meas.prodMk (aemeasurable_xiRandomVec hΨ hΦ))).aestronglyMeasurable.congr ?_
      filter_upwards [hS_mem] with ω hS
      exact congrFun (congrFun ((qPiecewise_eq_on_paramSpaceY χ q
        ((mem_paramSpaceS_iff _ _ _ _).mp hS).2 (xiRandomVec Ψ Φ ω) x).2 δc) m) n
  have hContU_path : ∀ ω, Continuous fun y ↦ uncertainUnitMatrixField δc χ q S_rv Ψ Φ y ω :=
    fun ω ↦ by
      simp_rw [uncertainUnitMatrixField_def]
      exact continuous_detUnitMatrixField_path hδ₀ hδ₁ χ q (S_rv ω) (xiRandomVec Ψ Φ ω)
  obtain ⟨hSecU, hContU⟩ := msCont_of_ae_frobeniusNorm_le hUnitAESM
    (memLp_gammaBoundCRV_four (Φ := Φ) δc hΨ).2.1 hBddU hContU_path
  have hAffCont : Continuous (elasticityFieldMatrix C₀ ε) := by
    refine continuous_matrix fun m n ↦ ?_; simp_rw [elasticityFieldMatrix_def]; fun_prop
  have hElastEq : ∀ y ω, uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ y ω =
      elasticityFieldMatrix C₀ ε (uncertainUnitMatrixField δc χ q S_rv Ψ Φ y ω) := fun y ω ↦ by
    rw [uncertainElasticityField_def, detElasticityMatrix_def, uncertainUnitMatrixField_def]
  have hElastAESM : ∀ x m n,
      AEStronglyMeasurable (fun ω ↦ uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω m n) P :=
    fun x m n ↦ by
      simp_rw [hElastEq]
      exact (((Matrix.measurable_iff.mp measurable_id m n).comp
        hAffCont.measurable).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval
          fun j ↦ (hUnitAESM x i j).aemeasurable)).aestronglyMeasurable
  obtain ⟨hSecE, hContE⟩ := msCont_of_ae_frobeniusNorm_le hElastAESM
    (memLp_gammaBoundElasticityRV_four (Φ := Φ) C₀ hε hδ₀ hδ₁ hΨ).2.2.1 hBddE fun ω ↦ by
      simp_rw [hElastEq]; exact hAffCont.comp (hContU_path ω)
  refine ⟨by rw [coercivityConst_apply]; positivity, fun x ω ↦ by
      rw [uncertainElasticityField_def, detElasticityMatrix_def, detUnitMatrixField_def]
      exact posDef_elasticityFieldMatrix C₀ hε (posDef_gramMatrixField hδ₀ hδ₁ _).2.2,
    hSecU, hSecE, hContU, hContE, hBddE, ?_, fun x ω u ↦ by
      rw [uncertainElasticityField_def, detElasticityMatrix_def, detUnitMatrixField_def]
      exact coercivity_of_gramMatrixField C₀ hRayleighC₀ hε hδ₀ hδ₁ _ u⟩
  filter_upwards [hBddE] with ω hω x u v; exact abs_inner_le_frobeniusNorm_of_le (hω x) u v

/-- Under independence `S_rv ⟂ᵢ[P] Ξ`, off-diagonal expectations of `[C̃(x)]` vanish and as
`δ_c → 0⁺` the expectations of `[C̃(x)]` and `[ℂ̃(x)]` converge to `[I₆]` and `[C̲]`. -/
theorem tendsto_integral_uncertainElasticityField {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    (χ : Space3 → ℝ) {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh))
    (hAmpY : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {wMin wMax : Fin 3 → ℝ} {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (xiGermFamily Ψ Φ) P) (hS_indep : S_rv ⟂ᵢ[P] xiRandomVec Ψ Φ)
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) (x : Space3) :
    (∀ {δc : ℝ}, 0 < δc → δc < √(7 / 11) → ∀ {m n : Fin 6}, m ≠ n →
        ∫ ω, uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω m n ∂P = 0) ∧
      (∀ m n : Fin 6,
        Tendsto (fun δc : ℝ ↦ ∫ ω, uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω m n ∂P)
          (𝓝[>] 0) (𝓝 ((1 : Matrix (Fin 6) (Fin 6) ℝ) m n))) ∧
      (∀ m n : Fin 6,
        Tendsto (fun δc : ℝ ↦ ∫ ω, uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω m n ∂P)
          (𝓝[>] 0) (𝓝 ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) m n))) := by
  classical
  have hProbP : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hξ_meas := aemeasurable_xiRandomVec hΨ hΦ; obtain ⟨ω₀, hω₀⟩ := hS_mem.exists
  let sProj : SpectrumParam νh → SpectrumParam νh :=
    fun s ↦ if s ∈ paramSpaceS νh wMin wMax then s else S_rv ω₀
  have hsProj_mem : ∀ s, sProj s ∈ paramSpaceS νh wMin wMax := fun s ↦ by
    dsimp only [sProj]; split_ifs with hs; exacts [hs, hω₀]
  have hsProj_meas : Measurable sProj := Measurable.ite
    (paramSpaceS_def νh wMin wMax ▸ (isCompact_paramSpaceW wMin wMax).isClosed.measurableSet.prod
      (measurableSet_paramSpaceY_local νh)) measurable_id measurable_const
  let P_S : Measure (SpectrumParam νh) := P.map S_rv
  let P_Ξ : Measure (XiCoord νh) := P.map (xiRandomVec Ψ Φ)
  have hPS_prob : IsProbabilityMeasure P_S :=
    (Measure.isProbabilityMeasure_map_iff hS_meas).mpr hProbP
  have hPΞ_prob : IsProbabilityMeasure P_Ξ :=
    (Measure.isProbabilityMeasure_map_iff hξ_meas).mpr hProbP
  have hProdLaw : P.map (fun ω ↦ (S_rv ω, xiRandomVec Ψ Φ ω)) = P_S.prod P_Ξ :=
    hS_indep.map_prod_eq_prod_map_map hS_meas hξ_meas
  let G : TauCeti.upperTriangle 6 → Space3 → SpectrumParam νh → XiCoord νh → ℝ :=
    fun ij y s ξ ↦ gaussianSynthesisMap χ (qPiecewise q) y (sProj s) (ξ.1 ij) (ξ.2 ij)
  have hG_meas : ∀ ij, Measurable fun p : SpectrumParam νh × XiCoord νh ↦ G ij x p.1 p.2 :=
    fun ij ↦ (measurable_gaussianSynthesisMap_joint χ hq x ij).comp
      (hsProj_meas.prodMap measurable_id)
  have hG_coord_meas : ∀ ij s, Measurable (G ij x s) := fun ij s ↦
    (hG_meas ij).comp (measurable_const.prodMk measurable_id)
  have hG_comp : ∀ ij s ω, G ij x s (xiRandomVec Ψ Φ ω) =
      gaussianCoordField χ q (sProj s) Ψ Φ ij x ω := fun ij s ω ↦ by
    rw [gaussianCoordField_apply]; exact (qPiecewise_eq_on_paramSpaceY χ q
      ((mem_paramSpaceS_iff _ _ _ _).mp (hsProj_mem s)).2 (xiRandomVec Ψ Φ ω) x).1 ij
  have hG_indep : ∀ s, iIndepFun (fun ij ↦ G ij x s) P_Ξ := fun s ↦ by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro I sets hsets
    have hpull := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      ((iIndepFun_gaussianCoordField χ q (sProj s) hIndep hΨ hΦ).comp
        (fun _ f ↦ f x) fun _ ↦ measurable_pi_apply x)) I hsets
    have hpre : ∀ ij ∈ I, P_Ξ (G ij x s ⁻¹' sets ij) =
        P ((fun ω ↦ gaussianCoordField χ q (sProj s) Ψ Φ ij x ω) ⁻¹' sets ij) := fun ij hij ↦ by
      rw [Measure.map_apply_of_aemeasurable hξ_meas (hG_coord_meas ij s (hsets ij hij))]
      congr 1; ext ω; simp [hG_comp]
    have hmInter : MeasurableSet (⋂ ij ∈ I, G ij x s ⁻¹' sets ij) :=
      MeasurableSet.biInter (Finset.countable_toSet I) fun ij hij ↦
        hG_coord_meas ij s (hsets ij hij)
    change (P.map (xiRandomVec Ψ Φ)) (⋂ ij ∈ I, G ij x s ⁻¹' sets ij) = _
    rw [Measure.map_apply_of_aemeasurable hξ_meas hmInter,
      show (xiRandomVec Ψ Φ) ⁻¹' (⋂ ij ∈ I, G ij x s ⁻¹' sets ij) = ⋂ ij ∈ I,
          ((fun f : Space3 → ℝ ↦ f x) ∘ fun ω y ↦ gaussianCoordField χ q (sProj s) Ψ Φ ij y ω) ⁻¹'
            sets ij by ext ω; simp [hG_comp], hpull]
    exact Finset.prod_congr rfl fun ij hij ↦ (hpre ij hij).symm
  have hG_lp : ∀ ij s, MemLp (G ij x s) 2 P_Ξ := fun ij s ↦ by
    have hsec := (isSecondOrderScalarField_iff P _).mp
      (isSecondOrderScalarField_gaussianSpectralField χ q (sProj s)
        (iIndepFun_slice_of_xiGermFamily hIndep ij) (hΨ ij) (hΦ ij)) x
    refine (memLp_two_iff_integrable_sq (hG_coord_meas ij s).aestronglyMeasurable).mpr ?_
    rw [integrable_map_measure ((hG_coord_meas ij s).pow_const 2).aestronglyMeasurable hξ_meas]
    refine hsec.integrable_sq.congr (Eventually.of_forall fun ω ↦ ?_)
    change (gaussianSpectralField χ q (sProj s) _ (Φ ij) x ω) ^ 2 =
      (G ij x s (xiRandomVec Ψ Φ ω)) ^ 2; rw [hG_comp, gaussianCoordField_def]
  have hG_norm : ∀ ij s, ∫ ξ, G ij x s ξ ∂P_Ξ = 0 ∧ ∫ ξ, (G ij x s ξ) ^ 2 ∂P_Ξ = 1 := fun ij s ↦ by
    have hn := (isNormalizedScalarField_iff P _).mp
      (gaussianCoordField_gaussian_and_normalized χ q (sProj s)
        (hAmpY _ ((mem_paramSpaceS_iff _ _ _ _).mp (hsProj_mem s)).2) hIndep hΨ hΦ ij).2.1 x
    refine ⟨?_, ?_⟩
    · rw [integral_map hξ_meas (hG_coord_meas ij s).aestronglyMeasurable]
      simp_rw [hG_comp]; exact hn.1
    · rw [integral_map hξ_meas ((hG_coord_meas ij s).pow_const 2).aestronglyMeasurable]
      simp_rw [hG_comp]; exact hn.2
  have hBridge : ∀ (δc : ℝ) (m n : Fin 6),
      ∫ ω, uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω m n ∂P =
        ∫ p, gramMatrixField δc (fun ij ↦ G ij x p.1 p.2) m n ∂(P_S.prod P_Ξ) := fun δc m n ↦ by
    have hφm : Measurable fun p : SpectrumParam νh × XiCoord νh ↦
        gramMatrixField δc (fun ij ↦ G ij x p.1 p.2) m n :=
      (Matrix.measurable_iff.mp (measurable_gramMatrixField δc) m n).comp
        (measurable_pi_iff.mpr fun ij ↦ hG_meas ij)
    rw [← hProdLaw, integral_map (hS_meas.prodMk hξ_meas) hφm.aestronglyMeasurable]
    refine integral_congr_ae ?_; filter_upwards [hS_mem] with ω hS
    have hs_eq : sProj (S_rv ω) = S_rv ω := ite_eq_left_iff.mpr fun hnot ↦ absurd hS hnot
    have hpw := (qPiecewise_eq_on_paramSpaceY χ q
      ((mem_paramSpaceS_iff _ _ _ _).mp hS).2 (xiRandomVec Ψ Φ ω) x).2 δc
    rw [uncertainUnitMatrixField_def, ← hpw, detUnitMatrixField_def]; simp only [G, hs_eq]
  have hOff : ∀ {δc : ℝ}, 0 < δc → δc < √(7 / 11) → ∀ {m n : Fin 6}, m ≠ n →
      ∫ ω, uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω m n ∂P = 0 := fun {δc} hδ₀ hδ₁ {m n} hmn ↦
    (hBridge _ _ _).trans (integral_perturbedGramMatrix_offDiag hδ₀ hδ₁ hG_meas hG_indep hG_lp
      (fun ij s ↦ (hG_norm ij s).1) (fun ij s ↦ (hG_norm ij s).2) hmn)
  have hTendU : ∀ m n : Fin 6,
      Tendsto (fun δc : ℝ ↦ ∫ ω, uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω m n ∂P)
        (𝓝[>] 0) (𝓝 ((1 : Matrix (Fin 6) (Fin 6) ℝ) m n)) := fun m n ↦ by
    simp_rw [hBridge _ m n]; exact tendsto_integral_perturbedGramMatrix hG_meas hG_indep hG_lp
      (fun ij s ↦ (hG_norm ij s).1) (fun ij s ↦ (hG_norm ij s).2) m n
  refine ⟨hOff, hTendU, fun m n ↦ ?_⟩
  obtain ⟨c₀, hc₀, hRay⟩ := exists_rayleigh_lower_bound_posDefMatrix6 C₀
  have hev_win : ∀ᶠ δc in 𝓝[>] (0 : ℝ), 0 < δc ∧ δc < √(7 / 11) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds (by positivity : (0 : ℝ) < √(7 / 11))] with δc hlt hgt
    exact ⟨hgt, hlt⟩
  let linFn : (Fin 6 → Fin 6 → ℝ) → ℝ := fun M ↦ (1 / (1 + ε)) * ∑ k : Fin 6, ∑ l : Fin 6,
    (upperCholesky C₀) k m * (ε * (1 : Matrix (Fin 6) (Fin 6) ℝ) k l + M k l) *
      (upperCholesky C₀) l n
  have hlin_cont : Continuous linFn := by dsimp only [linFn]; fun_prop
  have hmat_entry : ∀ M : Matrix (Fin 6) (Fin 6) ℝ,
      elasticityFieldMatrix C₀ ε M m n = linFn (fun k l ↦ M k l) := fun M ↦ by
    rw [elasticityFieldMatrix_def, Matrix.smul_apply, smul_eq_mul]; dsimp only [linFn]; congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
  have hlin_one : linFn (fun k l ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ) k l) =
      (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) m n := by
    have h1 : ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + 1 = (1 + ε) • 1 := by
      ext i j; simp [Matrix.add_apply]; ring
    rw [← hmat_entry 1, elasticityFieldMatrix_def, h1, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, transpose_upperCholesky_mul_self, smul_smul,
      one_div_mul_cancel (by linarith), one_smul]
  rw [← hlin_one]
  refine ((hlin_cont.tendsto _).comp
    (tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ hTendU k l)).congr' ?_
  filter_upwards [hev_win] with δc ⟨hδ₀, hδ₁⟩
  have hIntU : ∀ k l : Fin 6,
      Integrable (fun ω ↦ uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω k l) P := fun k l ↦
    (((isSecondOrderMatrixField_iff P _).mp
      (uncertainElasticityField_bounds_and_regularity C₀ hc₀ hRay hε hδ₀ hδ₁ χ hq hAmpY
        hS_meas hS_mem hΨ hΦ).2.2.1) x k l).integrable one_le_two
  let gTerm : Fin 6 → Fin 6 → Θ → ℝ := fun k l ω ↦ (upperCholesky C₀) k m *
    (ε * (1 : Matrix (Fin 6) (Fin 6) ℝ) k l + uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω k l) *
      (upperCholesky C₀) l n
  have hIntTerm : ∀ k l : Fin 6, Integrable (gTerm k l) P := fun k l ↦
    (((integrable_const _).add (hIntU k l)).const_mul _).mul_const _
  have hIntRow : ∀ k : Fin 6, Integrable (fun ω ↦ ∑ l : Fin 6, gTerm k l ω) P := fun k ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hIntTerm k l
  have hexp : (fun ω ↦ uncertainElasticityField C₀ ε δc χ q S_rv Ψ Φ x ω m n) =
      fun ω ↦ (1 / (1 + ε)) * ∑ k : Fin 6, ∑ l : Fin 6, gTerm k l ω := funext fun ω ↦ by
    rw [uncertainElasticityField_def, detElasticityMatrix_def, ← uncertainUnitMatrixField_def,
      hmat_entry]
  rw [hexp, integral_const_mul]
  have hsum_eq : (∫ ω, (∑ k : Fin 6, ∑ l : Fin 6, gTerm k l ω) ∂P) =
      ∑ k : Fin 6, ∑ l : Fin 6, ∫ ω, gTerm k l ω ∂P := by
    rw [integral_finsetSum (Finset.univ : Finset (Fin 6)) fun k _ ↦ hIntRow k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_finsetSum (f := gTerm k) (Finset.univ : Finset (Fin 6)) fun l _ ↦ hIntTerm k l
  rw [hsum_eq]
  change (1 / (1 + ε)) * ∑ k : Fin 6, ∑ l : Fin 6,
      (upperCholesky C₀) k m *
        (ε * (1 : Matrix (Fin 6) (Fin 6) ℝ) k l +
          ∫ ω, uncertainUnitMatrixField δc χ q S_rv Ψ Φ x ω k l ∂P) *
        (upperCholesky C₀) l n =
    (1 / (1 + ε)) * ∑ k : Fin 6, ∑ l : Fin 6, ∫ ω, gTerm k l ω ∂P
  refine congrArg ((1 / (1 + ε)) * ·)
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
  dsimp only [gTerm]; rw [integral_mul_const, integral_const_mul,
    integral_add (integrable_const _) (hIntU k l), integral_const, probReal_univ, one_smul]

end Papers.arxiv_2106_07706
end
