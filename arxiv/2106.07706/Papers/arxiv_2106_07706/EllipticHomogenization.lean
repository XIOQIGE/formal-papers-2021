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

public import Papers.arxiv_2106_07706.EllipticBVP
public import Papers.arxiv_2106_07706.GammaTransform
public import Papers.arxiv_2106_07706.MatrixRandomField
public import Papers.arxiv_2106_07706.SpectralSampling
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Stochastic Elliptic Boundary Value Problem for Linear Elasticity Homogenization

Continuous elastic forms for the parameterized elasticity field `detElasticityMatrix`, Proposition
5(i) equivalence between the nonhomogeneous and homogeneous weak BVPs, uniform Frobenius and
coercivity bounds, Proposition 5(ii) Lax-Milgram unique solvability and index symmetry, a priori
strain-energy bound (`Eq. (70)`), and joint parameter continuity in `(S, ξ)` for Section 5 of
Christian Soize, *Stochastic elliptic operators defined by non-gaussian random fields with uncertain
spectrum* (`arXiv:2106.07706v1`), proved under standard Lean axioms. See
`Papers.arxiv_2106_07706.EllipticBVP` for the strain Hilbert space `ℋ = H¹₀(Ω; ℝ³)`, Voigt
contractions, and deterministic field forms.

## Main declarations

* `Papers.arxiv_2106_07706.elasticBilinear_continuous_and_bdd_detElasticityMatrix`,
  `Papers.arxiv_2106_07706.elasticBilinear_detElasticityMatrix_isSymm`,
  `Papers.arxiv_2106_07706.detElasticBilinearForm`,
  `Papers.arxiv_2106_07706.detElasticLinearForm`,
  `Papers.arxiv_2106_07706.IsWeakNonhomogElasticSolution`,
  `Papers.arxiv_2106_07706.IsWeakHomogElasticSolution`,
  `Papers.arxiv_2106_07706.isWeakHomogElasticSolution_iff_isWeakNonhomogElasticSolution`:
  continuous elastic forms and Proposition 5(i) equivalence between the nonhomogeneous and
  homogeneous weak BVPs.
* `Papers.arxiv_2106_07706.elasticBilinear_frobeniusNorm_detElasticityMatrix_le`,
  `Papers.arxiv_2106_07706.detElasticLinearForm_abs_le`,
  `Papers.arxiv_2106_07706.detElasticBilinearForm_strain_coercive`,
  `Papers.arxiv_2106_07706.detHomogSolution`,
  `Papers.arxiv_2106_07706.detHomogSolution_existsUnique`,
  `Papers.arxiv_2106_07706.detHomogSolution_strainNorm_le`,
  `Papers.arxiv_2106_07706.detHomogSolution_continuousOn`:
  uniform Frobenius/coercivity bounds, Proposition 5(ii) Lax-Milgram unique solution and index
  symmetry, a priori energy bound, and joint parameter continuity in `(S, ξ)`.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 921–1133):
  Sections 5.1, 5.3, and 5.4,
  `\label{proposition:5}`-(i),(ii), `\label{eq:eq70}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in other modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Bornology Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private theorem aestronglyMeasurable_matrix_of_entries {α m n : Type*} [MeasurableSpace α]
    {μ : Measure α} [Finite m] [Finite n] {f : α → Matrix m n ℝ}
    (hf : ∀ i j, AEStronglyMeasurable (fun x ↦ f x i j) μ) : AEStronglyMeasurable f μ :=
  (continuous_matrix fun i j ↦
    (continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      (hf i j).aemeasurable).aestronglyMeasurable

/-! ### 5. Deterministic Elasticity Field Forms and Proposition 5(i) -/

private theorem continuous_gammaTransform_any (α : ℝ) :
    Continuous fun b : ℝ ↦ gammaTransform b α := by
  by_cases hα : 0 < α
  · exact continuous_gammaTransform hα
  · have hzero : (fun b : ℝ ↦ gammaTransform b α) = fun _ ↦ 0 := by
      ext b; rw [gammaTransform_def,
        TauCeti.inverseRegularizedGamma_eq_zero_of_nonpos_left (not_lt.mp hα)]
    rw [hzero]; exact continuous_const

private theorem continuous_gramMatrixField_map (δc : ℝ) :
    Continuous fun g : TauCeti.upperTriangle 6 → ℝ ↦ gramMatrixField δc g := by
  have hL : Continuous fun g : TauCeti.upperTriangle 6 → ℝ ↦ upperFactorMatrix δc g := by
    refine continuous_matrix fun m n ↦ ?_
    by_cases hmn : m ≤ n
    · by_cases heq : m = n
      · subst heq; simp only [upperFactorMatrix_diag]
        exact continuous_const.mul <| Real.continuous_sqrt.comp <| continuous_const.mul <|
          (continuous_gammaTransform_any (alphaShape δc m)).comp (continuous_apply _)
      · simp only [upperFactorMatrix_of_lt δc _ (lt_of_le_of_ne hmn heq)]
        exact continuous_const.mul (continuous_apply _)
    · simp only [upperFactorMatrix_of_gt δc _ (not_le.mp hmn)]; exact continuous_const
  rw [funext (gramMatrixField_def δc)]; exact hL.matrix_transpose.matrix_mul hL

private theorem continuous_elasticityFieldMatrix_map (C₀ : PosDefMatrix6) (ε : ℝ) :
    Continuous fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ elasticityFieldMatrix C₀ ε M := by
  refine continuous_matrix fun i j ↦ ?_; simp only [elasticityFieldMatrix_apply]
  have h1 : Continuous fun M : Matrix (Fin 6) (Fin 6) ℝ ↦
      (upperCholesky C₀)ᵀ * (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + M) * upperCholesky C₀ :=
    (continuous_const.matrix_mul (continuous_const.add continuous_id)).matrix_mul continuous_const
  exact continuous_const.mul (h1.matrix_elem i j)

/-- Spatial continuity, measurability, and uniform Frobenius boundedness of
`x ↦ detElasticityMatrix ... x` on `ℝ³` for all parameters `(S, ξ)`. -/
theorem elasticBilinear_continuous_and_bdd_detElasticityMatrix {νh : ℕ} (C₀ : PosDefMatrix6)
    (ε δc : ℝ) (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    Continuous (detElasticityMatrix C₀ ε δc χ q S ξ) ∧
      (∀ Ω : Opens Space3,
        AEStronglyMeasurable (detElasticityMatrix C₀ ε δc χ q S ξ)
          (volume.restrict (Ω : Set Space3))) ∧
      ∃ M : ℝ, ∀ x : Space3, frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ≤ M := by
  let gMap : Space3 → TauCeti.upperTriangle 6 → ℝ :=
    fun x mn ↦ gaussianSynthesisMap χ q x S (ξ.1 mn) (ξ.2 mn)
  have hg_cont : Continuous gMap := continuous_pi fun mn ↦ by
    have heq : (fun x ↦ gMap x mn) = fun x ↦ ∑ β : SpectralGrid νh,
        √(2 * perturbedSampleWeight χ q S.2 β) * ξ.1 mn β *
          Real.cos (ξ.2 mn β + ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j) := by
      ext x; exact gaussianSynthesisMap_def χ q x S (ξ.1 mn) (ξ.2 mn)
    rw [heq]; fun_prop
  let F : (TauCeti.upperTriangle 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ :=
    fun g ↦ elasticityFieldMatrix C₀ ε (gramMatrixField δc g)
  have hF_cont : Continuous F :=
    (continuous_elasticityFieldMatrix_map C₀ ε).comp (continuous_gramMatrixField_map δc)
  have hdet_eq : detElasticityMatrix C₀ ε δc χ q S ξ = F ∘ gMap := by
    ext x m n; simp [F, gMap, detElasticityMatrix_def, detUnitMatrixField_def]
  have hdet_cont : Continuous (detElasticityMatrix C₀ ε δc χ q S ξ) := by
    rw [hdet_eq]; exact hF_cont.comp hg_cont
  have hdet_meas : ∀ Ω : Opens Space3, AEStronglyMeasurable (detElasticityMatrix C₀ ε δc χ q S ξ)
      (volume.restrict (Ω : Set Space3)) := fun Ω ↦
    aestronglyMeasurable_matrix_of_entries fun i j ↦
      (hdet_cont.matrix_elem i j).aestronglyMeasurable
  let R : TauCeti.upperTriangle 6 → ℝ := fun mn ↦
    ∑ β : SpectralGrid νh, |√(2 * perturbedSampleWeight χ q S.2 β) * ξ.1 mn β|
  have hK : IsCompact (Set.pi Set.univ fun mn ↦ Icc (-R mn) (R mn)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hg_mem : ∀ x : Space3, gMap x ∈ Set.pi Set.univ fun mn ↦ Icc (-R mn) (R mn) :=
    fun x mn _ ↦ by
      rw [mem_Icc, ← abs_le]; change |gaussianSynthesisMap χ q x S (ξ.1 mn) (ξ.2 mn)| ≤ R mn
      rw [gaussianSynthesisMap_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_frobeniusNorm.comp hF_cont).continuousOn
  refine ⟨hdet_cont, hdet_meas, M, fun x ↦ ?_⟩
  have hle : ‖frobeniusNorm (F (gMap x))‖ ≤ M := hM (gMap x) (hg_mem x)
  rw [Real.norm_of_nonneg (frobeniusNorm_nonneg _)] at hle
  simpa only [hdet_eq, Function.comp_apply] using hle

/-- Symmetry `(detElasticityMatrix C₀ ε δc χ q S ξ x).IsSymm` for all parameters and `x ∈ ℝ³`. -/
theorem elasticBilinear_detElasticityMatrix_isSymm {νh : ℕ} (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (x : Space3) :
    (detElasticityMatrix C₀ ε δc χ q S ξ x).IsSymm := by
  rw [detElasticityMatrix_def, elasticityFieldMatrix_def, Matrix.IsSymm, Matrix.transpose_smul]
  congr 1
  have hgram : (detUnitMatrixField δc χ q S ξ x)ᵀ = detUnitMatrixField δc χ q S ξ x := by
    rw [detUnitMatrixField_def, gramMatrixField_def, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, hgram, Matrix.mul_assoc]

/-- Deterministic continuous elastic bilinear form `b(·, ·; S, ξ)`. -/
def detElasticBilinearForm {νh : ℕ} (Ω : Opens Space3) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] ℝ :=
  let h := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
  elasticBilinearFormOfField Ω (detElasticityMatrix C₀ ε δc χ q S ξ)
    (h.2.1 Ω) ⟨h.2.2.choose, fun x _ ↦ h.2.2.choose_spec x⟩

theorem detElasticBilinearForm_def {νh : ℕ} (Ω : Opens Space3) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    detElasticBilinearForm Ω C₀ ε δc χ q S ξ =
      let h := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
      elasticBilinearFormOfField Ω (detElasticityMatrix C₀ ε δc χ q S ξ)
        (h.2.1 Ω) ⟨h.2.2.choose, fun x _ ↦ h.2.2.choose_spec x⟩ := by
  unfold detElasticBilinearForm; rfl

@[simp]
theorem detElasticBilinearForm_apply {νh : ℕ} (Ω : Opens Space3) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v =
      ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ k : Fin 3,
        elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q S ξ x) i j p k *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p k x *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) i j x := by
  have h1 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
    (detElasticBilinearForm_def Ω C₀ ε δc χ q S ξ)) u)) v
  dsimp only at h1
  exact h1.trans (elasticBilinearFormOfField_apply Ω
    (detElasticityMatrix C₀ ε δc χ q S ξ) _ _ u v)

theorem detElasticBilinearForm_symm {νh : ℕ} (Ω : Opens Space3) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v = detElasticBilinearForm Ω C₀ ε δc χ q S ξ v u :=
  elasticBilinearFormOfField_symm Ω _ _ _
    (fun x _ ↦ elasticBilinear_detElasticityMatrix_isSymm C₀ ε δc χ q S ξ x) u v

/-- Deterministic continuous elastic linear form `ℒ^{ℓ r}(·; S, ξ) ∈ ℋ'`. -/
def detElasticLinearForm {νh : ℕ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (C₀ : PosDefMatrix6) (ε δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) :
    StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω) :=
  let h := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
  elasticLinearFormOfField Ω hΩ (detElasticityMatrix C₀ ε δc χ q S ξ)
    (h.2.1 Ω) ⟨h.2.2.choose, fun x _ ↦ h.2.2.choose_spec x⟩ ℓ r

theorem detElasticLinearForm_def {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) :
    detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r =
      let h := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
      elasticLinearFormOfField Ω hΩ (detElasticityMatrix C₀ ε δc χ q S ξ)
        (h.2.1 Ω) ⟨h.2.2.choose, fun x _ ↦ h.2.2.choose_spec x⟩ ℓ r := by
  unfold detElasticLinearForm; rfl

@[simp]
theorem detElasticLinearForm_apply {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3)
    (v : TauCeti.PDE.SobolevH10Vec Ω) :
    detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v =
      -∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3,
        elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q S ξ x) ℓ r i j *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) i j x := by
  have h1 := congrFun (congrArg DFunLike.coe
    (detElasticLinearForm_def Ω hΩ C₀ ε δc χ q S ξ ℓ r)) v
  dsimp only at h1
  exact h1.trans (elasticLinearFormOfField_apply Ω hΩ
    (detElasticityMatrix C₀ ε δc χ q S ξ) _ _ ℓ r v)

theorem detElasticLinearForm_symm {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) :
    detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ r ℓ =
      detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r :=
  elasticLinearFormOfField_symm Ω hΩ _ _ _ ℓ r

/-- Weak formulation of the nonhomogeneous Dirichlet elasticity BVP (`\label{eq:eq50}`–
`\label{eq:eq51}`). -/
def IsWeakNonhomogElasticSolution (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ) (ℓ r : Fin 3)
    (uTilde : TauCeti.PDE.SobolevH1Vec Ω) : Prop :=
  uTilde - affineBoundaryDisp Ω hΩ ℓ r ∈ Set.range TauCeti.PDE.sobolevH10VecInclL ∧
    ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
      ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        elasticityTensorOfMatrix (c x) i j p q *
          TauCeti.PDE.sobolevSymmStrainL uTilde p q x *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) i j x = 0

@[simp]
theorem isWeakNonhomogElasticSolution_iff (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (ℓ r : Fin 3) (uTilde : TauCeti.PDE.SobolevH1Vec Ω) :
    IsWeakNonhomogElasticSolution Ω hΩ c ℓ r uTilde ↔
      uTilde - affineBoundaryDisp Ω hΩ ℓ r ∈ Set.range TauCeti.PDE.sobolevH10VecInclL ∧
        ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
          ∫ x in (Ω : Set Space3), ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            elasticityTensorOfMatrix (c x) i j p q *
              TauCeti.PDE.sobolevSymmStrainL uTilde p q x *
              TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL v) i j x = 0 := by
  unfold IsWeakNonhomogElasticSolution; rfl

/-- Weak formulation of the homogeneous Dirichlet corrector BVP. -/
def IsWeakHomogElasticSolution {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3)
    (u : TauCeti.PDE.SobolevH10Vec Ω) : Prop :=
  ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
    detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v =
      detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v

@[simp]
theorem isWeakHomogElasticSolution_iff {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3)
    (u : TauCeti.PDE.SobolevH10Vec Ω) :
    IsWeakHomogElasticSolution Ω hΩ C₀ ε δc χ q S ξ ℓ r u ↔
      ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
        detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v =
          detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v := by
  unfold IsWeakHomogElasticSolution; rfl

/-- General equivalence between `b_c(u, v) = ℒ_c^{ℓ r}(v)` and the nonhomogeneous weak BVP for
`ũ = u + ũ₀^{ℓ r}` (`\label{eq:eq53}` ↔ `\label{eq:eq63}`). -/
theorem isWeakHomogElasticSolution_iff_nonhomog_field (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (c : Space3 → Matrix (Fin 6) (Fin 6) ℝ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    (hc_bdd : ∃ M : ℝ, ∀ x ∈ (Ω : Set Space3), frobeniusNorm (c x) ≤ M)
    (hc_symm : ∀ x ∈ (Ω : Set Space3), (c x).IsSymm) (ℓ r : Fin 3)
    (u : TauCeti.PDE.SobolevH10Vec Ω) :
    (∀ v : TauCeti.PDE.SobolevH10Vec Ω,
        elasticBilinearFormOfField Ω c hc_meas hc_bdd u v =
          elasticLinearFormOfField Ω hΩ c hc_meas hc_bdd ℓ r v) ↔
      IsWeakNonhomogElasticSolution Ω hΩ c ℓ r
        (TauCeti.PDE.sobolevH10VecInclL u + affineBoundaryDisp Ω hΩ ℓ r) := by
  have hmem : (TauCeti.PDE.sobolevH10VecInclL u + affineBoundaryDisp Ω hΩ ℓ r) -
      affineBoundaryDisp Ω hΩ ℓ r ∈ Set.range TauCeti.PDE.sobolevH10VecInclL :=
    ⟨u, (add_sub_cancel_right _ _).symm⟩
  simp only [isWeakNonhomogElasticSolution_iff, hmem, true_and]
  exact forall_congr' fun v ↦
    elasticBilinearFormOfField_eq_elasticLinearFormOfField_iff
      Ω hΩ c hc_meas hc_bdd hc_symm ℓ r u v

/-- **Proposition 5(i)** (`\label{proposition:5}`-(i), `\label{eq:eq53}` ↔ `\label{eq:eq63}`):
`u ∈ ℋ` solves `b(u, v; S, ξ) = ℒ^{ℓ r}(v; S, ξ)` for all `v ∈ ℋ` iff `ũ = u + ũ₀^{ℓ r}` solves
the nonhomogeneous weak elasticity BVP. -/
theorem isWeakHomogElasticSolution_iff_isWeakNonhomogElasticSolution {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) (ε δc : ℝ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3)
    (u : TauCeti.PDE.SobolevH10Vec Ω) :
    (∀ v : TauCeti.PDE.SobolevH10Vec Ω,
        detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v =
          detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v) ↔
      IsWeakNonhomogElasticSolution Ω hΩ (detElasticityMatrix C₀ ε δc χ q S ξ) ℓ r
        (TauCeti.PDE.sobolevH10VecInclL u + affineBoundaryDisp Ω hΩ ℓ r) :=
  isWeakHomogElasticSolution_iff_nonhomog_field Ω hΩ (detElasticityMatrix C₀ ε δc χ q S ξ) _ _
    (fun x _ ↦ elasticBilinear_detElasticityMatrix_isSymm C₀ ε δc χ q S ξ x) ℓ r u

/-! ### 6. Uniform Bounds, Coercivity, Lax-Milgram Solution (Proposition 5(ii)), and Continuity -/

private theorem perturbedSampleWeight_nonneg {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) :
    0 ≤ perturbedSampleWeight χ q y β := by
  rw [perturbedSampleWeight_def]
  exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem gaussianSynthesisMap_sq_le {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (x : Space3) (S : SpectrumParam νh)
    (hamp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (z φ : SpectralGrid νh → ℝ) :
    gaussianSynthesisMap χ q x S z φ ^ 2 ≤ 2 * ∑ β : SpectralGrid νh, z β ^ 2 := by
  rw [gaussianSynthesisMap_def]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun β : SpectralGrid νh ↦ √(2 * perturbedSampleWeight χ q S.2 β))
    (fun β : SpectralGrid νh ↦
      z β * Real.cos (φ β + ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j))
  have hsum_eq : (∑ β : SpectralGrid νh, √(2 * perturbedSampleWeight χ q S.2 β) * z β *
        Real.cos (φ β + ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j)) =
      ∑ β : SpectralGrid νh, √(2 * perturbedSampleWeight χ q S.2 β) *
        (z β * Real.cos (φ β + ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hw : (∑ β : SpectralGrid νh, √(2 * perturbedSampleWeight χ q S.2 β) ^ 2) = 2 := by
    calc ∑ β : SpectralGrid νh, √(2 * perturbedSampleWeight χ q S.2 β) ^ 2
        = ∑ β : SpectralGrid νh, 2 * perturbedSampleWeight χ q S.2 β :=
          Finset.sum_congr rfl fun β _ ↦
            Real.sq_sqrt (mul_nonneg zero_le_two (perturbedSampleWeight_nonneg χ q S.2 β))
      _ = 2 * ∑ β : SpectralGrid νh, perturbedSampleWeight χ q S.2 β := (Finset.mul_sum _ _ _).symm
      _ = 2 := by
          simp_rw [perturbedSampleWeight_def]
          rw [← Finset.sum_mul, mul_inv_cancel₀ hamp.ne', mul_one]
  have hz : (∑ β : SpectralGrid νh, (z β * Real.cos (φ β +
        ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j)) ^ 2) ≤
      ∑ β : SpectralGrid νh, z β ^ 2 :=
    Finset.sum_le_sum fun β _ ↦ by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
  rw [hsum_eq]; exact h1.trans (by rw [hw]; exact mul_le_mul_of_nonneg_left hz zero_le_two)

/-- Uniform Frobenius bound `‖[c₀(x; S, ξ)]‖_F ≤ γ_C(ξ)` independent of `x` and `S`. -/
theorem elasticBilinear_frobeniusNorm_detUnitMatrixField_le {νh : ℕ} {δc : ℝ}
    (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hamp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (ξ : XiCoord νh) (x : Space3) :
    frobeniusNorm (detUnitMatrixField δc χ q S ξ x) ≤ detGammaBoundC δc ξ := by
  let g : TauCeti.upperTriangle 6 → ℝ := fun mn ↦ gaussianSynthesisMap χ q x S (ξ.1 mn) (ξ.2 mn)
  let L : Matrix (Fin 6) (Fin 6) ℝ := upperFactorMatrix δc g
  have hmul : frobeniusNorm (detUnitMatrixField δc χ q S ξ x) ≤ frobeniusNorm L ^ 2 := by
    rw [detUnitMatrixField_def, gramMatrixField_def, sq]
    simpa only [frobeniusNorm_transpose] using frobeniusNorm_mul_le Lᵀ L
  refine hmul.trans ?_; rw [frobeniusNorm_sq, detGammaBoundC_def]
  have hdiag : ∀ m : Fin 6, L m m ^ 2 ≤ sigmaC δc ^ 2 * (4 * alphaShape δc m +
      4 * ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2) := fun m ↦ by
    have hα : 3 < alphaShape δc m := three_lt_alphaShape hδ₀ hδ₁ m
    have hgp : 0 ≤ 2 * gammaTransform (g ⟨(m, m), le_rfl⟩) (alphaShape δc m) :=
      mul_nonneg zero_le_two (gammaTransform_pos (zero_lt_three.trans hα) _).le
    have hLmm : L m m ^ 2 =
        sigmaC δc ^ 2 * (2 * gammaTransform (g ⟨(m, m), le_rfl⟩) (alphaShape δc m)) := by
      simp only [L, upperFactorMatrix_diag, mul_pow, Real.sq_sqrt hgp]
    rw [hLmm]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith [gammaTransform_le_two_mul_add_sq hα (g ⟨(m, m), le_rfl⟩),
      gaussianSynthesisMap_sq_le χ q x S hamp (ξ.1 ⟨(m, m), le_rfl⟩) (ξ.2 ⟨(m, m), le_rfl⟩)]
  have hsum_split : (∑ m : Fin 6, ∑ n : Fin 6, L m n ^ 2) = (∑ m : Fin 6, L m m ^ 2) +
      ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
        sigmaC δc ^ 2 * g mn ^ 2 := by
    have h1 : ∀ m : Fin 6, (∑ n : Fin 6, L m n ^ 2) =
        L m m ^ 2 + ∑ n ∈ Finset.univ.filter (fun n : Fin 6 ↦ m < n), L m n ^ 2 := fun m ↦ by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin 6 ↦ m ≤ n)
        (fun n ↦ L m n ^ 2)).symm
      have hgt0 : (∑ n ∈ Finset.univ.filter (fun n : Fin 6 ↦ ¬ m ≤ n), L m n ^ 2) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          simp [L, upperFactorMatrix_of_gt δc g (not_le.mp (Finset.mem_filter.mp hn).2)]
      have hle_eq : Finset.univ.filter (fun n : Fin 6 ↦ m ≤ n) =
          insert m (Finset.univ.filter (fun n : Fin 6 ↦ m < n)) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
          fun h ↦ h.elim (fun he ↦ he ▸ le_rfl) le_of_lt⟩
      rw [hpart, hgt0, add_zero, hle_eq, Finset.sum_insert (by simp)]
    simp_rw [h1]; rw [Finset.sum_add_distrib]; congr 1
    have hprod : (∑ m : Fin 6, ∑ n ∈ Finset.univ.filter (fun n : Fin 6 ↦ m < n), L m n ^ 2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2), L p.1 p.2 ^ 2 := by
      have h_ite : (∑ m : Fin 6, ∑ n ∈ Finset.univ.filter (fun n : Fin 6 ↦ m < n), L m n ^ 2) =
          ∑ m : Fin 6, ∑ n : Fin 6, if m < n then L m n ^ 2 else 0 :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_filter _ _
      rw [h_ite, ← Fintype.sum_prod_type
        (fun p : Fin 6 × Fin 6 ↦ if p.1 < p.2 then L p.1 p.2 ^ 2 else 0), ← Finset.sum_filter]
    rw [hprod]
    refine Finset.sum_bij (fun p hp ↦ ⟨p, le_of_lt (Finset.mem_filter.mp hp).2⟩)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ij hij ↦ ⟨ij.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩,
        Subtype.ext rfl⟩)
      (fun p hp ↦ by
        simp only [L, upperFactorMatrix_of_lt δc g (Finset.mem_filter.mp hp).2, mul_pow])
  rw [hsum_split]
  have h1 : (∑ m : Fin 6, L m m ^ 2) ≤ sigmaC δc ^ 2 * (4 * ∑ m : Fin 6, alphaShape δc m +
      4 * ∑ m : Fin 6, ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2) := by
    calc ∑ m : Fin 6, L m m ^ 2
        ≤ ∑ m : Fin 6, sigmaC δc ^ 2 * (4 * alphaShape δc m +
            4 * ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ hdiag m
      _ = sigmaC δc ^ 2 * ∑ m : Fin 6, (4 * alphaShape δc m +
            4 * ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : (∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
        sigmaC δc ^ 2 * g mn ^ 2) ≤
      sigmaC δc ^ 2 * (2 * ∑ mn ∈ Finset.univ.filter
        (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
        ∑ β : SpectralGrid νh, (ξ.1 mn β) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun mn _ ↦ ?_
    have hgsq : g mn ^ 2 ≤ 2 * ∑ β : SpectralGrid νh, (ξ.1 mn β) ^ 2 :=
      gaussianSynthesisMap_sq_le χ q x S hamp (ξ.1 mn) (ξ.2 mn)
    have hle := mul_le_mul_of_nonneg_left hgsq (sq_nonneg (sigmaC δc))
    linarith
  linarith

/-- Uniform Frobenius bound `‖[c(x; S, ξ)]‖_F ≤ γ_ℂ(ξ)` independent of `x` and `S`. -/
theorem elasticBilinear_frobeniusNorm_detElasticityMatrix_le {νh : ℕ} (C₀ : PosDefMatrix6)
    {ε δc : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hamp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (ξ : XiCoord νh) (x : Space3) :
    frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ≤ detGammaBoundElasticity C₀ ε δc ξ := by
  have hsmul : ∀ (a : ℝ) (A : Matrix (Fin 6) (Fin 6) ℝ), 0 ≤ a →
      frobeniusNorm (a • A) = a * frobeniusNorm A := fun a A ha ↦ by
    have hsq : frobeniusNorm (a • A) ^ 2 = (a * frobeniusNorm A) ^ 2 := by
      rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply, mul_pow]
    exact le_antisymm (le_of_sq_le_sq hsq.le (mul_nonneg ha (frobeniusNorm_nonneg A)))
      (le_of_sq_le_sq hsq.ge (frobeniusNorm_nonneg _))
  have htri : ∀ (A B : Matrix (Fin 6) (Fin 6) ℝ),
      frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := fun A B ↦ by
    refine le_of_sq_le_sq ?_ (add_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))
    rw [frobeniusNorm_sq, add_sq, frobeniusNorm_sq, frobeniusNorm_sq]
    have hcs : ∑ i : Fin 6, ∑ j : Fin 6, A i j * B i j ≤ frobeniusNorm A * frobeniusNorm B := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))
      rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq,
        ← Fintype.sum_prod_type (fun p : Fin 6 × Fin 6 ↦ A p.1 p.2 * B p.1 p.2),
        ← Fintype.sum_prod_type (fun p : Fin 6 × Fin 6 ↦ A p.1 p.2 ^ 2),
        ← Fintype.sum_prod_type (fun p : Fin 6 × Fin 6 ↦ B p.1 p.2 ^ 2)]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin 6 × Fin 6 ↦ A p.1 p.2) (fun p : Fin 6 × Fin 6 ↦ B p.1 p.2)
    have hexp : (∑ i : Fin 6, ∑ j : Fin 6, (A + B) i j ^ 2) =
        (∑ i : Fin 6, ∑ j : Fin 6, A i j ^ 2) + 2 * (∑ i : Fin 6, ∑ j : Fin 6, A i j * B i j) +
          ∑ i : Fin 6, ∑ j : Fin 6, B i j ^ 2 := by
      have hrow : ∀ i : Fin 6, (∑ j : Fin 6, (A i j + B i j) ^ 2) =
          (∑ j : Fin 6, A i j ^ 2) + 2 * (∑ j : Fin 6, A i j * B i j) + ∑ j : Fin 6, B i j ^ 2 :=
        fun i ↦ by
          simp_rw [add_sq, Finset.sum_add_distrib]
          have : (∑ j : Fin 6, 2 * A i j * B i j) = 2 * ∑ j : Fin 6, A i j * B i j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this]
      calc (∑ i : Fin 6, ∑ j : Fin 6, (A + B) i j ^ 2)
          = ∑ i : Fin 6, ((∑ j : Fin 6, A i j ^ 2) + 2 * (∑ j : Fin 6, A i j * B i j) +
              ∑ j : Fin 6, B i j ^ 2) := Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]; linarith
  have hone : frobeniusNorm (1 : Matrix (Fin 6) (Fin 6) ℝ) = √6 := by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq]; congr 1; simp [Matrix.one_apply]
  have hC := elasticBilinear_frobeniusNorm_detUnitMatrixField_le hδ₀ hδ₁ χ q S hamp ξ x
  rw [detElasticityMatrix_def, elasticityFieldMatrix_def, detGammaBoundElasticity_def,
    hsmul _ _ (by positivity)]
  let M₀ : Matrix (Fin 6) (Fin 6) ℝ :=
    ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + detUnitMatrixField δc χ q S ξ x
  have h1 : frobeniusNorm ((upperCholesky C₀)ᵀ * M₀ * upperCholesky C₀) ≤
      frobeniusNorm (upperCholesky C₀) * frobeniusNorm M₀ * frobeniusNorm (upperCholesky C₀) := by
    refine (frobeniusNorm_mul_le ((upperCholesky C₀)ᵀ * M₀) (upperCholesky C₀)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (frobeniusNorm_nonneg _)
    simpa only [frobeniusNorm_transpose] using frobeniusNorm_mul_le (upperCholesky C₀)ᵀ M₀
  have h2 : frobeniusNorm M₀ ≤ ε * √6 + detGammaBoundC δc ξ :=
    (htri _ _).trans (by rw [hsmul ε _ hε.le, hone]; linarith)
  have h3 : frobeniusNorm (upperCholesky C₀) * frobeniusNorm M₀ * frobeniusNorm (upperCholesky C₀) ≤
      ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * (ε * √6 + detGammaBoundC δc ξ) := by
    calc frobeniusNorm (upperCholesky C₀) * frobeniusNorm M₀ * frobeniusNorm (upperCholesky C₀)
        = frobeniusNorm (upperCholesky C₀) ^ 2 * frobeniusNorm M₀ := by ring
      _ ≤ ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * (ε * √6 + detGammaBoundC δc ξ) := by
          rw [(frobeniusNorm_upperCholesky_sq C₀).1]
          exact mul_le_mul_of_nonneg_left h2 (trace_pos_of_posDefMatrix6 C₀).le
  calc (1 / (1 + ε)) * frobeniusNorm ((upperCholesky C₀)ᵀ * M₀ * upperCholesky C₀)
      ≤ (1 / (1 + ε)) * (((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace *
          (ε * √6 + detGammaBoundC δc ξ)) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
    _ = ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * (1 + ε)⁻¹ *
          (ε * √6 + detGammaBoundC δc ξ) := by ring

private theorem detGammaBoundElasticity_nonneg {νh : ℕ} (C₀ : PosDefMatrix6) {ε δc : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (ξ : XiCoord νh) :
    0 ≤ detGammaBoundElasticity C₀ ε δc ξ := by
  rw [detGammaBoundElasticity_def, detGammaBoundC_def]
  have htr : 0 < ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace := trace_pos_of_posDefMatrix6 C₀
  have hα : 0 ≤ ∑ m : Fin 6, alphaShape δc m :=
    Finset.sum_nonneg fun m _ ↦ (zero_lt_three.trans (three_lt_alphaShape hδ₀ hδ₁ m)).le
  have h1 : 0 ≤ ∑ m : Fin 6, ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
      ∑ β : SpectralGrid νh, (ξ.1 mn β) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Uniform strain-norm bound on `ℒ^{ℓ r}`:
`|ℒ^{ℓ r}(v; S, ξ)| ≤ √2 |Ω|^{1/2} γ_ℂ(ξ) ‖v‖_ℋ`. -/
theorem detElasticLinearForm_abs_le {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε δc : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hamp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (ξ : XiCoord νh) (ℓ r : Fin 3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    |detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v| ≤
      √2 * √((volume (Ω : Set Space3)).toReal) * detGammaBoundElasticity C₀ ε δc ξ *
        strainNorm Ω v :=
  elasticLinearFormOfField_abs_le Ω hΩ _ _ _
    (detGammaBoundElasticity_nonneg C₀ hε hδ₀ hδ₁ ξ)
    (fun x _ ↦ elasticBilinear_frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hamp ξ x)
    ℓ r v

/-- Uniform strain-norm bound on `b`: `|b(u, v; S, ξ)| ≤ 2 γ_ℂ(ξ) ‖u‖_ℋ ‖v‖_ℋ`. -/
theorem detElasticBilinearForm_abs_le {νh : ℕ} (Ω : Opens Space3) (C₀ : PosDefMatrix6)
    {ε δc : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hamp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (ξ : XiCoord νh) (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    |detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v| ≤
      2 * detGammaBoundElasticity C₀ ε δc ξ * strainNorm Ω u * strainNorm Ω v :=
  elasticBilinearFormOfField_abs_le Ω _ _ _
    (detGammaBoundElasticity_nonneg C₀ hε hδ₀ hδ₁ ξ)
    (fun x _ ↦ elasticBilinear_frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hamp ξ x)
    u v

/-- Uniform strain-norm coercivity: `c̲_ε ‖v‖_ℋ² ≤ b(v, v; S, ξ)`. -/
theorem detElasticBilinearForm_strain_coercive {νh : ℕ} (Ω : Opens Space3) (C₀ : PosDefMatrix6)
    {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    coercivityConst c₀ ε * strainNorm Ω v ^ 2 ≤ detElasticBilinearForm Ω C₀ ε δc χ q S ξ v v := by
  have hray : ∀ x ∈ (Ω : Set Space3), ∀ ω : VoigtVec,
      coercivityConst c₀ ε * ‖ω‖ ^ 2 ≤
        ⟪(detElasticityMatrix C₀ ε δc χ q S ξ x).toEuclideanLin ω, ω⟫_ℝ := fun x _ ω ↦ by
    have hpos : (detUnitMatrixField δc χ q S ξ x).PosDef := by
      rw [detUnitMatrixField_def]; exact (posDef_gramMatrixField hδ₀ hδ₁ _).2.2
    have h1 := rayleigh_lower_bound_elasticityFieldMatrix C₀ hε hpos ω
    rw [← detElasticityMatrix_def] at h1
    calc coercivityConst c₀ ε * ‖ω‖ ^ 2
        = (ε / (1 + ε)) * (c₀ * ‖ω‖ ^ 2) := by rw [coercivityConst_apply]; ring
      _ ≤ (ε / (1 + ε)) * ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hC₀ ω) (by positivity)
      _ ≤ ⟪(detElasticityMatrix C₀ ε δc χ q S ξ x).toEuclideanLin ω, ω⟫_ℝ := h1
  have h := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
    (detElasticBilinearForm_def Ω C₀ ε δc χ q S ξ)) v)) v
  dsimp only at h
  rw [h]
  exact elasticBilinearFormOfField_strain_coercive Ω _ _ _
    (by rw [coercivityConst_apply]; exact div_nonneg (mul_nonneg hc₀.le hε.le) (by positivity))
    hray v

/-- Coercivity `IsCoercive (detElasticBilinearForm Ω C₀ ε δc χ q S ξ)` on `H¹₀(Ω; ℝ³)` for bounded
`Ω ⊆ ℝ³`, `0 < ε`, and `δ_c ∈ (0, √(7 / 11))` (for all `(S, ξ)`). -/
theorem detElasticBilinearForm_isCoercive {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε δc : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) :
    IsCoercive (detElasticBilinearForm Ω C₀ ε δc χ q S ξ) := by
  obtain ⟨c₀, hc₀, hC₀⟩ := exists_rayleigh_lower_bound_posDefMatrix6 C₀
  obtain ⟨CK, hCK, hKorn⟩ := strainNorm_korn_poincare_coercive Ω hΩ
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  refine ⟨coercivityConst c₀ ε * CK, mul_pos hcε hCK, fun v ↦ ?_⟩
  calc coercivityConst c₀ ε * CK * ‖v‖ * ‖v‖
      = coercivityConst c₀ ε * (CK * ‖v‖ ^ 2) := by ring
    _ ≤ coercivityConst c₀ ε * strainNorm Ω v ^ 2 := mul_le_mul_of_nonneg_left (hKorn v) hcε.le
    _ ≤ detElasticBilinearForm Ω C₀ ε δc χ q S ξ v v :=
        detElasticBilinearForm_strain_coercive Ω C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S ξ v

/-- Unique Lax-Milgram weak solution `u^{ℓ r}(·; S, ξ) ∈ ℋ = H¹₀(Ω; ℝ³)`
(`\label{proposition:5}`-(ii)). -/
def detHomogSolution {νh : ℕ} (Ω : Opens Space3) (hΩ : Bornology.IsBounded (Ω : Set Space3))
    (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε) {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11))
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) :
    TauCeti.PDE.SobolevH10Vec Ω :=
  (detElasticBilinearForm_isCoercive Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).solutionOfFunctional
    (detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r)

/-- Variational equation `b(u^{ℓ r}, v; S, ξ) = ℒ^{ℓ r}(v; S, ξ)`. -/
theorem detHomogSolution_spec {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    detElasticBilinearForm Ω C₀ ε δc χ q S ξ
        (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) v =
      detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v :=
  (detElasticBilinearForm_isCoercive Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).apply_solutionOfFunctional_eq
    (detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r) v

/-- Uniqueness of the solution to `\label{eq:eq63}`. -/
theorem detHomogSolution_unique {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) {u : TauCeti.PDE.SobolevH10Vec Ω}
    (hu : ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
      detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v =
        detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v) :
    u = detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r :=
  (detElasticBilinearForm_isCoercive Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).eq_solutionOfFunctional hu

/-- **Proposition 5(ii)** (`\label{proposition:5}`-(ii)): unique solvability of
`\label{eq:eq63}`. -/
theorem detHomogSolution_existsUnique {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) :
    ∃! u : TauCeti.PDE.SobolevH10Vec Ω,
      ∀ v : TauCeti.PDE.SobolevH10Vec Ω,
        detElasticBilinearForm Ω C₀ ε δc χ q S ξ u v =
          detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r v :=
  (detElasticBilinearForm_isCoercive Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).existsUnique_forall_eq
    (detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ ℓ r)

/-- Index symmetry `u^{r ℓ}(·; S, ξ) = u^{ℓ r}(·; S, ξ)` (`\label{proposition:5}`-(ii)). -/
theorem detHomogSolution_symm {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (ℓ r : Fin 3) :
    detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ r ℓ =
      detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r :=
  detHomogSolution_unique Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r fun v ↦
    (detHomogSolution_spec Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ r ℓ v).trans
      (congrArg (fun f : StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω) ↦ f v)
        (detElasticLinearForm_symm Ω hΩ C₀ ε δc χ q S ξ ℓ r))

/-- A priori strain-energy bound:
`‖u^{ℓ r}(·; S, ξ)‖_ℋ ≤ (√2 |Ω|^{1/2} / c̲_ε) γ_ℂ(ξ)`. -/
theorem detHomogSolution_strainNorm_le {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (hamp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (ξ : XiCoord νh) (ℓ r : Fin 3) :
    strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r) ≤
      (√2 * √((volume (Ω : Set Space3)).toReal) / coercivityConst c₀ ε) *
        detGammaBoundElasticity C₀ ε δc ξ := by
  let u := detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  have hγ := detGammaBoundElasticity_nonneg C₀ hε hδ₀ hδ₁ ξ
  by_cases hu0 : strainNorm Ω u = 0
  · change strainNorm Ω u ≤ _; rw [hu0]; positivity
  · have hu_pos : 0 < strainNorm Ω u := lt_of_le_of_ne (strainNorm_nonneg Ω u) (Ne.symm hu0)
    have hcoer := detElasticBilinearForm_strain_coercive Ω C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S ξ u
    rw [detHomogSolution_spec] at hcoer
    have hlin := (le_abs_self _).trans
      (detElasticLinearForm_abs_le Ω hΩ C₀ hε hδ₀ hδ₁ χ q S hamp ξ ℓ r u)
    have h1 := le_of_mul_le_mul_right (by nlinarith [hcoer, hlin] :
      coercivityConst c₀ ε * strainNorm Ω u * strainNorm Ω u ≤
        (√2 * √((volume (Ω : Set Space3)).toReal) * detGammaBoundElasticity C₀ ε δc ξ) *
          strainNorm Ω u) hu_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hcε]; linarith

private theorem detHomogSolution_diff_strainNorm_le {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S₁ S₂ : SpectrumParam νh) (ξ₁ ξ₂ : XiCoord νh) (ℓ r : Fin 3) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S₁ ξ₁ x -
        detElasticityMatrix C₀ ε δc χ q S₂ ξ₂ x) ≤ M) :
    coercivityConst c₀ ε *
        strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S₁ ξ₁ ℓ r -
          detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S₂ ξ₂ ℓ r) ≤
      (√2 * √((volume (Ω : Set Space3)).toReal) +
        2 * strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S₂ ξ₂ ℓ r)) * M := by
  have hc₁ := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S₁ ξ₁
  have hc₂ := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S₂ ξ₂
  have hdm : AEStronglyMeasurable
      (fun x ↦ detElasticityMatrix C₀ ε δc χ q S₁ ξ₁ x -
        detElasticityMatrix C₀ ε δc χ q S₂ ξ₂ x) (volume.restrict (Ω : Set Space3)) :=
    aestronglyMeasurable_matrix_of_entries fun i j ↦
      ((hc₁.1.matrix_elem i j).sub (hc₂.1.matrix_elem i j)).aestronglyMeasurable
  exact elasticFormOfField_diff_strainNorm_le Ω hΩ
    (hc₁.2.1 Ω) ⟨hc₁.2.2.choose, fun x _ ↦ hc₁.2.2.choose_spec x⟩
    (hc₂.2.1 Ω) ⟨hc₂.2.2.choose, fun x _ ↦ hc₂.2.2.choose_spec x⟩
    hdm hM0 hM
    (fun v ↦ detElasticBilinearForm_strain_coercive Ω C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S₁ ξ₁ v)
    ℓ r
    (fun v ↦ detHomogSolution_spec Ω hΩ C₀ hε hδ₀ hδ₁ χ q S₁ ξ₁ ℓ r v)
    (fun v ↦ detHomogSolution_spec Ω hΩ C₀ hε hδ₀ hδ₁ χ q S₂ ξ₂ ℓ r v)

/-- Joint continuity of `(S, ξ) ↦ detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ ℓ r` on `U ×ˢ univ`
for any spectrum subset `U` where `S.1 j ≠ 0`, `∑ a_β([y])² > 0`, and each `q βh` is continuous
on `U`. -/
theorem detHomogSolution_continuousOn {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε : ℝ} (hε : 0 < ε)
    {δc : ℝ} (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    {U : Set (SpectrumParam νh)}
    (hU_w : ∀ S ∈ U, ∀ j : Fin 3, S.1 j ≠ 0)
    (hU_amp : ∀ S ∈ U, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    (hq : ∀ βh : HalfSpectralGrid νh, ContinuousOn (fun S : SpectrumParam νh ↦ q βh S.2) U)
    (ℓ r : Fin 3) :
    ContinuousOn (fun p : SpectrumParam νh × XiCoord νh ↦
        detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 ℓ r)
      (U ×ˢ Set.univ) := by
  let Pset : Set (SpectrumParam νh × XiCoord νh) := U ×ˢ Set.univ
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
  have hdet_joint : ContinuousOn (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
        detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2) (Pset ×ˢ Set.univ) := by
    let F : (TauCeti.upperTriangle 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ :=
      fun g ↦ elasticityFieldMatrix C₀ ε (gramMatrixField δc g)
    have hF_cont : Continuous F :=
      (continuous_elasticityFieldMatrix_map C₀ ε).comp (continuous_gramMatrixField_map δc)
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
    have hcomp : (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
          detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2) =
        F ∘ fun z mn ↦ gaussianSynthesisMap χ q z.2 z.1.1 (z.1.2.1 mn) (z.1.2.2 mn) := by
      ext z m n; simp [F, detElasticityMatrix_def, detUnitMatrixField_def]
    rw [hcomp]; exact hF_cont.comp_continuousOn hg_joint
  obtain ⟨c₀, hc₀, hC₀⟩ := exists_rayleigh_lower_bound_posDefMatrix6 C₀
  obtain ⟨CK, hCK, hKorn⟩ := strainNorm_korn_poincare_coercive Ω hΩ
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  have hK : IsCompact (closure (Ω : Set Space3)) := hΩ.isCompact_closure
  intro p₀ hp₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro η hη
  let A : ℝ := √2 * √((volume (Ω : Set Space3)).toReal) +
    2 * strainNorm Ω (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p₀.1 p₀.2 ℓ r)
  have hA0 : 0 ≤ A := add_nonneg (by positivity) (mul_nonneg zero_le_two (strainNorm_nonneg _ _))
  let δ : ℝ := (coercivityConst c₀ ε * √CK * η) / (2 * (A + 1))
  have hδ : 0 < δ := by positivity
  let N : Set ((SpectrumParam νh × XiCoord νh) × Space3) :=
    {z | frobeniusNorm (detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2 -
      detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 z.2) < δ}
  have hN_mem : N ∈ 𝓝ˢ[Pset ×ˢ closure (Ω : Set Space3)] ({p₀} ×ˢ closure (Ω : Set Space3)) := by
    rw [mem_nhdsSetWithin_iff_forall]
    rintro ⟨p, x⟩ ⟨hp_eq, hx⟩
    rw [Set.mem_singleton_iff] at hp_eq; dsimp only at hp_eq; subst p
    have hcont_at : ContinuousWithinAt
        (fun z : (SpectrumParam νh × XiCoord νh) × Space3 ↦
          frobeniusNorm (detElasticityMatrix C₀ ε δc χ q z.1.1 z.1.2 z.2 -
            detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 z.2))
        (Pset ×ˢ Set.univ) (p₀, x) := by
      have h1 := hdet_joint (p₀, x) ⟨hp₀, trivial⟩
      have h2 :=
        ((elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2).1.comp
        continuous_snd).continuousWithinAt (s := Pset ×ˢ Set.univ) (x := (p₀, x))
      exact continuous_frobeniusNorm.continuousAt.comp_continuousWithinAt (h1.sub h2)
    have hval0 : frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 x) = 0 := by
      rw [sub_self, frobeniusNorm_def, frobeniusInner_apply]; simp
    have hpre : N ∈ 𝓝[Pset ×ˢ Set.univ] (p₀, x) :=
      hcont_at (Iio_mem_nhds (by dsimp only; rw [hval0]; exact hδ))
    exact nhdsWithin_mono (p₀, x) (Set.prod_mono_right (Set.subset_univ _)) hpre
  obtain ⟨V, hV, hVN⟩ := generalized_tube_lemma_left isCompact_singleton hK hN_mem
  rw [nhdsSetWithin_singleton] at hV
  filter_upwards [hV] with p hp
  have hM : ∀ y ∈ (Ω : Set Space3),
      frobeniusNorm (detElasticityMatrix C₀ ε δc χ q p.1 p.2 y -
        detElasticityMatrix C₀ ε δc χ q p₀.1 p₀.2 y) ≤ δ := fun y hy ↦
    (hVN (Set.mk_mem_prod hp (subset_closure hy))).le
  have hdiff := detHomogSolution_diff_strainNorm_le Ω hΩ C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q
    p.1 p₀.1 p.2 p₀.2 ℓ r hδ.le hM
  let w := detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p.1 p.2 ℓ r -
    detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q p₀.1 p₀.2 ℓ r
  have hnorm_le : √CK * ‖w‖ ≤ strainNorm Ω w := by
    refine le_of_sq_le_sq ?_ (strainNorm_nonneg Ω w)
    rw [mul_pow, Real.sq_sqrt hCK.le]; exact hKorn w
  have h1 : coercivityConst c₀ ε * √CK * ‖w‖ ≤ A * δ := by
    calc coercivityConst c₀ ε * √CK * ‖w‖
        = coercivityConst c₀ ε * (√CK * ‖w‖) := by ring
      _ ≤ coercivityConst c₀ ε * strainNorm Ω w := mul_le_mul_of_nonneg_left hnorm_le hcε.le
      _ ≤ A * δ := hdiff
  have h2 : A * δ < coercivityConst c₀ ε * √CK * η := by
    have hA_lt : A < 2 * (A + 1) := by linarith
    calc A * δ = (A / (2 * (A + 1))) * (coercivityConst c₀ ε * √CK * η) := by dsimp [δ]; ring
      _ < 1 * (coercivityConst c₀ ε * √CK * η) :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hA_lt) (by positivity)
      _ = coercivityConst c₀ ε * √CK * η := one_mul _
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) (by positivity)

end Papers.arxiv_2106_07706

end
