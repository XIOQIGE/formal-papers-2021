module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Menon, Xiaoyu Song, "A stabilized
   computational nonlocal poromechanics model for dynamic analysis of saturated porous media",
   arXiv:2103.12259v1, https://arxiv.org/abs/2103.12259. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2103_12259.StabilizationParameters

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correspondence Constitutive Laws: Isotropic Elasticity and Modified Cam-Clay

Formalizes in Lean under standard Lean axioms Section 4.1 ("Correspondence material models") of
Shashank Menon and Xiaoyu Song, *A stabilized computational nonlocal poromechanics model for
dynamic analysis of saturated porous media* (`arXiv:2103.12259v1`), over `Matrix (Fin 3) (Fin 3) ℝ`
and `Elasticity.FourthOrderTensor (Fin 3)`:

- Isotropic linear elastic stiffness tensor `isotropicElasticTensor` (identified with
  `Elasticity.isotropicElasticity`), effective stress `elasticEffectiveStress` (symmetry,
  linearity, spherical-deviatoric decomposition, trace and deviatoric laws, orthogonal
  equivariance, and strict positive definiteness).
- Additive strain decomposition (`totalStrainDecomp`, `elasticStrainPart`,
  `elastoplasticEffectiveStress`), Modified Cam-Clay invariants and yield function
  (`effectiveMeanStress`, `equivShearStress`, `camClayYield`, `camClayYieldTensor`), convexity of
  the Cam-Clay elastic domain (`convex_camClayElasticDomain`), exact exponential ODE solution for
  preconsolidation hardening (`preconsolidationRate`, `preconsolidationEvolution`,
  `hasDerivAt_preconsolidationEvolution`), exact Fréchet derivative of the tensor yield function
  (`camClayFlowGradient`, `frobeniusInnerCLM`, `hasFDerivAt_camClayYieldTensor`), associative
  plastic flow and KKT complementarity (`camClayPlasticStrainRate`,
  `isKuhnTuckerPlastic_camClay_returnMap`), and the critical-state / dilative / compactive regimes
  (`camClay_criticalState_regime`, `camClay_overconsolidated_dilative_regime`,
  `camClay_wet_compactive_regime`).

## Main declarations

- **Linear elastic correspondence**: `isotropicElasticTensor`,
  `isotropicElasticTensor_eq_isotropicElasticity`, `elasticEffectiveStress`,
  `isSymm_elasticEffectiveStress`, `elasticEffectiveStress_of_isSymm`,
  `trace_elasticEffectiveStress`, `deviatoric_elasticEffectiveStress`,
  `frobenius_inner_elasticEffectiveStress_pos`.
- **Modified Cam-Clay elastoplasticity**: `totalStrainDecomp`, `elasticStrainPart`,
  `elastoplasticEffectiveStress`, `effectiveMeanStress`, `equivShearStress`,
  `equivShearStress_sq_of_isSymm`, `equivShearStress_conj_orthogonal`,
  `equivShearStress_add_smul_one`, `camClayYield`, `camClayYieldTensor`,
  `camClayYieldTensor_eq_camClayYield`, `convex_camClayElasticDomain`, `preconsolidationRate`,
  `preconsolidationEvolution`, `hasDerivAt_preconsolidationEvolution`, `camClayFlowGradient`,
  `frobeniusInnerCLM`, `hasFDerivAt_camClayYieldTensor`,
  `hasDerivAt_camClayYieldTensor_add_smul`, `camClayPlasticStrainRate`,
  `trace_camClayPlasticStrainRate`, `camClay_criticalState_regime`,
  `camClay_overconsolidated_dilative_regime`, `camClay_wet_compactive_regime`.

## Source correspondence

- Section 4.1 (`\label{elastic-model}`, lines 696–706): `isotropicElasticTensor`,
  `isotropicElasticTensor_eq_isotropicElasticity`, `elasticEffectiveStress`.
- Section 4.1 (`\label{strain_decomposition}`, lines 707–725): `totalStrainDecomp`,
  `elasticStrainPart`, `elastoplasticEffectiveStress`, `effectiveMeanStress`, `equivShearStress`,
  `camClayYield`, `camClayYieldTensor`, `preconsolidationRate`, `preconsolidationEvolution`,
  `camClayFlowGradient`, `camClayPlasticStrainRate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma trace_one_fin_three : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp

private lemma frobenius_inner_one_left_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma matrix_norm_sq_convex_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (u v : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hdiff :
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    have hns : ∀ (r : ℝ) (w : Matrix (Fin 3) (Fin 3) ℝ), ‖r • w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 :=
      fun r w ↦ by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
        ring
    have his : ⟪a • u, b • v⟫_ℝ = a * b * ⟪u, v⟫_ℝ := by
      rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
    rw [hns a u, hns b v, his]
    have h1 : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 = (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) := by
      rw [hab, one_mul]
    rw [h1]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]

private lemma real_sq_convex_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (r s : ℝ) : (a * r + b * s) ^ 2 ≤ a * r ^ 2 + b * s ^ 2 := by
  have hdiff : a * r ^ 2 + b * s ^ 2 - (a * r + b * s) ^ 2 = a * b * (r - s) ^ 2 := by
    have h1 : a * r ^ 2 + b * s ^ 2 = (a + b) * (a * r ^ 2 + b * s ^ 2) := by rw [hab, one_mul]
    rw [h1]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r - s))]

/-! ### Section 4.1: Isotropic Linear Elastic Correspondence Constitutive Law -/

/-- Three-dimensional isotropic elastic fourth-order tensor
$\mathcal{C}^e_{ijkl} = K^e \delta_{ij}\delta_{kl} +
2\mu^e(\mathcal{I}_{ijkl} - \frac{1}{3}\delta_{ij}\delta_{kl})$. -/
def isotropicElasticTensor (Ke μe : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  fun i j k l ↦
    Ke * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
      2 * μe * (Elasticity.symmIdentity i j k l -
        (1 / 3 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l)

/-- Unfolding identity for `isotropicElasticTensor`. -/
theorem isotropicElasticTensor_def (Ke μe : ℝ) :
    isotropicElasticTensor Ke μe = fun i j k l ↦
      Ke * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
        2 * μe * (Elasticity.symmIdentity i j k l -
          (1 / 3 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) :=
  rfl

/-- Componentwise evaluation of `isotropicElasticTensor`. -/
@[simp, grind =]
theorem isotropicElasticTensor_apply (Ke μe : ℝ) (i j k l : Fin 3) :
    isotropicElasticTensor Ke μe i j k l =
      Ke * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l +
        2 * μe * (Elasticity.symmIdentity i j k l -
          (1 / 3 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) :=
  rfl

/-- Zero bulk and shear moduli give the zero fourth-order tensor. -/
@[simp, grind =]
theorem isotropicElasticTensor_zero : isotropicElasticTensor 0 0 = 0 := by
  funext i j k l; simp [isotropicElasticTensor_apply]

/-- Identification of `isotropicElasticTensor Ke μe` with `Elasticity.isotropicElasticity Ke μe`.
-/
theorem isotropicElasticTensor_eq_isotropicElasticity (Ke μe : ℝ) :
    isotropicElasticTensor Ke μe = Elasticity.isotropicElasticity Ke μe := by
  funext i j k l
  rw [isotropicElasticTensor_apply, Elasticity.isotropicElasticity_fin_three_apply,
    Elasticity.symmIdentity_apply]
  ring

/-- `isotropicElasticTensor Ke μe` possesses minor index symmetries. -/
theorem hasMinorSymm_isotropicElasticTensor (Ke μe : ℝ) :
    Elasticity.HasMinorSymm (isotropicElasticTensor Ke μe) := by
  rw [isotropicElasticTensor_eq_isotropicElasticity, Elasticity.isotropicElasticity_def]
  exact Elasticity.hasMinorSymm_isotropicTensor _ _

/-- `isotropicElasticTensor Ke μe` possesses major index symmetry. -/
theorem hasMajorSymm_isotropicElasticTensor (Ke μe : ℝ) :
    Elasticity.HasMajorSymm (isotropicElasticTensor Ke μe) := by
  rw [isotropicElasticTensor_eq_isotropicElasticity, Elasticity.isotropicElasticity_def]
  exact Elasticity.hasMajorSymm_isotropicTensor _ _

/-- Correspondence isotropic linear elastic effective Cauchy stress
$\overline{\boldsymbol{\sigma}} = \mathcal{C}^e : \boldsymbol{\varepsilon}^e$. -/
def elasticEffectiveStress (Ke μe : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.applyMatrix (isotropicElasticTensor Ke μe) εe

/-- Unfolding identity for `elasticEffectiveStress`. -/
theorem elasticEffectiveStress_def (Ke μe : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEffectiveStress Ke μe εe = Elasticity.applyMatrix (isotropicElasticTensor Ke μe) εe :=
  rfl

/-- Equivalence between `elasticEffectiveStress` and `Elasticity.isotropicElasticity`. -/
theorem elasticEffectiveStress_eq_isotropicElasticity (Ke μe : ℝ)
    (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEffectiveStress Ke μe εe =
      Elasticity.applyMatrix (Elasticity.isotropicElasticity Ke μe) εe := by
  rw [elasticEffectiveStress_def, isotropicElasticTensor_eq_isotropicElasticity]

@[simp, grind =] theorem elasticEffectiveStress_zero_strain (Ke μe : ℝ) :
    elasticEffectiveStress Ke μe 0 = 0 := by simp [elasticEffectiveStress_def]

@[simp, grind =] theorem elasticEffectiveStress_zero_moduli (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEffectiveStress 0 0 εe = 0 := by simp [elasticEffectiveStress_def]

/-- Effective stress produced by `elasticEffectiveStress` is always symmetric. -/
theorem isSymm_elasticEffectiveStress (Ke μe : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    (elasticEffectiveStress Ke μe εe).IsSymm :=
  Elasticity.isSymm_applyMatrix_of_hasMinorSymm (hasMinorSymm_isotropicElasticTensor Ke μe) εe

/-- Additivity of `elasticEffectiveStress` in the elastic strain tensor. -/
theorem elasticEffectiveStress_add (Ke μe : ℝ) (ε₁ ε₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEffectiveStress Ke μe (ε₁ + ε₂) =
      elasticEffectiveStress Ke μe ε₁ + elasticEffectiveStress Ke μe ε₂ :=
  Elasticity.applyMatrix_add_right _ ε₁ ε₂

/-- Linearity with respect to strain subtraction. -/
theorem elasticEffectiveStress_sub (Ke μe : ℝ) (ε₁ ε₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEffectiveStress Ke μe (ε₁ - ε₂) =
      elasticEffectiveStress Ke μe ε₁ - elasticEffectiveStress Ke μe ε₂ :=
  Elasticity.applyMatrix_sub_right _ ε₁ ε₂

/-- Scalar homogeneity of `elasticEffectiveStress` in the elastic strain tensor. -/
theorem elasticEffectiveStress_smul (Ke μe c : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEffectiveStress Ke μe (c • εe) = c • elasticEffectiveStress Ke μe εe :=
  Elasticity.applyMatrix_smul_right _ c εe

/-- Transpose invariance of `elasticEffectiveStress` by minor symmetry. -/
@[simp, grind =]
theorem elasticEffectiveStress_transpose (Ke μe : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticEffectiveStress Ke μe εeᵀ = elasticEffectiveStress Ke μe εe :=
  Elasticity.applyMatrix_transpose_of_hasMinorSymm (hasMinorSymm_isotropicElasticTensor Ke μe) εe

/-- Spherical–deviatoric decomposition of `elasticEffectiveStress` for any symmetric elastic strain
$\boldsymbol{\varepsilon}^e$: $\overline{\boldsymbol{\sigma}} =
K^e (\mathrm{tr}\,\boldsymbol{\varepsilon}^e)\boldsymbol{1} +
2\mu^e \mathrm{dev}(\boldsymbol{\varepsilon}^e)$. -/
theorem elasticEffectiveStress_of_isSymm (Ke μe : ℝ) {εe : Matrix (Fin 3) (Fin 3) ℝ}
    (hε : εe.IsSymm) :
    elasticEffectiveStress Ke μe εe =
      (Ke * εe.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * μe) • Elasticity.deviatoric εe := by
  rw [elasticEffectiveStress_eq_isotropicElasticity]
  exact Elasticity.isotropicElasticity_apply_symm_eq Ke μe hε

/-- Purely volumetric elastic strain produces isotropic stress $(3 K^e c) \boldsymbol{1}$. -/
@[simp, grind =]
theorem elasticEffectiveStress_smul_one (Ke μe c : ℝ) :
    elasticEffectiveStress Ke μe (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (3 * Ke * c) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [elasticEffectiveStress_eq_isotropicElasticity]
  exact applyMatrix_isotropicElasticity_smul_one Ke μe c

/-- Volumetric trace identity $\mathrm{tr}(\overline{\boldsymbol{\sigma}}) = 3 K^e
\mathrm{tr}(\boldsymbol{\varepsilon}^e)$ for every elastic strain tensor. -/
@[simp, grind =]
theorem trace_elasticEffectiveStress (Ke μe : ℝ) (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    (elasticEffectiveStress Ke μe εe).trace = 3 * Ke * εe.trace := by
  have hsym : (Matrix.infinitesimalStrain εe).IsSymm := Matrix.isSymm_infinitesimalStrain εe
  rw [elasticEffectiveStress_def,
    ← Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm
      (hasMinorSymm_isotropicElasticTensor Ke μe) εe,
    ← elasticEffectiveStress_def, elasticEffectiveStress_of_isSymm Ke μe hsym, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_one_fin_three, Elasticity.trace_deviatoric,
    Matrix.trace_infinitesimalStrain]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-- Deviatoric stress identity $\mathrm{dev}(\overline{\boldsymbol{\sigma}}) = 2\mu^e
\mathrm{dev}(\boldsymbol{\varepsilon}^e)$ for every symmetric elastic strain tensor. -/
theorem deviatoric_elasticEffectiveStress (Ke μe : ℝ) {εe : Matrix (Fin 3) (Fin 3) ℝ}
    (hε : εe.IsSymm) :
    Elasticity.deviatoric (elasticEffectiveStress Ke μe εe) =
      (2 * μe) • Elasticity.deviatoric εe := by
  rw [elasticEffectiveStress_of_isSymm Ke μe hε, Elasticity.deviatoric_add,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero, zero_add,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_deviatoric]

/-- Orthogonal frame equivariance of `elasticEffectiveStress` on symmetric strains for $Q \in O(3)$.
-/
theorem elasticEffectiveStress_conj_orthogonal (Ke μe : ℝ)
    {Q εe : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hε : εe.IsSymm) :
    elasticEffectiveStress Ke μe (Q * εe * Qᵀ) =
      Q * elasticEffectiveStress Ke μe εe * Qᵀ := by
  rw [elasticEffectiveStress_eq_isotropicElasticity, elasticEffectiveStress_eq_isotropicElasticity]
  exact Elasticity.applyMatrix_isotropicElasticity_conj_orthogonal Ke μe hQ hε

/-- Exact quadratic strain-energy pairing $\langle \overline{\boldsymbol{\sigma}},
\boldsymbol{\varepsilon}^e \rangle_{\mathrm{F}} = K^e (\mathrm{tr}\,\boldsymbol{\varepsilon}^e)^2
+ 2\mu^e \|\mathrm{dev}(\boldsymbol{\varepsilon}^e)\|_{\mathrm{F}}^2$ for symmetric strains. -/
theorem frobenius_inner_elasticEffectiveStress_symm (Ke μe : ℝ)
    {εe : Matrix (Fin 3) (Fin 3) ℝ} (hε : εe.IsSymm) :
    ⟪elasticEffectiveStress Ke μe εe, εe⟫_ℝ =
      Ke * εe.trace ^ 2 + 2 * μe * ‖Elasticity.deviatoric εe‖ ^ 2 := by
  rw [elasticEffectiveStress_eq_isotropicElasticity, real_inner_comm]
  exact Elasticity.frobenius_inner_isotropicElasticity_symm Ke μe hε

/-- Strict Frobenius positive definiteness of `elasticEffectiveStress` on nonzero symmetric strain
tensors for $K^e > 0$ and $\mu^e > 0$. -/
theorem frobenius_inner_elasticEffectiveStress_pos {Ke μe : ℝ} (hKe : 0 < Ke) (hμe : 0 < μe)
    {εe : Matrix (Fin 3) (Fin 3) ℝ} (hε : εe.IsSymm) (hne : εe ≠ 0) :
    0 < ⟪elasticEffectiveStress Ke μe εe, εe⟫_ℝ := by
  rw [elasticEffectiveStress_eq_isotropicElasticity, real_inner_comm]
  exact Elasticity.frobenius_inner_isotropicElasticity_pos hKe hμe hε hne

/-- Compatibility between `classicalElasticEnergy` and `elasticEffectiveStress`. -/
theorem classicalElasticEnergy_eq_half_inner_elasticEffectiveStress (Ke μe : ℝ)
    (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    classicalElasticEnergy Ke μe εe = (1 / 2) * ⟪elasticEffectiveStress Ke μe εe, εe⟫_ℝ := by
  rw [classicalElasticEnergy_def, elasticEffectiveStress_eq_isotropicElasticity]

/-! ### Section 4.1: Additive Strain Decomposition & Modified Cam-Clay Plasticity -/

/-- Additive small-strain decomposition $\boldsymbol{\varepsilon} = \boldsymbol{\varepsilon}^e +
\boldsymbol{\varepsilon}^p$. -/
def totalStrainDecomp (εe εp : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := εe + εp

theorem totalStrainDecomp_def (εe εp : Matrix (Fin 3) (Fin 3) ℝ) :
    totalStrainDecomp εe εp = εe + εp := rfl

@[simp, grind =] theorem totalStrainDecomp_zero_left (εp : Matrix (Fin 3) (Fin 3) ℝ) :
    totalStrainDecomp 0 εp = εp := zero_add εp

@[simp, grind =] theorem totalStrainDecomp_zero_right (εe : Matrix (Fin 3) (Fin 3) ℝ) :
    totalStrainDecomp εe 0 = εe := add_zero εe

theorem isSymm_totalStrainDecomp {εe εp : Matrix (Fin 3) (Fin 3) ℝ} (he : εe.IsSymm)
    (hp : εp.IsSymm) : (totalStrainDecomp εe εp).IsSymm := he.add hp

/-- Elastic strain recovered from total and plastic strains:
$\boldsymbol{\varepsilon}^e = \boldsymbol{\varepsilon} - \boldsymbol{\varepsilon}^p$. -/
def elasticStrainPart (ε εp : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ε - εp

theorem elasticStrainPart_def (ε εp : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticStrainPart ε εp = ε - εp := rfl

@[simp, grind =] theorem elasticStrainPart_zero_plastic (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticStrainPart ε 0 = ε := sub_zero ε

@[simp, grind =] theorem elasticStrainPart_self (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticStrainPart ε ε = 0 := sub_self ε

theorem isSymm_elasticStrainPart {ε εp : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm)
    (hp : εp.IsSymm) : (elasticStrainPart ε εp).IsSymm := hε.sub hp

@[simp, grind =] theorem totalStrainDecomp_elasticStrainPart (ε εp : Matrix (Fin 3) (Fin 3) ℝ) :
    totalStrainDecomp (elasticStrainPart ε εp) εp = ε := sub_add_cancel ε εp

@[simp, grind =] theorem elasticStrainPart_totalStrainDecomp (εe εp : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticStrainPart (totalStrainDecomp εe εp) εp = εe := add_sub_cancel_right εe εp

/-- Elastoplastic effective Cauchy stress $\overline{\boldsymbol{\sigma}} =
\mathcal{C}^e : (\boldsymbol{\varepsilon} - \boldsymbol{\varepsilon}^p)$. -/
def elastoplasticEffectiveStress (Ke μe : ℝ) (ε εp : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  elasticEffectiveStress Ke μe (elasticStrainPart ε εp)

theorem elastoplasticEffectiveStress_def (Ke μe : ℝ) (ε εp : Matrix (Fin 3) (Fin 3) ℝ) :
    elastoplasticEffectiveStress Ke μe ε εp =
      elasticEffectiveStress Ke μe (elasticStrainPart ε εp) := rfl

@[simp, grind =] theorem elastoplasticEffectiveStress_zero_plastic (Ke μe : ℝ)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    elastoplasticEffectiveStress Ke μe ε 0 = elasticEffectiveStress Ke μe ε := by
  simp [elastoplasticEffectiveStress_def]

theorem isSymm_elastoplasticEffectiveStress (Ke μe : ℝ) (ε εp : Matrix (Fin 3) (Fin 3) ℝ) :
    (elastoplasticEffectiveStress Ke μe ε εp).IsSymm :=
  isSymm_elasticEffectiveStress Ke μe (elasticStrainPart ε εp)

/-- Effective mean stress $\overline{p} = \frac{1}{3}\mathrm{tr}(\overline{\boldsymbol{\sigma}})$
(tension positive, compression negative). -/
def effectiveMeanStress (σBar : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 3 : ℝ) * σBar.trace

theorem effectiveMeanStress_def (σBar : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveMeanStress σBar = (1 / 3 : ℝ) * σBar.trace := rfl

@[simp, grind =] theorem effectiveMeanStress_zero :
    effectiveMeanStress (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [effectiveMeanStress_def]

@[simp, grind =] theorem effectiveMeanStress_one :
    effectiveMeanStress (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by simp [effectiveMeanStress_def]

theorem effectiveMeanStress_smul_one (c : ℝ) :
    effectiveMeanStress (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = c := by
  simp [effectiveMeanStress_def]; ring

@[simp, grind =] theorem effectiveMeanStress_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveMeanStress (A + B) = effectiveMeanStress A + effectiveMeanStress B := by
  simp only [effectiveMeanStress_def, Matrix.trace_add]; ring

@[simp, grind =] theorem effectiveMeanStress_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveMeanStress (A - B) = effectiveMeanStress A - effectiveMeanStress B := by
  simp only [effectiveMeanStress_def, Matrix.trace_sub]; ring

@[simp, grind =] theorem effectiveMeanStress_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveMeanStress (c • A) = c * effectiveMeanStress A := by
  simp only [effectiveMeanStress_def, Matrix.trace_smul, smul_eq_mul]; ring

@[simp, grind =] theorem effectiveMeanStress_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveMeanStress Aᵀ = effectiveMeanStress A := by simp [effectiveMeanStress_def]

theorem effectiveMeanStress_add_smul_one (σBar : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    effectiveMeanStress (σBar + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      effectiveMeanStress σBar + c := by simp

/-- Orthogonal frame invariance of `effectiveMeanStress` under $Q \in O(3)$. -/
theorem effectiveMeanStress_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σBar : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveMeanStress (Q * σBar * Qᵀ) = effectiveMeanStress σBar := by
  simpa only [effectiveMeanStress_def, Elasticity.tensorInvariant1_def] using
    congrArg ((1 / 3 : ℝ) * ·) (Elasticity.tensorInvariant1_conj_orthogonal hQ σBar)

theorem effectiveMeanStress_eq_hydrostaticStrain (σBar : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveMeanStress σBar = Elasticity.hydrostaticStrain σBar := by
  rw [effectiveMeanStress_def, Elasticity.hydrostaticStrain_def, Fintype.card_fin]; norm_num

/-- Equivalent von Mises shear stress $q = \sqrt{3 J_2(\overline{\boldsymbol{\sigma}})}$. -/
def equivShearStress (σBar : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (3 * Elasticity.deviatoricInvariant2 σBar)

theorem equivShearStress_def (σBar : Matrix (Fin 3) (Fin 3) ℝ) :
    equivShearStress σBar = Real.sqrt (3 * Elasticity.deviatoricInvariant2 σBar) := rfl

@[simp, grind =] theorem equivShearStress_zero :
    equivShearStress (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [equivShearStress_def]

@[simp, grind =] theorem equivShearStress_one :
    equivShearStress (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [equivShearStress_def]

@[simp, grind =] theorem equivShearStress_smul_one (c : ℝ) :
    equivShearStress (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by simp [equivShearStress_def]

theorem equivShearStress_nonneg (σBar : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ equivShearStress σBar :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem equivShearStress_neg (σBar : Matrix (Fin 3) (Fin 3) ℝ) :
    equivShearStress (-σBar) = equivShearStress σBar := by simp [equivShearStress_def]

@[simp, grind =] theorem equivShearStress_transpose (σBar : Matrix (Fin 3) (Fin 3) ℝ) :
    equivShearStress σBarᵀ = equivShearStress σBar := by simp [equivShearStress_def]

/-- For symmetric $\overline{\boldsymbol{\sigma}}$, $q = \sqrt{3/2} \,
\|\mathrm{dev}(\overline{\boldsymbol{\sigma}})\|_{\mathrm{F}}$. -/
theorem equivShearStress_eq_of_isSymm {σBar : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σBar.IsSymm) :
    equivShearStress σBar = Real.sqrt (3 / 2) * ‖Elasticity.deviatoric σBar‖ :=
  Elasticity.sqrt_three_mul_deviatoricInvariant2_eq hσ

/-- Squared equivalent shear stress identity for symmetric stress tensors:
$q^2 = \frac{3}{2}\|\mathrm{dev}(\overline{\boldsymbol{\sigma}})\|_{\mathrm{F}}^2 =
3 J_2(\overline{\boldsymbol{\sigma}})$. -/
theorem equivShearStress_sq_of_isSymm {σBar : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σBar.IsSymm) :
    equivShearStress σBar ^ 2 = (3 / 2 : ℝ) * ‖Elasticity.deviatoric σBar‖ ^ 2 ∧
      (3 / 2 : ℝ) * ‖Elasticity.deviatoric σBar‖ ^ 2 =
        3 * Elasticity.deviatoricInvariant2 σBar := by
  have hdev : (3 / 2 : ℝ) * ‖Elasticity.deviatoric σBar‖ ^ 2 =
      3 * Elasticity.deviatoricInvariant2 σBar := by
    rw [Elasticity.deviatoricInvariant2_eq_half_frobenius_norm_sq hσ]; ring
  exact ⟨by rw [equivShearStress_eq_of_isSymm hσ, mul_pow, Real.sq_sqrt (by norm_num)], hdev⟩

/-- Orthogonal frame invariance of `equivShearStress` under $Q \in O(3)$. -/
theorem equivShearStress_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σBar : Matrix (Fin 3) (Fin 3) ℝ) :
    equivShearStress (Q * σBar * Qᵀ) = equivShearStress σBar := by
  rw [equivShearStress_def, Elasticity.deviatoricInvariant2_conj_orthogonal hQ,
    equivShearStress_def]

/-- Pressure-shift invariance of `equivShearStress`: adding $c\boldsymbol{1}$ leaves $q$
unchanged. -/
theorem equivShearStress_add_smul_one (σBar : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    equivShearStress (σBar + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = equivShearStress σBar := by
  rw [equivShearStress_def, Elasticity.deviatoricInvariant2_add_smul_one, equivShearStress_def]

/-- Modified Cam-Clay yield function $f(\overline{p}, q, p_c) = (\overline{p} - p_c)\overline{p} +
(q / M)^2$. -/
def camClayYield (pBar q M pc : ℝ) : ℝ := (pBar - pc) * pBar + (q / M) ^ 2

theorem camClayYield_def (pBar q M pc : ℝ) :
    camClayYield pBar q M pc = (pBar - pc) * pBar + (q / M) ^ 2 := rfl

@[simp, grind =] theorem camClayYield_zero_zero (M pc : ℝ) : camClayYield 0 0 M pc = 0 := by
  simp [camClayYield_def]

theorem camClayYield_sq_complete (pBar q M pc : ℝ) :
    camClayYield pBar q M pc = (pBar - pc / 2) ^ 2 + (q / M) ^ 2 - (pc / 2) ^ 2 := by
  rw [camClayYield_def]; ring

/-- Hydrostatic elastic interval characterization ($q = 0$):
$f(\overline{p}, 0, p_c) \le 0$ iff $\min(0, p_c) \le \overline{p} \le \max(0, p_c)$. -/
theorem camClayYield_zero_shear_le_iff (pBar M pc : ℝ) :
    camClayYield pBar 0 M pc ≤ 0 ↔ min 0 pc ≤ pBar ∧ pBar ≤ max 0 pc := by
  rw [camClayYield_def, zero_div, zero_pow two_ne_zero, add_zero]
  rcases le_total 0 pc with hpc | hpc
  · rw [min_eq_left hpc, max_eq_right hpc]
    exact ⟨fun h ↦ ⟨by_contra fun hp ↦ by nlinarith [lt_of_not_ge hp],
        by_contra fun hp ↦ by nlinarith [lt_of_not_ge hp]⟩,
      fun ⟨h1, h2⟩ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2) h1⟩
  · rw [min_eq_right hpc, max_eq_left hpc]
    exact ⟨fun h ↦ ⟨by_contra fun hp ↦ by nlinarith [lt_of_not_ge hp],
        by_contra fun hp ↦ by nlinarith [lt_of_not_ge hp]⟩,
      fun ⟨h1, h2⟩ ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) h2⟩

theorem camClayYield_zero_shear_eq_zero_iff (pBar M pc : ℝ) :
    camClayYield pBar 0 M pc = 0 ↔ pBar = 0 ∨ pBar = pc := by
  rw [camClayYield_def, zero_div, zero_pow two_ne_zero, add_zero, mul_eq_zero, sub_eq_zero]
  tauto

/-- Matrix-valued Modified Cam-Clay yield function
$f(\overline{\boldsymbol{\sigma}}, M, p_c) = (\overline{p} - p_c)\overline{p} +
\frac{3}{2 M^2}\|\mathrm{dev}(\overline{\boldsymbol{\sigma}})\|_{\mathrm{F}}^2$. -/
def camClayYieldTensor (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) : ℝ :=
  (effectiveMeanStress σBar - pc) * effectiveMeanStress σBar +
    (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric σBar‖ ^ 2

theorem camClayYieldTensor_def (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    camClayYieldTensor σBar M pc =
      (effectiveMeanStress σBar - pc) * effectiveMeanStress σBar +
        (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric σBar‖ ^ 2 := rfl

@[simp, grind =] theorem camClayYieldTensor_zero (M pc : ℝ) :
    camClayYieldTensor 0 M pc = 0 := by simp [camClayYieldTensor_def]

@[simp, grind =] theorem camClayYieldTensor_smul_one (pBar M pc : ℝ) :
    camClayYieldTensor (pBar • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M pc = (pBar - pc) * pBar := by
  simp [camClayYieldTensor_def, Elasticity.deviatoric_smul]

theorem camClayYieldTensor_sq_complete (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    camClayYieldTensor σBar M pc =
      (effectiveMeanStress σBar - pc / 2) ^ 2 +
        (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric σBar‖ ^ 2 - (pc / 2) ^ 2 := by
  rw [camClayYieldTensor_def]; ring

/-- On every symmetric effective stress matrix $\overline{\boldsymbol{\sigma}}$,
`camClayYieldTensor` coincides identically with `camClayYield` evaluated at $(\overline{p}, q)$. -/
theorem camClayYieldTensor_eq_camClayYield {σBar : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σBar.IsSymm)
    (M pc : ℝ) :
    camClayYieldTensor σBar M pc =
      camClayYield (effectiveMeanStress σBar) (equivShearStress σBar) M pc := by
  rw [camClayYieldTensor_def, camClayYield_def, div_pow, (equivShearStress_sq_of_isSymm hσ).1]
  congr 1
  by_cases hM : M = 0
  · subst hM; simp
  · field_simp [hM]

/-- Orthogonal frame invariance of `camClayYieldTensor` under $Q \in O(3)$. -/
theorem camClayYieldTensor_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    camClayYieldTensor (Q * σBar * Qᵀ) M pc = camClayYieldTensor σBar M pc := by
  rw [camClayYieldTensor_def, effectiveMeanStress_conj_orthogonal hQ,
    Elasticity.deviatoric_conj_orthogonal hQ, Elasticity.frobenius_norm_conj_orthogonal hQ,
    ← camClayYieldTensor_def]

/-- Convexity inequality for `camClayYieldTensor` along convex combinations of stress tensors. -/
theorem camClayYieldTensor_smul_add_smul_le (M pc : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (σ₁ σ₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    camClayYieldTensor (a • σ₁ + b • σ₂) M pc ≤
      a * camClayYieldTensor σ₁ M pc + b * camClayYieldTensor σ₂ M pc := by
  rw [camClayYieldTensor_sq_complete, camClayYieldTensor_sq_complete,
    camClayYieldTensor_sq_complete]
  have hp_comb : effectiveMeanStress (a • σ₁ + b • σ₂) - pc / 2 =
      a * (effectiveMeanStress σ₁ - pc / 2) + b * (effectiveMeanStress σ₂ - pc / 2) := by
    rw [effectiveMeanStress_add, effectiveMeanStress_smul, effectiveMeanStress_smul]
    calc a * effectiveMeanStress σ₁ + b * effectiveMeanStress σ₂ - pc / 2
        = a * effectiveMeanStress σ₁ + b * effectiveMeanStress σ₂ - (a + b) * (pc / 2) := by
          rw [hab, one_mul]
      _ = a * (effectiveMeanStress σ₁ - pc / 2) + b * (effectiveMeanStress σ₂ - pc / 2) := by ring
  have hd_comb : Elasticity.deviatoric (a • σ₁ + b • σ₂) =
      a • Elasticity.deviatoric σ₁ + b • Elasticity.deviatoric σ₂ := by
    rw [Elasticity.deviatoric_add, Elasticity.deviatoric_smul, Elasticity.deviatoric_smul]
  have hpc_comb : (pc / 2) ^ 2 = a * (pc / 2) ^ 2 + b * (pc / 2) ^ 2 := by
    calc (pc / 2) ^ 2 = (a + b) * (pc / 2) ^ 2 := by rw [hab, one_mul]
      _ = a * (pc / 2) ^ 2 + b * (pc / 2) ^ 2 := by ring
  have hp_le := real_sq_convex_comb_le ha hb hab
    (effectiveMeanStress σ₁ - pc / 2) (effectiveMeanStress σ₂ - pc / 2)
  have hd_le := matrix_norm_sq_convex_comb_le ha hb hab
    (Elasticity.deviatoric σ₁) (Elasticity.deviatoric σ₂)
  have hmul :
      (3 / (2 * M ^ 2)) * ‖a • Elasticity.deviatoric σ₁ + b • Elasticity.deviatoric σ₂‖ ^ 2 ≤
      (3 / (2 * M ^ 2)) *
        (a * ‖Elasticity.deviatoric σ₁‖ ^ 2 + b * ‖Elasticity.deviatoric σ₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hd_le (by positivity)
  rw [hp_comb, hd_comb]
  linarith [hpc_comb]

/-- Convexity of the Modified Cam-Clay elastic domain
$\{\overline{\boldsymbol{\sigma}} \mid \overline{\boldsymbol{\sigma}}^{\mathsf{T}} =
\overline{\boldsymbol{\sigma}} \land f(\overline{\boldsymbol{\sigma}}, M, p_c) \le 0\}$ in
$\mathbb{R}^{3 \times 3}$ for all $M, p_c \in \mathbb{R}$. -/
theorem convex_camClayElasticDomain (M pc : ℝ) :
    Convex ℝ
      {σBar : Matrix (Fin 3) (Fin 3) ℝ | σBar.IsSymm ∧ camClayYieldTensor σBar M pc ≤ 0} := by
  intro σ₁ h₁ σ₂ h₂ a b ha hb hab
  refine ⟨(h₁.1.smul a).add (h₂.1.smul b), ?_⟩
  have hconv := camClayYieldTensor_smul_add_smul_le M pc ha hb hab σ₁ σ₂
  linarith [mul_nonpos_of_nonneg_of_nonpos ha h₁.2, mul_nonpos_of_nonneg_of_nonpos hb h₂.2]

/-! ### Section 4.1: Preconsolidation Hardening Law & Associative Flow Rule -/

/-- Modified Cam-Clay preconsolidation hardening rate
$\dot{p}_c = \frac{-p_c}{\lambda - \kappa} \mathrm{tr}(\dot{\boldsymbol{\varepsilon}}^p)$. -/
def preconsolidationRate (pc lam κ : ℝ) (εpDot : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (-pc / (lam - κ)) * εpDot.trace

theorem preconsolidationRate_def (pc lam κ : ℝ) (εpDot : Matrix (Fin 3) (Fin 3) ℝ) :
    preconsolidationRate pc lam κ εpDot = (-pc / (lam - κ)) * εpDot.trace := rfl

@[simp, grind =] theorem preconsolidationRate_zero_pc (lam κ : ℝ)
    (εpDot : Matrix (Fin 3) (Fin 3) ℝ) : preconsolidationRate 0 lam κ εpDot = 0 := by
  simp [preconsolidationRate_def]

@[simp, grind =] theorem preconsolidationRate_zero_strain (pc lam κ : ℝ) :
    preconsolidationRate pc lam κ 0 = 0 := by simp [preconsolidationRate_def]

/-- Closed-form exponential evolution of preconsolidation pressure:
$p_c(\varepsilon_v^p) = p_{c0} \exp\!\left(-\frac{\varepsilon_v^p - \varepsilon_{v0}^p}
{\lambda - \kappa}\right)$. -/
def preconsolidationEvolution (pc₀ lam κ εpv₀ εpv : ℝ) : ℝ :=
  pc₀ * Real.exp (-(εpv - εpv₀) / (lam - κ))

theorem preconsolidationEvolution_def (pc₀ lam κ εpv₀ εpv : ℝ) :
    preconsolidationEvolution pc₀ lam κ εpv₀ εpv = pc₀ * Real.exp (-(εpv - εpv₀) / (lam - κ)) :=
  rfl

@[simp, grind =] theorem preconsolidationEvolution_zero_pc (lam κ εpv₀ εpv : ℝ) :
    preconsolidationEvolution 0 lam κ εpv₀ εpv = 0 := by simp [preconsolidationEvolution_def]

@[simp, grind =] theorem preconsolidationEvolution_self (pc₀ lam κ εpv₀ : ℝ) :
    preconsolidationEvolution pc₀ lam κ εpv₀ εpv₀ = pc₀ := by simp [preconsolidationEvolution_def]

theorem preconsolidationEvolution_neg {pc₀ : ℝ} (hpc₀ : pc₀ < 0) (lam κ εpv₀ εpv : ℝ) :
    preconsolidationEvolution pc₀ lam κ εpv₀ εpv < 0 :=
  mul_neg_of_neg_of_pos hpc₀ (Real.exp_pos _)

theorem preconsolidationEvolution_pos {pc₀ : ℝ} (hpc₀ : 0 < pc₀) (lam κ εpv₀ εpv : ℝ) :
    0 < preconsolidationEvolution pc₀ lam κ εpv₀ εpv :=
  mul_pos hpc₀ (Real.exp_pos _)

/-- Exact ODE solution theorem: whenever $\varepsilon_v^p$ has derivative
$\mathrm{tr}(\dot{\boldsymbol{\varepsilon}}^p(t))$ at $t$ and $\lambda \ne \kappa$,
`preconsolidationEvolution` solves $\dot{p}_c = \frac{-p_c}{\lambda - \kappa}
\mathrm{tr}(\dot{\boldsymbol{\varepsilon}}^p)$. -/
theorem hasDerivAt_preconsolidationEvolution {εpv : ℝ → ℝ}
    {εpDot : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t pc₀ lam κ εpv₀ : ℝ}
    (hε : HasDerivAt εpv (εpDot t).trace t) (hlk : lam ≠ κ) :
    HasDerivAt (fun s ↦ preconsolidationEvolution pc₀ lam κ εpv₀ (εpv s))
      (preconsolidationRate (preconsolidationEvolution pc₀ lam κ εpv₀ (εpv t)) lam κ (εpDot t))
      t := by
  have hsub : lam - κ ≠ 0 := sub_ne_zero.mpr hlk
  have harg : HasDerivAt (fun s ↦ -(εpv s - εpv₀) / (lam - κ))
      (-(εpDot t).trace / (lam - κ)) t := ((hε.sub_const εpv₀).neg).div_const (lam - κ)
  have hexp : HasDerivAt (fun s ↦ pc₀ * Real.exp (-(εpv s - εpv₀) / (lam - κ)))
      (pc₀ * (Real.exp (-(εpv t - εpv₀) / (lam - κ)) * (-(εpDot t).trace / (lam - κ)))) t :=
    ((Real.hasDerivAt_exp _).comp t harg).const_mul pc₀
  refine hexp.congr_deriv ?_
  rw [preconsolidationRate_def, preconsolidationEvolution_def]
  field_simp [hsub]

/-- Tensor gradient $\frac{\partial f}{\partial \overline{\boldsymbol{\sigma}}} =
\frac{2\overline{p} - p_c}{3}\boldsymbol{1} + \frac{3}{M^2}\mathrm{dev}(
\overline{\boldsymbol{\sigma}})$ of the Modified Cam-Clay yield function. -/
def camClayFlowGradient (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((2 * effectiveMeanStress σBar - pc) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (3 / M ^ 2) • Elasticity.deviatoric σBar

theorem camClayFlowGradient_def (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    camClayFlowGradient σBar M pc =
      ((2 * effectiveMeanStress σBar - pc) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (3 / M ^ 2) • Elasticity.deviatoric σBar := rfl

theorem isSymm_camClayFlowGradient {σBar : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σBar.IsSymm)
    (M pc : ℝ) : (camClayFlowGradient σBar M pc).IsSymm :=
  (Matrix.isSymm_one.smul _).add ((Elasticity.isSymm_deviatoric hσ).smul _)

theorem camClayFlowGradient_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    camClayFlowGradient (Q * σBar * Qᵀ) M pc = Q * camClayFlowGradient σBar M pc * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)
  rw [camClayFlowGradient_def, camClayFlowGradient_def, effectiveMeanStress_conj_orthogonal hQ,
    Elasticity.deviatoric_conj_orthogonal hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]

@[simp, grind =] theorem trace_camClayFlowGradient (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    (camClayFlowGradient σBar M pc).trace = 2 * effectiveMeanStress σBar - pc := by
  rw [camClayFlowGradient_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_one_fin_three, Elasticity.trace_deviatoric, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  ring

/-- Continuous linear functional $H \mapsto \langle A, H \rangle_{\mathrm{F}}$ on
`Matrix (Fin 3) (Fin 3) ℝ` under the standard matrix module and product topology. -/
def frobeniusInnerCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ ⟪A, H⟫_ℝ
      map_add' := fun H₁ H₂ ↦ inner_add_right A H₁ H₂
      map_smul' := fun r H ↦ by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          real_inner_comm]; rfl }

@[simp, grind =] theorem frobeniusInnerCLM_apply (A H : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInnerCLM A H = ⟪A, H⟫_ℝ := rfl

/-- Exact second-order Taylor remainder for `camClayYieldTensor`. -/
theorem camClayYieldTensor_sub_sub_inner_flowGradient (σBar H : Matrix (Fin 3) (Fin 3) ℝ)
    (M pc : ℝ) :
    camClayYieldTensor (σBar + H) M pc - camClayYieldTensor σBar M pc -
        ⟪camClayFlowGradient σBar M pc, H⟫_ℝ =
      effectiveMeanStress H ^ 2 + (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric H‖ ^ 2 := by
  have hinner : ⟪camClayFlowGradient σBar M pc, H⟫_ℝ =
      ((2 * effectiveMeanStress σBar - pc) / 3) * H.trace +
        (3 / M ^ 2) * ⟪Elasticity.deviatoric σBar, Elasticity.deviatoric H⟫_ℝ := by
    rw [camClayFlowGradient_def, inner_add_left, Matrix.frobenius_inner_smul_left,
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      frobenius_inner_one_left_fin_three, Elasticity.frobenius_inner_deviatoric_left]
  rw [camClayYieldTensor_def, camClayYieldTensor_def, hinner, effectiveMeanStress_add,
    Elasticity.deviatoric_add, norm_add_sq_real, effectiveMeanStress_def H]
  ring

/-- Exact Fréchet derivative of `camClayYieldTensor` on `Matrix (Fin 3) (Fin 3) ℝ`:
its derivative functional at $\overline{\boldsymbol{\sigma}}$ is Frobenius pairing with
`camClayFlowGradient σBar M pc`. -/
theorem hasFDerivAt_camClayYieldTensor (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    HasFDerivAt (fun τ : Matrix (Fin 3) (Fin 3) ℝ ↦ camClayYieldTensor τ M pc)
      (frobeniusInnerCLM (camClayFlowGradient σBar M pc)) σBar := by
  let eLin : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦ A p.1 p.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v i j ↦ v (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : Matrix (Fin 3) (Fin 3) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    eLin.toContinuousLinearEquiv
  have hnorm : ∀ H : Matrix (Fin 3) (Fin 3) ℝ, ‖H‖ = ‖e H‖ := fun H ↦ by
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow,
      ← Finset.sum_product', Finset.univ_product_univ]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [e, Real.norm_eq_abs, sq_abs]
    norm_cast
  let g : EuclideanSpace ℝ (Fin 3 × Fin 3) → ℝ := fun v ↦ camClayYieldTensor (e.symm v) M pc
  let g' : EuclideanSpace ℝ (Fin 3 × Fin 3) →L[ℝ] ℝ :=
    (frobeniusInnerCLM (camClayFlowGradient σBar M pc)).comp (e.symm : _ →L[ℝ] _)
  have hg : HasFDerivAt g g' (e σBar) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set K : ℝ := 1 / 3 + 3 / (2 * M ^ 2)
    have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
    have hK_pos : 0 < K + 1 := by linarith
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3 × Fin 3))
      (div_pos hc hK_pos)) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hh
    set H := e.symm h
    have heH : e H = h := e.apply_symm_apply h
    have hH_norm : ‖H‖ = ‖h‖ := by rw [hnorm, heH]
    have hrem : g (e σBar + h) - g (e σBar) - g' h =
        effectiveMeanStress H ^ 2 + (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric H‖ ^ 2 := by
      have h1 : e.symm (e σBar + h) = σBar + H := by simp [H]
      have h2 : e.symm (e σBar) = σBar := e.symm_apply_apply σBar
      simpa only [g, g', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h1, h2,
        frobeniusInnerCLM_apply] using camClayYieldTensor_sub_sub_inner_flowGradient σBar H M pc
    have hpyth : ‖H‖ ^ 2 = 3 * effectiveMeanStress H ^ 2 + ‖Elasticity.deviatoric H‖ ^ 2 := by
      have h0 := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric H
      rw [Fintype.card_fin] at h0
      rw [h0, effectiveMeanStress_def H]
      norm_num; ring
    have hp_bound : effectiveMeanStress H ^ 2 ≤ (1 / 3 : ℝ) * ‖H‖ ^ 2 := by
      have : 0 ≤ ‖Elasticity.deviatoric H‖ ^ 2 := sq_nonneg _
      linarith
    have hd_bound : ‖Elasticity.deviatoric H‖ ^ 2 ≤ ‖H‖ ^ 2 := by
      have : 0 ≤ 3 * effectiveMeanStress H ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      linarith
    have hrem_nonneg : 0 ≤ effectiveMeanStress H ^ 2 +
        (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric H‖ ^ 2 := by positivity
    have hrem_le : effectiveMeanStress H ^ 2 + (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric H‖ ^ 2 ≤
        K * ‖h‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hd_bound (by positivity : (0 : ℝ) ≤ 3 / (2 * M ^ 2))
      rw [hH_norm] at hp_bound hmul
      dsimp [K]
      linarith
    have hK_lt : K * ‖h‖ ≤ c := by
      have h1 : K * ‖h‖ ≤ (K + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      have h2 : (K + 1) * ‖h‖ < (K + 1) * (c / (K + 1)) := mul_lt_mul_of_pos_left hh hK_pos
      have h3 : (K + 1) * (c / (K + 1)) = c := by field_simp [hK_pos.ne']
      linarith
    calc ‖g (e σBar + h) - g (e σBar) - g' h‖
        = effectiveMeanStress H ^ 2 + (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric H‖ ^ 2 := by
          rw [hrem, Real.norm_of_nonneg hrem_nonneg]
      _ ≤ K * ‖h‖ ^ 2 := hrem_le
      _ = (K * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hK_lt (norm_nonneg h)
  have hcomp : HasFDerivAt (g ∘ e) (frobeniusInnerCLM (camClayFlowGradient σBar M pc)) σBar := by
    refine (hg.comp σBar (e.toContinuousLinearMap).hasFDerivAt).congr_fderiv ?_
    ext H
    change frobeniusInnerCLM (camClayFlowGradient σBar M pc) (e.symm (e H)) =
      frobeniusInnerCLM (camClayFlowGradient σBar M pc) H
    rw [e.symm_apply_apply]
  have hfun : g ∘ e = fun τ : Matrix (Fin 3) (Fin 3) ℝ ↦ camClayYieldTensor τ M pc := by
    ext τ; simp [g]
  simpa only [hfun] using hcomp

/-- Directional derivative of `camClayYieldTensor` along any stress increment $\boldsymbol{H}$ at
$\overline{\boldsymbol{\sigma}}$. -/
theorem hasDerivAt_camClayYieldTensor_add_smul (σBar H : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ camClayYieldTensor (σBar + ε • H) M pc)
      ⟪camClayFlowGradient σBar M pc, H⟫_ℝ 0 := by
  let a := camClayYieldTensor σBar M pc
  let b := ⟪camClayFlowGradient σBar M pc, H⟫_ℝ
  let c := effectiveMeanStress H ^ 2 + (3 / (2 * M ^ 2)) * ‖Elasticity.deviatoric H‖ ^ 2
  have hpoly : (fun ε : ℝ ↦ camClayYieldTensor (σBar + ε • H) M pc) =
      fun ε : ℝ ↦ a + (ε * b + ε ^ 2 * c) := by
    ext ε
    have hrem := camClayYieldTensor_sub_sub_inner_flowGradient σBar (ε • H) M pc
    have hin : ⟪camClayFlowGradient σBar M pc, ε • H⟫_ℝ = ε * b := by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have hdev : ‖Elasticity.deviatoric (ε • H)‖ ^ 2 = ε ^ 2 * ‖Elasticity.deviatoric H‖ ^ 2 := by
      rw [Elasticity.deviatoric_smul, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hin, effectiveMeanStress_smul, hdev] at hrem
    have hdiff : camClayYieldTensor (σBar + ε • H) M pc - a - ε * b = ε ^ 2 * c := by
      calc camClayYieldTensor (σBar + ε • H) M pc - a - ε * b
          = (ε * effectiveMeanStress H) ^ 2 +
              (3 / (2 * M ^ 2)) * (ε ^ 2 * ‖Elasticity.deviatoric H‖ ^ 2) := hrem
        _ = ε ^ 2 * c := by dsimp [c]; ring
    linarith
  rw [hpoly]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ ε * b) b 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const b
    exact h.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c) 0 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
    exact h.congr_deriv (by ring)
  exact ((hd1.add hd2).const_add a).congr_deriv (by simp [b])

/-- Associative Modified Cam-Clay plastic strain rate tensor
$\dot{\boldsymbol{\varepsilon}}^p = \dot{\gamma}
\frac{\partial f}{\partial \overline{\boldsymbol{\sigma}}}$. -/
def camClayPlasticStrainRate (γDot : ℝ) (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  γDot • camClayFlowGradient σBar M pc

theorem camClayPlasticStrainRate_def (γDot : ℝ) (σBar : Matrix (Fin 3) (Fin 3) ℝ) (M pc : ℝ) :
    camClayPlasticStrainRate γDot σBar M pc = γDot • camClayFlowGradient σBar M pc := rfl

@[simp, grind =] theorem camClayPlasticStrainRate_zero_mult (σBar : Matrix (Fin 3) (Fin 3) ℝ)
    (M pc : ℝ) : camClayPlasticStrainRate 0 σBar M pc = 0 := by
  simp [camClayPlasticStrainRate_def]

theorem isSymm_camClayPlasticStrainRate (γDot : ℝ) {σBar : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σBar.IsSymm) (M pc : ℝ) : (camClayPlasticStrainRate γDot σBar M pc).IsSymm :=
  (isSymm_camClayFlowGradient hσ M pc).smul γDot

/-- Exact volumetric plastic strain-rate formula
$\mathrm{tr}(\dot{\boldsymbol{\varepsilon}}^p) = \dot{\gamma}(2\overline{p} - p_c)$. -/
@[simp, grind =]
theorem trace_camClayPlasticStrainRate (γDot : ℝ) (σBar : Matrix (Fin 3) (Fin 3) ℝ)
    (M pc : ℝ) :
    (camClayPlasticStrainRate γDot σBar M pc).trace =
      γDot * (2 * effectiveMeanStress σBar - pc) := by
  rw [camClayPlasticStrainRate_def, Matrix.trace_smul, smul_eq_mul, trace_camClayFlowGradient]

/-- Elastic unloading property via `Elasticity.IsKuhnTuckerPlastic`: strictly inside the yield
surface ($f < 0$), KKT complementarity forces the plastic strain rate to vanish. -/
theorem camClayPlasticStrainRate_eq_zero_of_isKuhnTuckerPlastic_lt {γDot : ℝ}
    {σBar : Matrix (Fin 3) (Fin 3) ℝ} {M pc : ℝ}
    (hkkt : Elasticity.IsKuhnTuckerPlastic γDot (camClayYieldTensor σBar M pc))
    (hlt : camClayYieldTensor σBar M pc < 0) :
    camClayPlasticStrainRate γDot σBar M pc = 0 := by
  rw [Elasticity.isKuhnTuckerPlastic_iff] at hkkt
  rw [(mul_eq_zero.mp hkkt.2.2).resolve_right hlt.ne, camClayPlasticStrainRate_zero_mult]

/-- Exact nonnegative plastic dissipation on the Modified Cam-Clay yield surface ($f = 0$,
$p_c \le 0$, $\dot{\gamma} \ge 0$, $\overline{\boldsymbol{\sigma}}$ symmetric). -/
theorem frobenius_inner_camClayPlasticStrainRate_nonneg {γDot : ℝ}
    {σBar : Matrix (Fin 3) (Fin 3) ℝ} {M pc : ℝ} (hσ : σBar.IsSymm) (hγ : 0 ≤ γDot)
    (hpc : pc ≤ 0) (hy : camClayYieldTensor σBar M pc = 0) :
    0 ≤ ⟪σBar, camClayPlasticStrainRate γDot σBar M pc⟫_ℝ := by
  have h1 : ⟪σBar, ((2 * effectiveMeanStress σBar - pc) / 3) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ)⟫_ℝ =
      (2 * effectiveMeanStress σBar - pc) * effectiveMeanStress σBar := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_one_left_fin_three, effectiveMeanStress_def]
    ring
  have h2 : ⟪σBar, (3 / M ^ 2) • Elasticity.deviatoric σBar⟫_ℝ =
      (3 / M ^ 2) * ‖Elasticity.deviatoric σBar‖ ^ 2 := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
  have hpair : ⟪σBar, camClayFlowGradient σBar M pc⟫_ℝ =
      2 * camClayYieldTensor σBar M pc + pc * effectiveMeanStress σBar := by
    rw [camClayFlowGradient_def, inner_add_right, h1, h2, camClayYieldTensor_def]
    ring
  have hp_nonpos : effectiveMeanStress σBar ≤ 0 := by
    rw [camClayYieldTensor_eq_camClayYield hσ, camClayYield_def] at hy
    by_contra hp
    have : 0 < (effectiveMeanStress σBar - pc) * effectiveMeanStress σBar :=
      mul_pos (by linarith [not_le.mp hp]) (not_le.mp hp)
    linarith [sq_nonneg (equivShearStress σBar / M)]
  rw [camClayPlasticStrainRate_def, real_inner_comm, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real, real_inner_comm, hpair, hy, mul_zero, zero_add]
  exact mul_nonneg hγ (mul_nonneg_of_nonpos_of_nonpos hpc hp_nonpos)

/-- Bridge to `Elasticity.returnMapStress` and `Elasticity.returnMapMultiplier`: return mapping
onto the Modified Cam-Clay yield surface satisfies `Elasticity.IsKuhnTuckerPlastic`. -/
theorem isKuhnTuckerPlastic_camClay_returnMap (M pc : ℝ)
    {σTrial σRet : Matrix (Fin 3) (Fin 3) ℝ} {γRet : ℝ}
    (hγ : 0 < camClayYieldTensor σTrial M pc → 0 ≤ γRet)
    (hRet : 0 < camClayYieldTensor σTrial M pc → camClayYieldTensor σRet M pc = 0) :
    Elasticity.IsKuhnTuckerPlastic
      (Elasticity.returnMapMultiplier (fun τ ↦ camClayYieldTensor τ M pc) σTrial γRet)
      (camClayYieldTensor
        (Elasticity.returnMapStress (fun τ ↦ camClayYieldTensor τ M pc) σTrial σRet) M pc) :=
  Elasticity.isKuhnTuckerPlastic_returnMap hγ hRet

/-- Critical-state regime: when $\overline{p} = p_c / 2$ and $q = M |p_c| / 2$ ($M > 0$), the
stress state lies on the yield surface with isochoric plastic flow
$\mathrm{tr}(\dot{\boldsymbol{\varepsilon}}^p) = 0$ and zero preconsolidation hardening rate. -/
theorem camClay_criticalState_regime {σBar : Matrix (Fin 3) (Fin 3) ℝ} {M pc lam κ γDot : ℝ}
    (hσ : σBar.IsSymm) (hM : 0 < M) (hp : effectiveMeanStress σBar = pc / 2)
    (hq : equivShearStress σBar = M * |pc| / 2) :
    camClayYieldTensor σBar M pc = 0 ∧
      (camClayPlasticStrainRate γDot σBar M pc).trace = 0 ∧
      preconsolidationRate pc lam κ (camClayPlasticStrainRate γDot σBar M pc) = 0 := by
  have hy : camClayYieldTensor σBar M pc = 0 := by
    rw [camClayYieldTensor_eq_camClayYield hσ, camClayYield_sq_complete, hp, hq]
    have hdiv : M * |pc| / 2 / M = |pc| / 2 := by field_simp [hM.ne']
    rw [hdiv, div_pow, sq_abs]
    ring
  have htr : (camClayPlasticStrainRate γDot σBar M pc).trace = 0 := by
    rw [trace_camClayPlasticStrainRate, hp]; ring
  exact ⟨hy, htr, by rw [preconsolidationRate_def, htr, mul_zero]⟩

/-- Overconsolidated / dilative regime (Section 4.4): when $p_c < 0$, $p_c / 2 < \overline{p}$,
$\dot{\gamma} > 0$, and $\kappa < \lambda$, plastic flow produces strictly positive volumetric
dilatation ($\mathrm{tr}(\dot{\boldsymbol{\varepsilon}}^p) > 0$) and strictly positive
preconsolidation rate ($\dot{p}_c > 0$, softening $|p_c| = -p_c$). -/
theorem camClay_overconsolidated_dilative_regime {σBar : Matrix (Fin 3) (Fin 3) ℝ}
    {M pc lam κ γDot : ℝ} (hpc : pc < 0) (hp : pc / 2 < effectiveMeanStress σBar)
    (hγ : 0 < γDot) (hκlam : κ < lam) :
    0 < (camClayPlasticStrainRate γDot σBar M pc).trace ∧
      0 < preconsolidationRate pc lam κ (camClayPlasticStrainRate γDot σBar M pc) := by
  have htr : 0 < (camClayPlasticStrainRate γDot σBar M pc).trace := by
    rw [trace_camClayPlasticStrainRate]; exact mul_pos hγ (by linarith)
  exact ⟨htr, by
    rw [preconsolidationRate_def]
    exact mul_pos (div_pos (by linarith) (by linarith)) htr⟩

/-- Normally consolidated / wet compactive regime: when $p_c < 0$, $\overline{p} < p_c / 2$,
$\dot{\gamma} > 0$, and $\kappa < \lambda$, plastic flow produces negative volumetric strain rate
and negative preconsolidation rate ($\dot{p}_c < 0$, hardening $|p_c| = -p_c$). -/
theorem camClay_wet_compactive_regime {σBar : Matrix (Fin 3) (Fin 3) ℝ}
    {M pc lam κ γDot : ℝ} (hpc : pc < 0) (hp : effectiveMeanStress σBar < pc / 2)
    (hγ : 0 < γDot) (hκlam : κ < lam) :
    (camClayPlasticStrainRate γDot σBar M pc).trace < 0 ∧
      preconsolidationRate pc lam κ (camClayPlasticStrainRate γDot σBar M pc) < 0 := by
  have htr : (camClayPlasticStrainRate γDot σBar M pc).trace < 0 := by
    rw [trace_camClayPlasticStrainRate]; exact mul_neg_of_pos_of_neg hγ (by linarith)
  exact ⟨htr, by
    rw [preconsolidationRate_def]
    exact mul_neg_of_pos_of_neg (div_pos (by linarith) (by linarith)) htr⟩


end Papers.arxiv_2103_12259

end
