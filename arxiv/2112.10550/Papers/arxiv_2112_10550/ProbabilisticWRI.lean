module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabrio Rizzuti, Tristan van Leeuwen,
   "WaRIance: wavefield reconstruction inversion with stochastic variable projection",
   arXiv:2112.10550, https://arxiv.org/abs/2112.10550. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10550.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Moments.Covariance

/-!
# Probabilistic Wavefield Reconstruction Inversion and MAP Objective

Probabilistic formulation of wavefield reconstruction inversion (WRI) from Section 3 of Rizzuti and
van Leeuwen (2021), *WaRIance: wavefield reconstruction inversion with stochastic variable
projection* (`arXiv:2112.10550`).

## Main declarations

* **Probabilistic observation and wave-equation models**: `dataObs`, `matDataObs`,
  `waveEqResidual`, `perturbedWavefield`, `matWaveEqResidual`, `matPerturbedWavefield`,
  wavefield elimination lemmas `perturbedWavefield_spec`, `waveEqResidual_eq_iff`,
  `matPerturbedWavefield_spec`, `matWaveEqResidual_eq_iff`, and reduced data identities
  `dataObs_perturbedWavefield`, `matDataObs_matPerturbedWavefield`.
* **Gaussian marginal data distribution**: `map_singleNoise_multivariateGaussian` (pushforward of
  source noise `n_q ~ N(0, Σ_q)` under `n_q ↦ F(m) q - F(m) n_q`),
  `map_dataObs_multivariateGaussian` (joint pushforward of independent zero-mean Gaussian noise
  `(n_d, n_q) ~ N(0, Σ_d) ⊗ N(0, Σ_q)` under `(n_d, n_q) ↦ F(m) q + n_d - F(m) n_q` yielding
  `N(F(m) q, Σ̃_d(m))`), and `map_dataObs_perturbedWavefield_multivariateGaussian`.
* **WRI MAP objective**: `wriObjective`, `matWriObjective`, nonnegativity and definiteness lemmas
  `wriObjective_nonneg`, `wriObjective_eq_zero_iff`, `matWriObjective_eq_sum`,
  `matWriObjective_nonneg`, and Gaussian density/log-likelihood identities
  `multivariateGaussianPDFReal_data_eq`, `log_multivariateGaussianPDFReal_data_eq`.

## Source correspondence

Corresponds to `rizzuti_WaRIance.tex`, Section 3 (lines 82–100):
* `\label{eq:data_model}`: `dataObs`, `matDataObs`.
* `\label{eq:weq_model}`: `waveEqResidual`, `perturbedWavefield`, `matWaveEqResidual`,
  `matPerturbedWavefield`, `perturbedWavefield_spec`, `waveEqResidual_eq_iff`,
  `matPerturbedWavefield_spec`, `matWaveEqResidual_eq_iff`.
* Reduced data model (line 92): `dataObs_perturbedWavefield`, `matDataObs_matPerturbedWavefield`,
  `map_singleNoise_multivariateGaussian`, `map_dataObs_multivariateGaussian`,
  `map_dataObs_perturbedWavefield_multivariateGaussian`.
* `\label{eq:WRI}`: `wriObjective`, `matWriObjective`, `wriObjective_nonneg`,
  `wriObjective_eq_zero_iff`, `matWriObjective_eq_sum`, `matWriObjective_nonneg`,
  `multivariateGaussianPDFReal_data_eq`, `log_multivariateGaussianPDFReal_data_eq`.

## Formalization Notes

* Line 92 of `rizzuti_WaRIance.tex` writes
  `\bd = \Fm\bq + \bnd + \Fm\bnq` after solving `\bq = \Am\bu + \bnq` for `\bu`. Exact algebraic
  substitution `u = A(m)⁻¹ (q - n_q)` yields `d = F(m) q + n_d - F(m) n_q` (with `- F(m) n_q`,
  proved in `dataObs_perturbedWavefield`). Since `n_q ~ N(0, Σ_q)` is centered Gaussian,
  `- F(m) n_q` and `+ F(m) n_q` share the same law `N(0, F(m) Σ_q F(m)ᵀ)`
  (`map_singleNoise_multivariateGaussian`), so the marginal distribution `N(F(m) q, Σ̃_d(m))` in
  `map_dataObs_multivariateGaussian` is unaffected.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2112_10550

/-! ### 1. Probabilistic observation and wave-equation models -/

section ProbabilisticModels

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Single-source noisy receiver data model `d = R u + n_d`. -/
@[expose] noncomputable def dataObs {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (u : EuclideanSpace 𝕜 nu)
    (nd_noise : EuclideanSpace 𝕜 nd) : EuclideanSpace 𝕜 nd :=
  R.toEuclideanLin u + nd_noise

/-- Definitional unfolding of `dataObs`. -/
theorem dataObs_def {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (u : EuclideanSpace 𝕜 nu)
    (nd_noise : EuclideanSpace 𝕜 nd) :
    dataObs R u nd_noise = R.toEuclideanLin u + nd_noise :=
  rfl

/-- Multi-source noisy receiver data model `D = R U + N_d`. -/
@[expose] def matDataObs {nd nu ns : Type*} [Fintype nu]
    (R : Matrix nd nu 𝕜) (U : Matrix nu ns 𝕜) (Nd : Matrix nd ns 𝕜) : Matrix nd ns 𝕜 :=
  R * U + Nd

/-- Definitional unfolding of `matDataObs`. -/
theorem matDataObs_def {nd nu ns : Type*} [Fintype nu]
    (R : Matrix nd nu 𝕜) (U : Matrix nu ns 𝕜) (Nd : Matrix nd ns 𝕜) :
    matDataObs R U Nd = R * U + Nd :=
  rfl

/-- Single-source wave-equation residual `n_q = q - A(m) u`. -/
@[expose] noncomputable def waveEqResidual {nu : Type*} [Fintype nu] [DecidableEq nu]
    (A : Matrix nu nu 𝕜) (u q : EuclideanSpace 𝕜 nu) : EuclideanSpace 𝕜 nu :=
  q - A.toEuclideanLin u

/-- Definitional unfolding of `waveEqResidual`. -/
theorem waveEqResidual_def {nu : Type*} [Fintype nu] [DecidableEq nu]
    (A : Matrix nu nu 𝕜) (u q : EuclideanSpace 𝕜 nu) :
    waveEqResidual A u q = q - A.toEuclideanLin u :=
  rfl

/-- Perturbed wavefield `u = A(m)⁻¹ (q - n_q)` solving `q = A(m) u + n_q`. -/
@[expose] noncomputable def perturbedWavefield {nu : Type*} [Fintype nu] [DecidableEq nu]
    (A : Matrix nu nu 𝕜) (q nq : EuclideanSpace 𝕜 nu) : EuclideanSpace 𝕜 nu :=
  A⁻¹.toEuclideanLin (q - nq)

/-- Definitional unfolding of `perturbedWavefield`. -/
theorem perturbedWavefield_def {nu : Type*} [Fintype nu] [DecidableEq nu]
    (A : Matrix nu nu 𝕜) (q nq : EuclideanSpace 𝕜 nu) :
    perturbedWavefield A q nq = A⁻¹.toEuclideanLin (q - nq) :=
  rfl

/-- Multi-source wave-equation residual `N_q = Q - A(m) U`. -/
@[expose] def matWaveEqResidual {nu ns : Type*} [Fintype nu]
    (A : Matrix nu nu 𝕜) (U Q : Matrix nu ns 𝕜) : Matrix nu ns 𝕜 :=
  Q - A * U

/-- Definitional unfolding of `matWaveEqResidual`. -/
theorem matWaveEqResidual_def {nu ns : Type*} [Fintype nu]
    (A : Matrix nu nu 𝕜) (U Q : Matrix nu ns 𝕜) :
    matWaveEqResidual A U Q = Q - A * U :=
  rfl

/-- Multi-source perturbed wavefield `U = A(m)⁻¹ (Q - N_q)` solving `Q = A(m) U + N_q`. -/
@[expose] noncomputable def matPerturbedWavefield {nu ns : Type*} [Fintype nu] [DecidableEq nu]
    (A : Matrix nu nu 𝕜) (Q Nq : Matrix nu ns 𝕜) : Matrix nu ns 𝕜 :=
  A⁻¹ * (Q - Nq)

/-- Definitional unfolding of `matPerturbedWavefield`. -/
theorem matPerturbedWavefield_def {nu ns : Type*} [Fintype nu] [DecidableEq nu]
    (A : Matrix nu nu 𝕜) (Q Nq : Matrix nu ns 𝕜) :
    matPerturbedWavefield A Q Nq = A⁻¹ * (Q - Nq) :=
  rfl

/-- For invertible `A`, `perturbedWavefield A q nq` satisfies `A u + n_q = q`. -/
theorem perturbedWavefield_spec {nu : Type*} [Fintype nu] [DecidableEq nu]
    {A : Matrix nu nu 𝕜} (hA : IsUnit A) (q nq : EuclideanSpace 𝕜 nu) :
    A.toEuclideanLin (perturbedWavefield A q nq) + nq = q := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  rw [perturbedWavefield_def, ← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet (q - nq), sub_add_cancel]

/-- For invertible `A`, `q - A u = n_q` holds if and only if `u = A⁻¹ (q - n_q)`. -/
theorem waveEqResidual_eq_iff {nu : Type*} [Fintype nu] [DecidableEq nu]
    {A : Matrix nu nu 𝕜} (hA : IsUnit A) (u q nq : EuclideanSpace 𝕜 nu) :
    waveEqResidual A u q = nq ↔ u = perturbedWavefield A q nq := by
  constructor
  · intro h
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hAu : A.toEuclideanLin u = q - nq := by
      rw [waveEqResidual_def] at h
      rw [← h]
      abel
    rw [perturbedWavefield_def, ← hAu, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
      ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one,
      LinearMap.id_apply]
  · rintro rfl
    rw [waveEqResidual_def, sub_eq_iff_eq_add, add_comm]
    exact (perturbedWavefield_spec hA q nq).symm

/-- For invertible `A`, `matPerturbedWavefield A Q Nq` satisfies `A U + N_q = Q`. -/
theorem matPerturbedWavefield_spec {nu ns : Type*} [Fintype nu] [DecidableEq nu]
    {A : Matrix nu nu 𝕜} (hA : IsUnit A) (Q Nq : Matrix nu ns 𝕜) :
    A * matPerturbedWavefield A Q Nq + Nq = Q := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [matPerturbedWavefield_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet,
    Matrix.one_mul, sub_add_cancel]

/-- For invertible `A`, `Q - A U = N_q` holds if and only if `U = A⁻¹ (Q - N_q)`. -/
theorem matWaveEqResidual_eq_iff {nu ns : Type*} [Fintype nu] [DecidableEq nu]
    {A : Matrix nu nu 𝕜} (hA : IsUnit A) (U Q Nq : Matrix nu ns 𝕜) :
    matWaveEqResidual A U Q = Nq ↔ U = matPerturbedWavefield A Q Nq := by
  constructor
  · intro h
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hAU : A * U = Q - Nq := by
      rw [matWaveEqResidual_def] at h
      rw [← h]
      abel
    rw [matPerturbedWavefield_def, ← hAU, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet,
      Matrix.one_mul]
  · rintro rfl
    rw [matWaveEqResidual_def, sub_eq_iff_eq_add, add_comm]
    exact (matPerturbedWavefield_spec hA Q Nq).symm

/-- Eliminating `u = A(m)⁻¹ (q - n_q)` from `d = R u + n_d` yields
`d = F(m) q + n_d - F(m) n_q`. -/
theorem dataObs_perturbedWavefield {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (q nq : EuclideanSpace 𝕜 nu)
    (nd_noise : EuclideanSpace 𝕜 nd) :
    dataObs R (perturbedWavefield A q nq) nd_noise =
      (forwardOp R A).toEuclideanLin q + nd_noise - (forwardOp R A).toEuclideanLin nq := by
  rw [dataObs_def, perturbedWavefield_def, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, ← forwardOp_def, map_sub, sub_add_eq_add_sub]

/-- Multi-source wavefield elimination `R (A⁻¹ (Q - N_q)) + N_d = F(m) Q + N_d - F(m) N_q`. -/
theorem matDataObs_matPerturbedWavefield {nd nu ns : Type*} [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) (Q Nq : Matrix nu ns 𝕜)
    (Nd : Matrix nd ns 𝕜) :
    matDataObs R (matPerturbedWavefield A Q Nq) Nd =
      forwardOp R A * Q + Nd - forwardOp R A * Nq := by
  rw [matDataObs_def, matPerturbedWavefield_def, ← Matrix.mul_assoc, ← forwardOp_def,
    Matrix.mul_sub, sub_add_eq_add_sub]

end ProbabilisticModels

/-! ### 2. Gaussian marginal data distribution -/

section GaussianMarginal

/-- Pushing forward centered source noise `n_q ~ N(0, Σ_q)` along `n_q ↦ F(m) q - F(m) n_q`
yields `N(F(m) q, F(m) Σ_q F(m)ᵀ)`, matching the distribution of `F(m) q + F(m) n_q`. -/
theorem map_singleNoise_multivariateGaussian {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    {Sq : Matrix nu nu ℝ} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ) (q : EuclideanSpace ℝ nu) :
    (multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq).map
      (fun nq ↦ (forwardOp R A).toEuclideanLin q - (forwardOp R A).toEuclideanLin nq) =
    multivariateGaussian ((forwardOp R A).toEuclideanLin q)
      (forwardOp R A * Sq * (forwardOp R A)ᵀ) := by
  have hfun :
      (fun nq : EuclideanSpace ℝ nu ↦
        (forwardOp R A).toEuclideanLin q - (forwardOp R A).toEuclideanLin nq) =
      fun nq ↦ (-(forwardOp R A)).toEuclideanLin nq + (forwardOp R A).toEuclideanLin q := by
    ext nq i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sub_eq_neg_add]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hSq]
  simp [Matrix.neg_mul, Matrix.mul_neg]

private noncomputable def noiseCombineCLM {nd nu : Type*} [Fintype nd]
    [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ) :
    EuclideanSpace ℝ nd × EuclideanSpace ℝ nu →L[ℝ] EuclideanSpace ℝ nd :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ nd) (EuclideanSpace ℝ nu) -
    (forwardOp R A).toEuclideanLin.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ nd) (EuclideanSpace ℝ nu))

private lemma noiseCombineCLM_apply {nd nu : Type*} [Fintype nd]
    [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ)
    (p : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu) :
    noiseCombineCLM R A p = p.1 - (forwardOp R A).toEuclideanLin p.2 :=
  rfl

private lemma integral_id_prod_zero_multivariateGaussian {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd ℝ) (Sq : Matrix nu nu ℝ) :
    ∫ p : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu, p
      ∂((multivariateGaussian (0 : EuclideanSpace ℝ nd) Sd).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq)) = 0 := by
  let μd := multivariateGaussian (0 : EuclideanSpace ℝ nd) Sd
  let μq := multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq
  ext1
  · rw [fst_integral IsGaussian.integrable_id]
    have h1 : ∫ p : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu, p.1 ∂(μd.prod μq) =
        ∫ x : EuclideanSpace ℝ nd, x ∂((μd.prod μq).map Prod.fst) :=
      (integral_map (μ := μd.prod μq) (φ := Prod.fst) (f := id) (by fun_prop) (by fun_prop)).symm
    rw [h1, Measure.map_fst_prod, measure_univ, one_smul]
    exact integral_id_multivariateGaussian
  · rw [snd_integral IsGaussian.integrable_id]
    have h2 : ∫ p : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu, p.2 ∂(μd.prod μq) =
        ∫ y : EuclideanSpace ℝ nu, y ∂((μd.prod μq).map Prod.snd) :=
      (integral_map (μ := μd.prod μq) (φ := Prod.snd) (f := id) (by fun_prop) (by fun_prop)).symm
    rw [h2, Measure.map_snd_prod, measure_univ, one_smul]
    exact integral_id_multivariateGaussian

private lemma covarianceBilin_map_noiseCombineCLM {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd ℝ} (hSd : Sd.PosSemidef)
    {Sq : Matrix nu nu ℝ} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ) (q : EuclideanSpace ℝ nu) :
    covarianceBilin
        (((multivariateGaussian (0 : EuclideanSpace ℝ nd) Sd).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq)).map
          (noiseCombineCLM R A)) =
      covarianceBilin
        (multivariateGaussian ((forwardOp R A).toEuclideanLin q) (perturbedCov Sd R A Sq)) := by
  let μd := multivariateGaussian (0 : EuclideanSpace ℝ nd) Sd
  let μq := multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq
  let T := noiseCombineCLM R A
  ext x y
  rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
    covarianceBilin_multivariateGaussian (perturbedCov_posSemidef Sd R A Sq hSd hSq)]
  let X₁ : EuclideanSpace ℝ nd → ℝ := fun u ↦ ⟪x, u⟫
  let Y₁ : EuclideanSpace ℝ nd → ℝ := fun u ↦ ⟪y, u⟫
  let X₂ : EuclideanSpace ℝ nu → ℝ := fun v ↦ ⟪x, (forwardOp R A).toEuclideanLin v⟫
  let Y₂ : EuclideanSpace ℝ nu → ℝ := fun v ↦ ⟪y, (forwardOp R A).toEuclideanLin v⟫
  have hX₁ : MemLp X₁ 2 μd :=
    (innerSL ℝ x).comp_memLp' IsGaussian.memLp_two_id
  have hY₁ : MemLp Y₁ 2 μd :=
    (innerSL ℝ y).comp_memLp' IsGaussian.memLp_two_id
  have hX₂ : MemLp X₂ 2 μq :=
    ((innerSL ℝ x).comp
      (forwardOp R A).toEuclideanLin.toContinuousLinearMap).comp_memLp' IsGaussian.memLp_two_id
  have hY₂ : MemLp Y₂ 2 μq :=
    ((innerSL ℝ y).comp
      (forwardOp R A).toEuclideanLin.toContinuousLinearMap).comp_memLp' IsGaussian.memLp_two_id
  let X₁' : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu → ℝ := fun p ↦ X₁ p.1
  let X₂' : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu → ℝ := fun p ↦ X₂ p.2
  let Y₁' : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu → ℝ := fun p ↦ Y₁ p.1
  let Y₂' : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu → ℝ := fun p ↦ Y₂ p.2
  have hX₁' : MemLp X₁' 2 (μd.prod μq) := hX₁.comp_measurePreserving measurePreserving_fst
  have hX₂' : MemLp X₂' 2 (μd.prod μq) := hX₂.comp_measurePreserving measurePreserving_snd
  have hY₁' : MemLp Y₁' 2 (μd.prod μq) := hY₁.comp_measurePreserving measurePreserving_fst
  have hY₂' : MemLp Y₂' 2 (μd.prod μq) := hY₂.comp_measurePreserving measurePreserving_snd
  have hcompX : (fun z ↦ ⟪x, z⟫) ∘ T = fun p ↦ X₁' p - X₂' p := by
    funext p
    simp [X₁', X₂', X₁, X₂, T, noiseCombineCLM_apply, inner_sub_right]
  have hcompY : (fun z ↦ ⟪y, z⟫) ∘ T = fun p ↦ Y₁' p - Y₂' p := by
    funext p
    simp [Y₁', Y₂', Y₁, Y₂, T, noiseCombineCLM_apply, inner_sub_right]
  rw [hcompX, hcompY, covariance_fun_sub_fun_sub hX₁' hX₂' hY₁' hY₂']
  have hcross1 : cov[X₁', Y₂'; μd.prod μq] = 0 :=
    covariance_fst_snd_prod hX₁ hY₂
  have hcross2 : cov[X₂', Y₁'; μd.prod μq] = 0 := by
    rw [covariance_comm]
    exact covariance_fst_snd_prod hY₁ hX₂
  have hterm1 : cov[X₁', Y₁'; μd.prod μq] = x ⬝ᵥ Sd *ᵥ y := by
    have h1 : cov[X₁', Y₁'; μd.prod μq] = cov[X₁, Y₁; (μd.prod μq).map Prod.fst] := by
      rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
      rfl
    rw [h1, Measure.map_fst_prod, measure_univ, one_smul,
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hSd]
  have hterm2 : cov[X₂', Y₂'; μd.prod μq] =
      x ⬝ᵥ (forwardOp R A * Sq * (forwardOp R A)ᵀ) *ᵥ y := by
    have h2 : cov[X₂', Y₂'; μd.prod μq] = cov[X₂, Y₂; (μd.prod μq).map Prod.snd] := by
      rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
      rfl
    rw [h2, Measure.map_snd_prod, measure_univ, one_smul]
    exact TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      0 hSq (forwardOp R A) (forwardOp R A) x y
  rw [hcross1, hcross2, hterm1, hterm2, perturbedCov_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.add_mulVec, dotProduct_add]
  ring

/-- For independent zero-mean Gaussian receiver and source noises
`(n_d, n_q) ~ N(0, Σ_d) ⊗ N(0, Σ_q)`, the reduced data vector `d = F(m) q + n_d - F(m) n_q`
follows the Gaussian law `N(F(m) q, Σ̃_d(m))` with `Σ̃_d(m) = Σ_d + F(m) Σ_q F(m)ᵀ`. -/
theorem map_dataObs_multivariateGaussian {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd ℝ} (hSd : Sd.PosSemidef)
    {Sq : Matrix nu nu ℝ} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ) (q : EuclideanSpace ℝ nu) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ nd) Sd).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq)).map
      (fun p ↦ (forwardOp R A).toEuclideanLin q + p.1 - (forwardOp R A).toEuclideanLin p.2) =
    multivariateGaussian ((forwardOp R A).toEuclideanLin q) (perturbedCov Sd R A Sq) := by
  let μd := multivariateGaussian (0 : EuclideanSpace ℝ nd) Sd
  let μq := multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq
  let T := noiseCombineCLM R A
  let c := (forwardOp R A).toEuclideanLin q
  have h_map :
      (μd.prod μq).map
        (fun p ↦ c + p.1 - (forwardOp R A).toEuclideanLin p.2) =
      ((μd.prod μq).map T).map (fun y ↦ c + y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (fun f ↦ (μd.prod μq).map f) ?_
    funext p
    simp only [Function.comp_apply, T, noiseCombineCLM_apply, c]
    abel
  rw [h_map]
  apply IsGaussian.ext
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [id_eq]
    rw [integral_id_multivariateGaussian]
    calc
      ∫ y, c + y ∂(μd.prod μq).map T =
          (∫ _y, c ∂(μd.prod μq).map T) + ∫ y, y ∂(μd.prod μq).map T :=
        integral_add (integrable_const c) IsGaussian.integrable_id
      _ = c + T (∫ p, p ∂μd.prod μq) := by
        rw [T.integral_id_map IsGaussian.integrable_id, integral_const]
        simp
      _ = c := by
        rw [integral_id_prod_zero_multivariateGaussian Sd Sq, map_zero, add_zero]
  · rw [covarianceBilin_map_const_add]
    exact covarianceBilin_map_noiseCombineCLM hSd hSq R A q

/-- Pushforward of independent zero-mean Gaussian noise `(n_d, n_q) ~ N(0, Σ_d) ⊗ N(0, Σ_q)`
under the eliminated observation map `(n_d, n_q) ↦ dataObs R (perturbedWavefield A q n_q) n_d`
equals `N(F(m) q, Σ̃_d(m))`. -/
theorem map_dataObs_perturbedWavefield_multivariateGaussian {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd ℝ} (hSd : Sd.PosSemidef)
    {Sq : Matrix nu nu ℝ} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ) (q : EuclideanSpace ℝ nu) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ nd) Sd).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ nu) Sq)).map
      (fun p ↦ dataObs R (perturbedWavefield A q p.2) p.1) =
    multivariateGaussian ((forwardOp R A).toEuclideanLin q) (perturbedCov Sd R A Sq) := by
  have hfun :
      (fun p : EuclideanSpace ℝ nd × EuclideanSpace ℝ nu ↦
        dataObs R (perturbedWavefield A q p.2) p.1) =
      fun p ↦ (forwardOp R A).toEuclideanLin q + p.1 - (forwardOp R A).toEuclideanLin p.2 := by
    funext p
    exact dataObs_perturbedWavefield R A q p.2 p.1
  rw [hfun, map_dataObs_multivariateGaussian hSd hSq R A q]

end GaussianMarginal

/-! ### 3. WRI MAP objective and Gaussian log-likelihood -/

section WRIObjective

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Single-source WRI maximum a posteriori objective
`f(m) = (1/2) ‖r(m)‖²_{Σ̃_d(m)}`. -/
@[expose] noncomputable def wriObjective {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq) (dataResidual d R A q)

/-- Definitional unfolding of `wriObjective`. -/
theorem wriObjective_def {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) :
    wriObjective Sd R A Sq d q =
      (1 / 2 : ℝ) * weightedNormSq (perturbedCov Sd R A Sq) (dataResidual d R A q) :=
  rfl

/-- Multi-source WRI MAP objective `(1/2) ∑_s ‖r_s(m)‖²_{Σ̃_d(m)}`. -/
@[expose] noncomputable def matWriObjective {nd nu ns : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu] [Fintype ns]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : Matrix nd ns 𝕜) (q : Matrix nu ns 𝕜) : ℝ :=
  (1 / 2 : ℝ) * matWeightedNormSq (perturbedCov Sd R A Sq) (matDataResidual d R A q)

/-- Definitional unfolding of `matWriObjective`. -/
theorem matWriObjective_def {nd nu ns : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu] [Fintype ns]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : Matrix nd ns 𝕜) (q : Matrix nu ns 𝕜) :
    matWriObjective Sd R A Sq d q =
      (1 / 2 : ℝ) * matWeightedNormSq (perturbedCov Sd R A Sq) (matDataResidual d R A q) :=
  rfl

/-- Nonnegativity of `wriObjective` when `Sd` and `Sq` are positive semidefinite. -/
theorem wriObjective_nonneg {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd 𝕜} (hSd : Sd.PosSemidef)
    {Sq : Matrix nu nu 𝕜} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) :
    0 ≤ wriObjective Sd R A Sq d q :=
  mul_nonneg (by positivity) (weightedNormSq_nonneg (perturbedCov_posSemidef Sd R A Sq hSd hSq) _)

/-- When `Sd` is positive definite and `Sq` is positive semidefinite, `wriObjective` vanishes
if and only if the data residual vanishes. -/
theorem wriObjective_eq_zero_iff {nd nu : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd 𝕜} (hSd : Sd.PosDef)
    {Sq : Matrix nu nu 𝕜} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : EuclideanSpace 𝕜 nd) (q : EuclideanSpace 𝕜 nu) :
    wriObjective Sd R A Sq d q = 0 ↔ dataResidual d R A q = 0 := by
  rw [wriObjective_def, mul_eq_zero, or_iff_right (by norm_num),
    weightedNormSq_eq_zero_iff (perturbedCov_posDef Sd R A Sq hSd hSq)]

/-- Multi-source WRI objective decomposes as the sum of single-source WRI objectives. -/
theorem matWriObjective_eq_sum {nd nu ns : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu] [Fintype ns]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (d : Matrix nd ns 𝕜) (q : Matrix nu ns 𝕜) :
    matWriObjective Sd R A Sq d q =
      ∑ s : ns, wriObjective Sd R A Sq
        (WithLp.toLp 2 (fun i ↦ d i s)) (WithLp.toLp 2 (fun j ↦ q j s)) := by
  rw [matWriObjective_def, matWeightedNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [matDataResidual_col, wriObjective_def]

/-- Nonnegativity of `matWriObjective` when `Sd` and `Sq` are positive semidefinite. -/
theorem matWriObjective_nonneg {nd nu ns : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu] [Fintype ns]
    {Sd : Matrix nd nd 𝕜} (hSd : Sd.PosSemidef)
    {Sq : Matrix nu nu 𝕜} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (d : Matrix nd ns 𝕜) (q : Matrix nu ns 𝕜) :
    0 ≤ matWriObjective Sd R A Sq d q :=
  mul_nonneg (by positivity)
    (matWeightedNormSq_nonneg (perturbedCov_posSemidef Sd R A Sq hSd hSq) _)

/-- Exact Gaussian density evaluation at data `d` in terms of `wriObjective`. -/
theorem multivariateGaussianPDFReal_data_eq {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd ℝ) (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ)
    (Sq : Matrix nu nu ℝ) (d : EuclideanSpace ℝ nd) (q : EuclideanSpace ℝ nu) :
    TauCeti.Probability.multivariateGaussianPDFReal
        ((forwardOp R A).toEuclideanLin q) (perturbedCov Sd R A Sq) d =
      (2 * Real.pi) ^ (-(Fintype.card nd : ℝ) / 2) *
        (perturbedCov Sd R A Sq).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-wriObjective Sd R A Sq d q) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, wriObjective_def, weightedNormSq_def,
    dataResidual_def, RCLike.re_to_real]
  ring

/-- Log-likelihood relation showing that minimizing `wriObjective` maximizes the Gaussian
log-density `log p(d | m)` for fixed covariance `Σ̃_d(m)`. -/
theorem log_multivariateGaussianPDFReal_data_eq {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    {Sd : Matrix nd nd ℝ} (hSd : Sd.PosDef)
    {Sq : Matrix nu nu ℝ} (hSq : Sq.PosSemidef)
    (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ)
    (d : EuclideanSpace ℝ nd) (q : EuclideanSpace ℝ nu) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        ((forwardOp R A).toEuclideanLin q) (perturbedCov Sd R A Sq) d) =
      (-(Fintype.card nd : ℝ) / 2) * Real.log (2 * Real.pi) +
        (-(1 : ℝ) / 2) * Real.log (perturbedCov Sd R A Sq).det -
        wriObjective Sd R A Sq d q := by
  have hdet : 0 < (perturbedCov Sd R A Sq).det :=
    (perturbedCov_posDef Sd R A Sq hSd hSq).det_pos
  rw [multivariateGaussianPDFReal_data_eq,
    Real.log_mul (mul_ne_zero (by positivity) (by positivity)) (Real.exp_ne_zero _),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
  ring

end WRIObjective

end Papers.arxiv_2112_10550
