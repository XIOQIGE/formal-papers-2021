module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.BeamformingOptimization
public import Papers.arxiv_2105_03636.FairRiFe
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Complex Gaussian Randomization, Covariance Recovery, and Multi-Draw Selection

This module formalizes under standard Lean axioms the complex Gaussian randomization analysis,
canonical `CFC.sqrt` and `ProbabilityTheory.complexScalarRayleighLaw` bridges, and finite
multi-draw selection step for `arXiv:2105.03636v1`.

## Main declarations

- `Papers.arxiv_2105_03636.posSemidefSqrt_eq_cfc_sqrt`,
  `Papers.arxiv_2105_03636.cfcSqrt_mul_conjTranspose`,
  `Papers.arxiv_2105_03636.map_cfcSqrt_properComplexGaussianMeasure`,
  `Papers.arxiv_2105_03636.hasLaw_cfcSqrt_properComplexGaussianMeasure`: identification of
  `posSemidefSqrt hPSD` with `CFC.sqrt ΘBar`, exact factorization, and linear transport of
  $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ to $\mathcal{CN}(\mathbf{0},
  \overline{\boldsymbol{\Theta}})$.
- `Papers.arxiv_2105_03636.integral_properComplexGaussianMeasure_mul_star`,
  `Papers.arxiv_2105_03636.integral_properComplexGaussianMeasure_one_mul_star`,
  `Papers.arxiv_2105_03636.integral_cfcSqrt_gaussianRand_cov_eq`,
  `Papers.arxiv_2105_03636.integral_gaussianRand_cov_eq`,
  `Papers.arxiv_2105_03636.integral_risObjectiveVec_gaussianRand_eq_risObjectiveMat`,
  `Papers.arxiv_2105_03636.integral_risObjectiveVec_posSemidefSqrt_eq_risObjectiveMat`: exact
  covariance and expected quadratic objective recovery under Gaussian randomization.
- `Papers.arxiv_2105_03636.integral_norm_sq_properComplexGaussianMeasure_one`,
  `Papers.arxiv_2105_03636.integral_norm_sq_complexGaussianNoise`,
  `Papers.arxiv_2105_03636.snr_eq_signalPower_div_noisePower`,
  `Papers.arxiv_2105_03636.snr_eq_hasLaw_signalPower_div_noisePower`,
  `Papers.arxiv_2105_03636.integral_norm_sq_complexScalarRayleighLaw`,
  `Papers.arxiv_2105_03636.snr_eq_complexScalarRayleighLaw_signalPower_div_noisePower`: scalar
  receiver noise power $\mathbb{E}[|n|^2] = \sigma_n^2$ and baseband SNR moment links via
  `ProbabilityTheory.complexScalarRayleighLaw`.
- `Papers.arxiv_2105_03636.bestGaussianRandRISVec`,
  `Papers.arxiv_2105_03636.bestGaussianRandRISVec_def`,
  `Papers.arxiv_2105_03636.isPassiveRISVec_bestGaussianRandRISVec`,
  `Papers.arxiv_2105_03636.le_sampledWorstObjVec_bestGaussianRandRISVec`,
  `Papers.arxiv_2105_03636.sampledWorstObjVec_bestGaussianRandRISVec_le_sSup_sdr`: multi-draw
  Gaussian randomization selection over $K \ge 1$ draws, passive feasibility, optimality across the
  sampled pool, and SDR upper bound.

## Source correspondence

- Section III & Section IV.B (`main.tex:358–360, 385, 464, 480, 512, 522`): proper complex
  Gaussian noise and randomization draws, covariance factorization, expected quadratic objective
  recovery, and multi-draw Gaussian randomization selection in Algorithm 1 Step 4 and Algorithm 2
  Step 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

/-! ### Canonical `CFC.sqrt` identification and proper complex Gaussian randomization -/

section ComplexGaussianRandomization

/-- The spectral square root `posSemidefSqrt hPSD` coincides with `CFC.sqrt ΘBar`. -/
theorem posSemidefSqrt_eq_cfc_sqrt {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    posSemidefSqrt hPSD = CFC.sqrt ΘBar := by
  have hS_psd : (posSemidefSqrt hPSD).PosSemidef := posSemidef_posSemidefSqrt hPSD
  have hS_sq : posSemidefSqrt hPSD * posSemidefSqrt hPSD = ΘBar := by
    have hmul := posSemidefSqrt_mul_conjTranspose hPSD
    rwa [(isHermitian_posSemidefSqrt hPSD).eq] at hmul
  exact ((CFC.sqrt_eq_iff ΘBar (posSemidefSqrt hPSD)
    (Matrix.nonneg_iff_posSemidef.mpr hPSD)
    (Matrix.nonneg_iff_posSemidef.mpr hS_psd)).mpr hS_sq).symm

/-- Exact covariance factorization $(\mathrm{CFC.sqrt}\,\overline{\boldsymbol{\Theta}})
(\mathrm{CFC.sqrt}\,\overline{\boldsymbol{\Theta}})^{\mathrm{H}} = \overline{\boldsymbol{\Theta}}$
for any positive semidefinite complex matrix $\overline{\boldsymbol{\Theta}}$. -/
theorem cfcSqrt_mul_conjTranspose {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    CFC.sqrt ΘBar * (CFC.sqrt ΘBar)ᴴ = ΘBar := by
  rw [← posSemidefSqrt_eq_cfc_sqrt hPSD]
  exact posSemidefSqrt_mul_conjTranspose hPSD

/-- Linear transport of the standard isotropic proper complex Gaussian
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ by `CFC.sqrt ΘBar` yields
$\mathcal{CN}(\mathbf{0}, \overline{\boldsymbol{\Theta}})$. -/
theorem map_cfcSqrt_properComplexGaussianMeasure {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (fun ξ ↦ CFC.sqrt ΘBar *ᵥ ξ) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ΘBar := by
  have h := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin N → ℂ) Matrix.PosSemidef.one (CFC.sqrt ΘBar) (0 : Fin N → ℂ)
  rw [Matrix.mulVec_zero, add_zero, Matrix.mul_one, cfcSqrt_mul_conjTranspose hPSD] at h
  simpa only [add_zero] using h

/-- Random-vector form of Gaussian randomization: if $\boldsymbol{\xi} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$, then $(\mathrm{CFC.sqrt}\,\overline{\boldsymbol{\Theta}})
\boldsymbol{\xi} \sim \mathcal{CN}(\mathbf{0}, \overline{\boldsymbol{\Theta}})$. -/
theorem hasLaw_cfcSqrt_properComplexGaussianMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → Fin N → ℂ}
    (hξ : HasLaw ξ (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef) :
    HasLaw (fun ω ↦ CFC.sqrt ΘBar *ᵥ ξ ω)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ΘBar) P := by
  have h := hξ.affine_properComplexGaussianMeasure Matrix.PosSemidef.one (CFC.sqrt ΘBar) 0
  rw [Matrix.mulVec_zero, add_zero, Matrix.mul_one, cfcSqrt_mul_conjTranspose hPSD] at h
  simpa only [add_zero] using h

private theorem memLp_eval_multivariateGaussian_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (u : κ) :
    MemLp (fun x : EuclideanSpace ℝ κ ↦ x u) 2 (multivariateGaussian 0 S) := by
  have h2 : MemLp (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) 2 (multivariateGaussian 0 S) :=
    IsGaussian.memLp_two_id
  simpa using h2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj (𝕜 := ℝ) u)

private theorem integral_mul_multivariateGaussian_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (u v : κ) :
    ∫ x : EuclideanSpace ℝ κ, x u * x v ∂(multivariateGaussian 0 S) = S u v := by
  have hcov := covariance_eval_multivariateGaussian (μ := 0) hS u v
  have hu0 : ∫ x : EuclideanSpace ℝ κ, x u ∂(multivariateGaussian 0 S) = 0 := by
    simp [TauCeti.Probability.integral_eval_multivariateGaussian]
  have hv0 : ∫ x : EuclideanSpace ℝ κ, x v ∂(multivariateGaussian 0 S) = 0 := by
    simp [TauCeti.Probability.integral_eval_multivariateGaussian]
  rw [covariance, hu0, hv0] at hcov
  simpa using hcov

/-- Exact covariance matrix recovery for a centered proper complex Gaussian law:
$\mathbb{E}[z_k z_\ell^*] = C_{k\ell}$ for any positive semidefinite complex covariance `C`. -/
theorem integral_properComplexGaussianMeasure_mul_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (k ℓ : ι) :
    ∫ z, z k * star (z ℓ)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) C) = C k ℓ := by
  set S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := TauCeti.Probability.complexGaussianRealCovariance C
  have hSR : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).mpr hC
  have hm0 : TauCeti.complexToRealEuclidean ι (0 : ι → ℂ) = 0 := map_zero _
  set μR : Measure (EuclideanSpace ℝ (ι ⊕ ι)) := multivariateGaussian 0 S
  rw [TauCeti.Probability.properComplexGaussianMeasure_def, hm0,
    integral_map (by fun_prop) (by fun_prop)]
  have hdecomp : ∀ x : EuclideanSpace ℝ (ι ⊕ ι),
      (TauCeti.complexToRealEuclidean ι).symm x k *
        star ((TauCeti.complexToRealEuclidean ι).symm x ℓ) =
      ((x (Sum.inl k) * x (Sum.inl ℓ) + x (Sum.inr k) * x (Sum.inr ℓ) : ℝ) : ℂ) +
        ((x (Sum.inr k) * x (Sum.inl ℓ) - x (Sum.inl k) * x (Sum.inr ℓ) : ℝ) : ℂ) *
          Complex.I := by
    intro x
    simp only [TauCeti.complexToRealEuclidean_symm_apply, star_add, star_mul',
      RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hdecomp]
  have hint_prod : ∀ u v : ι ⊕ ι,
      Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x u * x v) μR := fun u v ↦
    (memLp_eval_multivariateGaussian_zero S u).integrable_mul
      (memLp_eval_multivariateGaussian_zero S v)
  have hint_re :
      Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        ((x (Sum.inl k) * x (Sum.inl ℓ) + x (Sum.inr k) * x (Sum.inr ℓ) : ℝ) : ℂ)) μR :=
    Complex.ofRealCLM.integrable_comp ((hint_prod _ _).add (hint_prod _ _))
  have hint_im :
      Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        ((x (Sum.inr k) * x (Sum.inl ℓ) - x (Sum.inl k) * x (Sum.inr ℓ) : ℝ) : ℂ)) μR :=
    Complex.ofRealCLM.integrable_comp ((hint_prod _ _).sub (hint_prod _ _))
  rw [integral_add hint_re (hint_im.mul_const Complex.I), integral_mul_const]
  have hre_int :
      ∫ x : EuclideanSpace ℝ (ι ⊕ ι),
        ((x (Sum.inl k) * x (Sum.inl ℓ) + x (Sum.inr k) * x (Sum.inr ℓ) : ℝ) : ℂ) ∂μR =
      ((∫ x : EuclideanSpace ℝ (ι ⊕ ι),
        x (Sum.inl k) * x (Sum.inl ℓ) + x (Sum.inr k) * x (Sum.inr ℓ) ∂μR : ℝ) : ℂ) :=
    integral_ofReal
  have him_int :
      ∫ x : EuclideanSpace ℝ (ι ⊕ ι),
        ((x (Sum.inr k) * x (Sum.inl ℓ) - x (Sum.inl k) * x (Sum.inr ℓ) : ℝ) : ℂ) ∂μR =
      ((∫ x : EuclideanSpace ℝ (ι ⊕ ι),
        x (Sum.inr k) * x (Sum.inl ℓ) - x (Sum.inl k) * x (Sum.inr ℓ) ∂μR : ℝ) : ℂ) :=
    integral_ofReal
  rw [hre_int, him_int,
    integral_add (hint_prod _ _) (hint_prod _ _),
    integral_sub (hint_prod _ _) (hint_prod _ _),
    integral_mul_multivariateGaussian_zero hSR,
    integral_mul_multivariateGaussian_zero hSR,
    integral_mul_multivariateGaussian_zero hSR,
    integral_mul_multivariateGaussian_zero hSR]
  simp only [S, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
    TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
    TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
    TauCeti.Probability.complexGaussianRealCovariance_inl_inr]
  have hre_sum : (C k ℓ).re / 2 + (C k ℓ).re / 2 = (C k ℓ).re := by ring
  have him_sub : (C k ℓ).im / 2 - -(C k ℓ).im / 2 = (C k ℓ).im := by ring
  rw [hre_sum, him_sub]
  exact Complex.re_add_im (C k ℓ)

/-- Orthonormality of the coordinate covariance of the standard isotropic proper complex
Gaussian $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$: $\mathbb{E}[\xi_i \xi_j^*] = \delta_{ij}$. -/
theorem integral_properComplexGaussianMeasure_one_mul_star {N : ℕ} (i j : Fin N) :
    ∫ ξ, ξ i * star (ξ j)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) =
      if i = j then 1 else 0 := by
  rw [integral_properComplexGaussianMeasure_mul_star Matrix.PosSemidef.one i j, Matrix.one_apply]

/-- Exact covariance recovery for Gaussian randomization written directly with `CFC.sqrt ΘBar`:
$\mathbb{E}[(\mathrm{CFC.sqrt}\,\overline{\boldsymbol{\Theta}}\,\boldsymbol{\xi})_k
(\mathrm{CFC.sqrt}\,\overline{\boldsymbol{\Theta}}\,\boldsymbol{\xi})_\ell^*] =
[\overline{\mathbf{\Theta}}]_{k\ell}$. -/
theorem integral_cfcSqrt_gaussianRand_cov_eq {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) (k ℓ : Fin N) :
    ∫ ξ, (CFC.sqrt ΘBar *ᵥ ξ) k * star ((CFC.sqrt ΘBar *ᵥ ξ) ℓ)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) = ΘBar k ℓ := by
  have hmap :
      ∫ ξ, (CFC.sqrt ΘBar *ᵥ ξ) k * star ((CFC.sqrt ΘBar *ᵥ ξ) ℓ)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) =
      ∫ z : Fin N → ℂ, z k * star (z ℓ)
        ∂((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
          (fun ξ ↦ CFC.sqrt ΘBar *ᵥ ξ)) :=
    (integral_map
      (by fun_prop : Continuous (fun ξ : Fin N → ℂ ↦ CFC.sqrt ΘBar *ᵥ ξ)).aemeasurable
      (by fun_prop : Continuous (fun z : Fin N → ℂ ↦ z k * star (z ℓ))).aestronglyMeasurable).symm
  rw [hmap, map_cfcSqrt_properComplexGaussianMeasure hPSD,
    integral_properComplexGaussianMeasure_mul_star hPSD k ℓ]

/-- Exact covariance recovery for Gaussian randomization with `posSemidefSqrt hPSD`:
$\mathbb{E}[(\mathbf{L}\boldsymbol{\xi})_k (\mathbf{L}\boldsymbol{\xi})_\ell^*] =
[\overline{\mathbf{\Theta}}]_{k\ell}$. -/
theorem integral_gaussianRand_cov_eq {N : ℕ} {ΘBar : Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ΘBar.PosSemidef) (k ℓ : Fin N) :
    ∫ ξ, (posSemidefSqrt hPSD *ᵥ ξ) k * star ((posSemidefSqrt hPSD *ᵥ ξ) ℓ)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) = ΘBar k ℓ := by
  rw [posSemidefSqrt_eq_cfc_sqrt hPSD]
  exact integral_cfcSqrt_gaussianRand_cov_eq hPSD k ℓ

private theorem integrable_properComplexGaussian_mul_star {N : ℕ}
    {C : Matrix (Fin N) (Fin N) ℂ} (k ℓ : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦ z k * star (z ℓ))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) C) := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) C
  have h2 : MemLp (id : (Fin N → ℂ) → (Fin N → ℂ)) 2 μ := IsGaussian.memLp_two_id
  have hcoord : ∀ j : Fin N, MemLp (fun z : Fin N → ℂ ↦ z j) 2 μ := fun j ↦ by
    simpa using h2.continuousLinearMap_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j)
  have hℓ : MemLp (fun z : Fin N → ℂ ↦ star (z ℓ)) 2 μ :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hcoord ℓ)
  exact (hcoord k).integrable_mul hℓ

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ⟨hint, hEq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a t)).add hint,
      by rw [integral_add (hf a (Finset.mem_insert_self a t)) hint, hEq]⟩

/-- Exact expected quadratic objective recovery under Gaussian randomization: for
$\boldsymbol{\xi} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ and $\boldsymbol{z} =
\mathrm{CFC.sqrt}(\overline{\boldsymbol{\Theta}})\boldsymbol{\xi}$,
$\mathbb{E}[\mathrm{risObjectiveVec}(\boldsymbol{q}, \boldsymbol{w}, \widetilde{\boldsymbol{A}},
\boldsymbol{z})] = \mathrm{risObjectiveMat}(\boldsymbol{q}, \boldsymbol{w},
\widetilde{\boldsymbol{A}}, \overline{\boldsymbol{\Theta}})$. -/
theorem integral_risObjectiveVec_gaussianRand_eq_risObjectiveMat {N : ℕ}
    (q w : EuclideanSpace ℝ (Fin 3)) (A_tilde : Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef) :
    ∫ ξ, risObjectiveVec q w A_tilde (CFC.sqrt ΘBar *ᵥ ξ)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) =
      risObjectiveMat q w A_tilde ΘBar := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  set L : Matrix (Fin N) (Fin N) ℂ := CFC.sqrt ΘBar
  have hexpand : ∀ ξ : Fin N → ℂ,
      (dotProduct (L *ᵥ ξ) (A_tilde *ᵥ star (L *ᵥ ξ))).re =
        ∑ k : Fin N, ∑ ℓ : Fin N, (A_tilde k ℓ * ((L *ᵥ ξ) k * star ((L *ᵥ ξ) ℓ))).re := by
    intro ξ
    have hdp : dotProduct (L *ᵥ ξ) (A_tilde *ᵥ star (L *ᵥ ξ)) =
        ∑ k : Fin N, ∑ ℓ : Fin N, A_tilde k ℓ * ((L *ᵥ ξ) k * star ((L *ᵥ ξ) ℓ)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
    rw [hdp, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Complex.re_sum _ _
  have hint_prod : ∀ k ℓ : Fin N,
      Integrable (fun ξ : Fin N → ℂ ↦ (L *ᵥ ξ) k * star ((L *ᵥ ξ) ℓ)) μ := by
    intro k ℓ
    exact
      (integrable_map_measure
        (by fun_prop : Continuous (fun z : Fin N → ℂ ↦ z k * star (z ℓ))).aestronglyMeasurable
        (by fun_prop : Continuous (fun ξ : Fin N → ℂ ↦ L *ᵥ ξ)).aemeasurable).mp
        (by rw [map_cfcSqrt_properComplexGaussianMeasure hPSD]
            exact integrable_properComplexGaussian_mul_star k ℓ)
  have hint_term : ∀ k ℓ : Fin N,
      Integrable (fun ξ : Fin N → ℂ ↦ (A_tilde k ℓ * ((L *ᵥ ξ) k * star ((L *ᵥ ξ) ℓ))).re) μ :=
    fun k ℓ ↦ Complex.reCLM.integrable_comp ((hint_prod k ℓ).const_mul (A_tilde k ℓ))
  simp_rw [risObjectiveVec_def, integral_div, hexpand]
  rw [(integral_finset_sum_real Finset.univ fun k _ ↦
    (integral_finset_sum_real Finset.univ fun ℓ _ ↦ hint_term k ℓ).1).2]
  have hinner : ∀ k ℓ : Fin N,
      (∫ ξ, (A_tilde k ℓ * ((L *ᵥ ξ) k * star ((L *ᵥ ξ) ℓ))).re ∂μ) =
        (A_tilde k ℓ * ΘBar k ℓ).re := by
    intro k ℓ
    have hcomm := Complex.reCLM.integral_comp_comm ((hint_prod k ℓ).const_mul (A_tilde k ℓ))
    change ∫ ξ, Complex.reCLM (A_tilde k ℓ * ((L *ᵥ ξ) k * star ((L *ᵥ ξ) ℓ))) ∂μ = _
    rw [hcomm, integral_const_mul, integral_cfcSqrt_gaussianRand_cov_eq hPSD k ℓ]
    rfl
  simp_rw [fun k ↦ (integral_finset_sum_real Finset.univ fun ℓ _ ↦ hint_term k ℓ).2, hinner]
  rw [risObjectiveMat_def]
  congr 1
  have htrace :
      (Matrix.trace (A_tilde.map star * ΘBar)).re =
        ∑ k : Fin N, ∑ ℓ : Fin N, (A_tilde k ℓ * ΘBar k ℓ).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Complex.conj_re, ← RCLike.star_def, star_mul', star_star, hPSD.isHermitian.apply k ℓ]
  exact htrace.symm

/-- Expected squared norm $\mathbb{E}[|w_0|^2] = \sigma_n^2$ for a $1$-dimensional centered
proper complex Gaussian vector $\boldsymbol{w} \sim \mathcal{CN}(0, \sigma_n^2 \mathbf{I}_1)$. -/
theorem integral_norm_sq_properComplexGaussianMeasure_one (σnSq : ℝ≥0) :
    ∫ w, ‖w 0‖ ^ 2
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (((σnSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = (σnSq : ℝ) := by
  set C : Matrix (Fin 1) (Fin 1) ℂ := ((σnSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hC : C.PosSemidef := Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr σnSq.coe_nonneg)
  have hpt : ∀ w : Fin 1 → ℂ, ‖w 0‖ ^ 2 = (w 0 * star (w 0)).re := fun w ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hpt]
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrable_properComplexGaussian_mul_star (C := C) 0 0)
  change ∫ w : Fin 1 → ℂ, Complex.reCLM (w 0 * star (w 0)) ∂_ = _
  rw [hcomm, integral_properComplexGaussianMeasure_mul_star hC 0 0]
  simp [C]

/-- Expected receiver noise power $\mathbb{E}[|n|^2] = \sigma_n^2$ for scalar circularly
symmetric complex Gaussian noise $n \sim \mathcal{CN}(0, \sigma_n^2)$ realized as the
first-coordinate pushforward of `properComplexGaussianMeasure (0 : Fin 1 → ℂ) (σnSq • 1)`. -/
theorem integral_norm_sq_complexGaussianNoise (σnSq : ℝ≥0) :
    ∫ n, ‖n‖ ^ 2
      ∂((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (((σnSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map
        (fun w : Fin 1 → ℂ ↦ w 0)) = (σnSq : ℝ) := by
  rw [integral_map
    (by fun_prop : Continuous (fun w : Fin 1 → ℂ ↦ w 0)).aemeasurable
    (by fun_prop : Continuous (fun n : ℂ ↦ ‖n‖ ^ 2)).aestronglyMeasurable,
    integral_norm_sq_properComplexGaussianMeasure_one σnSq]

/-- Baseband SNR moment link: for any symbol law `μs` with unit second moment
`∫ s, ‖s‖ ^ 2 ∂μs = 1` and canonical scalar proper complex Gaussian receiver noise
$n \sim \mathcal{CN}(0, \sigma_n^2)$, the ratio of expected received signal power to expected
noise power equals `snr h Θ G v σnSq`. -/
theorem snr_eq_signalPower_div_noisePower {N M : ℕ} (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ)
    (σnSq : ℝ≥0) {μs : Measure ℂ} (hμs : ∫ s, ‖s‖ ^ 2 ∂μs = 1) :
    (∫ s, ‖effectiveChannel h Θ G v * s‖ ^ 2 ∂μs) /
      (∫ n, ‖n‖ ^ 2
        ∂((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          (((σnSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map
          (fun w : Fin 1 → ℂ ↦ w 0))) =
      snr h Θ G v (σnSq : ℝ) := by
  simp_rw [norm_mul, mul_pow, integral_const_mul, hμs, mul_one,
    integral_norm_sq_complexGaussianNoise, snr_def]

/-- Random-variable form of the baseband SNR moment link: for any unit-second-moment symbol
random variable `s` and proper complex Gaussian noise random variable `n` with law
$\mathcal{CN}(0, \sigma_n^2)$, the ratio of expected received signal power to expected noise power
equals `snr h Θ G v σnSq`. -/
theorem snr_eq_hasLaw_signalPower_div_noisePower {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) (σnSq : ℝ≥0)
    {s n : Ω → ℂ} (hs : ∫ ω, ‖s ω‖ ^ 2 ∂P = 1)
    (hn : HasLaw n
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (((σnSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map
        (fun w : Fin 1 → ℂ ↦ w 0)) P) :
    (∫ ω, ‖effectiveChannel h Θ G v * s ω‖ ^ 2 ∂P) / (∫ ω, ‖n ω‖ ^ 2 ∂P) =
      snr h Θ G v (σnSq : ℝ) := by
  have hnoise : ∫ ω, ‖n ω‖ ^ 2 ∂P = (σnSq : ℝ) := by
    rw [← integral_map hn.aemeasurable
      (by fun_prop : Continuous (fun x : ℂ ↦ ‖x‖ ^ 2)).aestronglyMeasurable,
      hn.map_eq, integral_norm_sq_complexGaussianNoise]
  simp_rw [norm_mul, mul_pow, integral_const_mul, hs, mul_one, hnoise, snr_def]

/-- Expected receiver noise power $\mathbb{E}[|n|^2] = \sigma_n^2$ for the canonical
`ProbabilityTheory.complexScalarRayleighLaw` carrier. -/
theorem integral_norm_sq_complexScalarRayleighLaw (σnSq : ℝ≥0) :
    ∫ n, ‖n‖ ^ 2 ∂(ProbabilityTheory.complexScalarRayleighLaw (σnSq : ℝ)) = (σnSq : ℝ) := by
  rw [ProbabilityTheory.complexScalarRayleighLaw_def, integral_norm_sq_complexGaussianNoise]

/-- Random-variable form of the baseband SNR moment link expressed directly in terms of the
canonical `ProbabilityTheory.complexScalarRayleighLaw` carrier. -/
theorem snr_eq_complexScalarRayleighLaw_signalPower_div_noisePower {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) (σnSq : ℝ≥0)
    {s n : Ω → ℂ} (hs : ∫ ω, ‖s ω‖ ^ 2 ∂P = 1)
    (hn : HasLaw n (ProbabilityTheory.complexScalarRayleighLaw (σnSq : ℝ)) P) :
    (∫ ω, ‖effectiveChannel h Θ G v * s ω‖ ^ 2 ∂P) / (∫ ω, ‖n ω‖ ^ 2 ∂P) =
      snr h Θ G v (σnSq : ℝ) := by
  rw [ProbabilityTheory.complexScalarRayleighLaw_def] at hn
  exact snr_eq_hasLaw_signalPower_div_noisePower h Θ G v σnSq hs hn

/-- Exact expected quadratic objective recovery under Gaussian randomization written directly with
`posSemidefSqrt hPSD`: for $\boldsymbol{\xi} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$,
$\mathbb{E}[\mathrm{risObjectiveVec}(\boldsymbol{q}, \boldsymbol{w}, \widetilde{\boldsymbol{A}},
\boldsymbol{L}\boldsymbol{\xi})] = \mathrm{risObjectiveMat}(\boldsymbol{q}, \boldsymbol{w},
\widetilde{\boldsymbol{A}}, \overline{\boldsymbol{\Theta}})$. -/
theorem integral_risObjectiveVec_posSemidefSqrt_eq_risObjectiveMat {N : ℕ}
    (q w : EuclideanSpace ℝ (Fin 3)) (A_tilde : Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef) :
    ∫ ξ, risObjectiveVec q w A_tilde (posSemidefSqrt hPSD *ᵥ ξ)
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1) =
      risObjectiveMat q w A_tilde ΘBar := by
  simp_rw [posSemidefSqrt_eq_cfc_sqrt hPSD]
  exact integral_risObjectiveVec_gaussianRand_eq_risObjectiveMat q w A_tilde hPSD

/-- Multi-draw Gaussian randomization selection (Algorithm 1 Step 4 and Algorithm 2 Step 5):
from a pool of $K \ge 1$ Gaussian randomization draws `samples`, select the passive RIS candidate
`gaussianRandRISVec hPSD (samples k₀)` maximizing the sampled worst-case RIS objective. -/
def bestGaussianRandRISVec {N K : ℕ} [NeZero K] (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef)
    (samples : Fin K → Fin N → ℂ) : Fin N → ℂ :=
  gaussianRandRISVec hPSD
    (samples (Finset.univ.exists_max_image
      (fun k ↦ sampledWorstObjVec q A_bar hA A_tilde (gaussianRandRISVec hPSD (samples k)))
      Finset.univ_nonempty).choose)

/-- Unfolding identity for `bestGaussianRandRISVec`. -/
theorem bestGaussianRandRISVec_def {N K : ℕ} [NeZero K] (q : EuclideanSpace ℝ (Fin 3))
    (A_bar : Finset (EuclideanSpace ℝ (Fin 3))) (hA : A_bar.Nonempty)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef)
    (samples : Fin K → Fin N → ℂ) :
    bestGaussianRandRISVec q A_bar hA A_tilde hPSD samples =
      gaussianRandRISVec hPSD
        (samples (Finset.univ.exists_max_image
          (fun k ↦ sampledWorstObjVec q A_bar hA A_tilde (gaussianRandRISVec hPSD (samples k)))
          Finset.univ_nonempty).choose) := by
  rfl

/-- Every RIS vector selected by `bestGaussianRandRISVec` satisfies `IsPassiveRISVec`. -/
theorem isPassiveRISVec_bestGaussianRandRISVec {N K : ℕ} [NeZero K]
    (q : EuclideanSpace ℝ (Fin 3)) (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (hA : A_bar.Nonempty) (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef)
    (samples : Fin K → Fin N → ℂ) :
    IsPassiveRISVec (bestGaussianRandRISVec q A_bar hA A_tilde hPSD samples) := by
  rw [bestGaussianRandRISVec_def]
  exact isPassiveRISVec_gaussianRandRISVec hPSD _

/-- `bestGaussianRandRISVec` achieves at least the sampled worst-case RIS objective of every
individual Gaussian randomization draw `samples k` in the pool. -/
theorem le_sampledWorstObjVec_bestGaussianRandRISVec {N K : ℕ} [NeZero K]
    (q : EuclideanSpace ℝ (Fin 3)) (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (hA : A_bar.Nonempty) (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef)
    (samples : Fin K → Fin N → ℂ) (k : Fin K) :
    sampledWorstObjVec q A_bar hA A_tilde (gaussianRandRISVec hPSD (samples k)) ≤
      sampledWorstObjVec q A_bar hA A_tilde
        (bestGaussianRandRISVec q A_bar hA A_tilde hPSD samples) := by
  rw [bestGaussianRandRISVec_def]
  exact (Finset.univ.exists_max_image
    (fun j ↦ sampledWorstObjVec q A_bar hA A_tilde (gaussianRandRISVec hPSD (samples j)))
    Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)

/-- The sampled worst-case RIS objective attained by `bestGaussianRandRISVec` is upper-bounded by
the global SDR optimum. -/
theorem sampledWorstObjVec_bestGaussianRandRISVec_le_sSup_sdr {N K : ℕ} [NeZero K]
    (q : EuclideanSpace ℝ (Fin 3)) (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (hA : A_bar.Nonempty) (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ)
    {ΘBar : Matrix (Fin N) (Fin N) ℂ} (hPSD : ΘBar.PosSemidef)
    (samples : Fin K → Fin N → ℂ) :
    sampledWorstObjVec q A_bar hA A_tilde
        (bestGaussianRandRISVec q A_bar hA A_tilde hPSD samples) ≤
      sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar' | IsSDRFeasible ΘBar'}) :=
  sampledWorstObjVec_le_sSup_sdr q A_bar hA A_tilde
    (isPassiveRISVec_bestGaussianRandRISVec q A_bar hA A_tilde hPSD samples)

end ComplexGaussianRandomization

end

end Papers.arxiv_2105_03636

end
