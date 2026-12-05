/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2110_14067.CovarianceEstimation
public import Papers.arxiv_2110_14067.YuleWalker

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Second-Order Wild Bootstrap Procedure and Conditional Bootstrap Laws

Formalizes Algorithm 1 (Second-Order Wild Bootstrap) of `arXiv:2110.14067`, Borel measurability of
`matrixMoorePenrose` and the bootstrap roots, the conditional-probability bridge on `P.prod Q`
($Prob^*$), measurable conditional Kolmogorov distance, exact multivariate Gaussian multiplier laws,
and conditional Gaussian $L^q$ moment bounds.

## Main declarations

* `measurable_matrixMoorePenrose`, `measurable_bootAutocovRoot`, `measurable_bootAutocorrRoot`,
  `measurable_bootARCoeffsRoot`, `secondOrderResidual`, `bootstrapMultiplierMeasure`,
  `bootSampleAutocovLag`, `bootSampleAutocorrLag`, `bootSampleARCoeffs`, `bootAutocovRoot`,
  `bootAutocorrRoot`, `bootARCoeffsRoot`, `sampleQuantile`.
* `inAutocovConfBand`, `inAutocorrConfBand`, `inARCoeffsConfBand`, `rejectAutocovNull`,
  `rejectAutocorrNull`, `rejectARCoeffsNull`, `condExp_bootstrap_indicator_ae_eq`,
  `sSup_kolmogorov_eq_iSup_rat`, `measurable_sSup_kolmogorov`,
  `hasLaw_linear_bootstrapMultiplierMeasure`, `hasLaw_sqrt_bootSampleAutocovLag_sub`,
  `eLpNorm_linear_bootstrapMultiplierMeasure_eq`, `eLpNorm_linear_bootstrapMultiplierMeasure_le`.

## Source correspondence

`Arxiv.tex` (`arXiv:2110.14067`): lines 713–718, 786–883
(`\label{algorithm1}`, `\eqref{eq.test_sigma}`, `\eqref{eq.test_rho}`, `\eqref{eq.test_a}`,
`\eqref{eq.bootSigma}`, `\eqref{eq.defBootCov}`), 2054–2072, and 2102–2113 (`\eqref{eq.half_Cov}`).
-/

public section
namespace Papers.arxiv_2110_14067
open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 1: Measurability of `matrixMoorePenrose` -/

private lemma measurable_matrix_nonsing_inv {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) := by
  have hdet : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.det) := by
    simp_rw [Matrix.det_apply]; exact Finset.measurable_sum _ fun _ _ ↦
      measurable_const.smul (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply)
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine hdet.inv.mul (hdet.comp (Matrix.measurable_iff.mpr fun r c ↦ ?_))
  simp only [Matrix.updateRow_apply]; split_ifs
  · exact measurable_const
  · exact show Measurable fun A : Matrix (Fin p) (Fin p) ℝ ↦ A r c from Matrix.measurable_apply

/-- Borel measurability of `matrixMoorePenrose` via Tikhonov regularization. -/
theorem measurable_matrixMoorePenrose {p : ℕ} :
    Measurable (matrixMoorePenrose : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) := by
  let reg (n : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
    (Aᴴ * A + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Aᴴ
  have hmul {F G : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ}
      (hF : Measurable F) (hG : Measurable G) : Measurable (fun A ↦ F A * G A) :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      simp_rw [Matrix.mul_apply]; exact Finset.measurable_sum _ fun k _ ↦
        (hF.eval_matrix (i := i) (j := k)).mul (hG.eval_matrix (i := k) (j := j))
  have hct : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ Aᴴ) :=
    Matrix.measurable_iff.mpr fun i j ↦ by simpa using Matrix.measurable_apply (i := j) (j := i)
  have hreg (n : ℕ) : Measurable (reg n) := hmul (measurable_matrix_nonsing_inv.comp <|
    Matrix.measurable_iff.mpr fun i j ↦ by
      simp_rw [Matrix.add_apply]
      exact ((hmul hct measurable_id).eval_matrix (i := i) (j := j)).add measurable_const) hct
  refine Matrix.measurable_iff.mpr fun i j ↦ measurable_of_tendsto_metrizable
    (f := fun n A ↦ reg n A i j) (fun n ↦ (hreg n).eval_matrix (i := i) (j := j))
    (tendsto_pi_nhds.mpr fun A ↦ ?_)
  let E := EuclideanSpace ℝ (Fin p); let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let S : Matrix (Fin p) (Fin p) ℝ := Aᴴ * A
  have hS : S.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let b := hS.eigenvectorBasis; let y : E := EuclideanSpace.single j 1
  let x₀ : E := T.moorePenrose (Submodule.isClosed_of_finiteDimensional _) y
  have hx₀_orth : x₀ ∈ T.kerᗮ := T.moorePenrose_apply_mem_ker_orthogonal _ y
  have hy_proj : T x₀ - y ∈ T.rangeᗮ := by
    rw [T.apply_moorePenrose_eq_starProjection _ y, ← neg_sub, Submodule.neg_mem_iff]
    exact Submodule.sub_starProjection_mem_orthogonal y
  have hnormal : Matrix.toEuclideanCLM (𝕜 := ℝ) Aᴴ y = Matrix.toEuclideanCLM (𝕜 := ℝ) S x₀ := by
    refine ext_inner_left ℝ fun w ↦ ?_
    have hw : ⟪T w, T x₀ - y⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp hy_proj (T w) ⟨w, rfl⟩
    have hadj (z : E) : ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) Aᴴ z⟫ = ⟪T w, z⟫ := by
      rw [Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_trivial, star_trivial,
        dotProduct_comm]
    rw [inner_sub_right, sub_eq_zero] at hw
    rw [hadj y, ← hw, show S = Aᴴ * A from rfl, map_mul, mul_apply_eq_comp, hadj (T x₀)]
  have hSb (k : Fin p) : Matrix.toEuclideanCLM (𝕜 := ℝ) S (b k) = hS.eigenvalues k • b k :=
    WithLp.ofLp_injective 2 <| by
      rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]; exact hS.mulVec_eigenvectorBasis k
  have hquad_b (k : Fin p) : ⟪b k, Matrix.toEuclideanCLM (𝕜 := ℝ) S (b k)⟫ = ‖T (b k)‖ ^ 2 := by
    rw [Matrix.inner_toEuclideanCLM, show S = Aᴴ * A from rfl, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_trivial, star_trivial,
      EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [T, sq]; rfl
  have heig_nn (k : Fin p) : 0 ≤ hS.eigenvalues k := by
    have h1 : ⟪b k, Matrix.toEuclideanCLM (𝕜 := ℝ) S (b k)⟫ = hS.eigenvalues k := by
      rw [hSb k, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
    linarith [hquad_b k, sq_nonneg ‖T (b k)‖]
  have heig_zero_orth (k : Fin p) (hk0 : hS.eigenvalues k = 0) : ⟪b k, x₀⟫ = 0 := by
    have h0 : ‖T (b k)‖ ^ 2 = 0 := by rw [← hquad_b k, hSb k, hk0, zero_smul, inner_zero_right]
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp hx₀_orth (b k)
      (LinearMap.mem_ker.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
  have hvec_n (n : ℕ) : Matrix.toEuclideanCLM (𝕜 := ℝ) (reg n A) y = ∑ k : Fin p,
      ((hS.eigenvalues k * (hS.eigenvalues k + ((n : ℝ) + 1)⁻¹)⁻¹) * ⟪b k, x₀⟫) • b k := by
    let η : ℝ := ((n : ℝ) + 1)⁻¹; have hη : 0 < η := by positivity
    let Bn : Matrix (Fin p) (Fin p) ℝ := S + η • 1
    have hBn_coerc (v : E) : η * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) Bn v⟫ := by
      rw [show Bn = S + η • 1 from rfl, map_add, map_smul, map_one, add_apply, smul_apply,
        one_apply_eq_self, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [show 0 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ by
        simpa [zero_mul] using inner_toEuclideanCLM_ge_of_eigenvalues_ge hS heig_nn v]
    have hBn_det := (Matrix.isUnit_iff_isUnit_det Bn).mp (posDef_isUnit_opNorm_inv_le_of_coercive
      (hS.add (by simp [Matrix.IsHermitian])) hη hBn_coerc).2.1
    have hBn_inv_b (k : Fin p) :
        Matrix.toEuclideanCLM (𝕜 := ℝ) Bn⁻¹ (b k) = (hS.eigenvalues k + η)⁻¹ • b k := by
      have hpos : 0 < hS.eigenvalues k + η := add_pos_of_nonneg_of_pos (heig_nn k) hη
      have hBnb : Matrix.toEuclideanCLM (𝕜 := ℝ) Bn (b k) = (hS.eigenvalues k + η) • b k := by
        rw [show Bn = S + η • 1 from rfl, map_add, map_smul, map_one, add_apply, smul_apply,
          one_apply_eq_self, hSb k, add_smul]
      have h : (hS.eigenvalues k + η) • Matrix.toEuclideanCLM (𝕜 := ℝ) Bn⁻¹ (b k) = b k := by
        rw [← map_smul, ← hBnb, ← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul Bn hBn_det,
          map_one, one_apply_eq_self]
      exact ((inv_smul_eq_iff₀ hpos.ne').mpr h.symm).symm
    have hSx₀ : Matrix.toEuclideanCLM (𝕜 := ℝ) S x₀ =
        ∑ k : Fin p, (hS.eigenvalues k * ⟪b k, x₀⟫) • b k := by
      conv_lhs => rw [(b.sum_repr' x₀).symm]; rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hSb k, smul_smul, mul_comm]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (Bn⁻¹ * Aᴴ) y = _
    rw [map_mul, mul_apply_eq_comp, hnormal, hSx₀, map_sum]; refine Finset.sum_congr rfl fun k _ ↦
      by rw [map_smul, hBn_inv_b k, smul_smul]; congr 1; dsimp only [η]; ring
  have hentry (M : Matrix (Fin p) (Fin p) ℝ) :
      M i j = (Matrix.toEuclideanCLM (𝕜 := ℝ) M y).ofLp i := by
    simp [y, EuclideanSpace.single, PiLp.single_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct]
  simp_rw [hentry (reg _ A), hentry (matrixMoorePenrose A), toEuclideanCLM_matrixMoorePenrose]
  change Tendsto (fun n : ℕ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (reg n A) y).ofLp i) atTop
    (𝓝 (x₀.ofLp i))
  simp_rw [hvec_n, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show x₀.ofLp i = ∑ k : Fin p, ⟪b k, x₀⟫ * (b k).ofLp i by
    conv_lhs => rw [(b.sum_repr' x₀).symm]; simp [WithLp.ofLp_sum, Finset.sum_apply]]
  suffices ∀ s : Finset (Fin p), Tendsto (fun n : ℕ ↦ ∑ k ∈ s,
      (hS.eigenvalues k * (hS.eigenvalues k + ((n : ℝ) + 1)⁻¹)⁻¹ * ⟪b k, x₀⟫) * (b k).ofLp i)
      atTop (𝓝 (∑ k ∈ s, ⟪b k, x₀⟫ * (b k).ofLp i)) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    simp only [Finset.sum_insert hks]; refine Tendsto.add ?_ ih
    by_cases hk0 : hS.eigenvalues k = 0
    · simp [hk0, heig_zero_orth k hk0]
    · have hpos : 0 < hS.eigenvalues k := lt_of_le_of_ne (heig_nn k) (Ne.symm hk0)
      have hden : Tendsto (fun n : ℕ ↦ hS.eigenvalues k + ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 (hS.eigenvalues k)) := by simpa [add_zero, one_div] using
        (tendsto_const_nhds (x := hS.eigenvalues k)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have ht1 : Tendsto (fun n : ℕ ↦ hS.eigenvalues k * (hS.eigenvalues k + ((n : ℝ) + 1)⁻¹)⁻¹)
          atTop (𝓝 1) := by
        simpa [mul_inv_cancel₀ hpos.ne'] using (hden.inv₀ hpos.ne').const_mul (hS.eigenvalues k)
      simpa [one_mul] using (ht1.mul_const ⟪b k, x₀⟫).mul_const ((b k).ofLp i)

/-! ### Section 2: Algorithm 1 — Second-Order Wild Bootstrap -/

/-- Step 1 of Algorithm 1: second-order residual $\widehat{\epsilon}_i^{(j)}$. -/
noncomputable def secondOrderResidual (X : ℤ → ℝ) (T j i : ℕ) : ℝ :=
  X (i : ℤ) * X ((i : ℤ) - (j : ℤ)) - sampleAutocovLag X T j
lemma secondOrderResidual_def (X : ℤ → ℝ) (T j i : ℕ) : secondOrderResidual X T j i =
    X (i : ℤ) * X ((i : ℤ) - (j : ℤ)) - sampleAutocovLag X T j := by rfl
@[simp, grind =] lemma secondOrderResidual_apply (X : ℤ → ℝ) (T j i : ℕ) :
    secondOrderResidual X T j i =
      X (i : ℤ) * X ((i : ℤ) - (j : ℤ)) - sampleAutocovLag X T j := by rfl

/-- Step 2 of Algorithm 1: centered Gaussian multiplier law on `EuclideanSpace ℝ (Fin T)`. -/
noncomputable def bootstrapMultiplierMeasure (K : ℝ → ℝ) (k : ℝ) (T : ℕ) :
    Measure (EuclideanSpace ℝ (Fin T)) := multivariateGaussian 0 (kernelMatrix K k T)
lemma bootstrapMultiplierMeasure_def (K : ℝ → ℝ) (k : ℝ) (T : ℕ) :
    bootstrapMultiplierMeasure K k T = multivariateGaussian 0 (kernelMatrix K k T) := by rfl
instance instIsGaussianBootstrapMultiplierMeasure (K : ℝ → ℝ) (k : ℝ) (T : ℕ) :
    IsGaussian (bootstrapMultiplierMeasure K k T) := by
  rw [bootstrapMultiplierMeasure_def]; infer_instance
instance instIsProbabilityMeasureBootstrapMultiplierMeasure (K : ℝ → ℝ) (k : ℝ) (T : ℕ) :
    IsProbabilityMeasure (bootstrapMultiplierMeasure K k T) := by
  rw [bootstrapMultiplierMeasure_def]; infer_instance
@[simp] theorem integral_id_bootstrapMultiplierMeasure (K : ℝ → ℝ) (k : ℝ) (T : ℕ) :
    ∫ ε, ε ∂bootstrapMultiplierMeasure K k T = 0 := by
  rw [bootstrapMultiplierMeasure_def, integral_id_multivariateGaussian]
@[simp] theorem integral_eval_bootstrapMultiplierMeasure (K : ℝ → ℝ) (k : ℝ) (T : ℕ) (r : Fin T) :
    ∫ ε, ε r ∂bootstrapMultiplierMeasure K k T = 0 := by
  rw [bootstrapMultiplierMeasure_def, TauCeti.Probability.integral_eval_multivariateGaussian]; rfl
/-- Coordinatewise covariance `cov[ε r₁, ε r₂] = K ((r₁ - r₂) / k)` of multipliers. -/
theorem IsLagWindowKernel.covariance_eval_bootstrapMultiplierMeasure {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) (k : ℝ) (T : ℕ) (r₁ r₂ : Fin T) :
    cov[fun ε ↦ ε r₁, fun ε ↦ ε r₂; bootstrapMultiplierMeasure K k T] =
      K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) := by
  rw [bootstrapMultiplierMeasure_def,
    covariance_eval_multivariateGaussian (hK.posSemidef_kernelMatrix k T), kernelMatrix_apply]
/-- Second-moment formula $\mathbf{E}[\varepsilon_{r_1} \varepsilon_{r_2}] = K((r_1 - r_2) / k)$. -/
theorem IsLagWindowKernel.integral_mul_eval_bootstrapMultiplierMeasure {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) (k : ℝ) (T : ℕ) (r₁ r₂ : Fin T) :
    ∫ ε, ε r₁ * ε r₂ ∂bootstrapMultiplierMeasure K k T = K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) := by
  have hcov := hK.covariance_eval_bootstrapMultiplierMeasure k T r₁ r₂
  have hm (r : Fin T) : MemLp (fun ε : EuclideanSpace ℝ (Fin T) ↦ ε r) 2
      (bootstrapMultiplierMeasure K k T) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj r) 2 (by norm_num)
  rwa [covariance_eq_sub (hm r₁) (hm r₂), integral_eval_bootstrapMultiplierMeasure, zero_mul,
    sub_zero] at hcov

/-- Step 2 of Algorithm 1 (`\eqref{eq.bootSigma}`): bootstrap sample lag-$j$ autocovariance. -/
noncomputable def bootSampleAutocovLag (X : ℤ → ℝ) (T : ℕ) (ε : EuclideanSpace ℝ (Fin T))
    (j : ℕ) : ℝ := sampleAutocovLag X T j +
  (T : ℝ)⁻¹ * ∑ r : Fin T, if j ≤ r.1 then secondOrderResidual X T j (r.1 + 1) * ε r else 0
lemma bootSampleAutocovLag_def (X : ℤ → ℝ) (T : ℕ) (ε : EuclideanSpace ℝ (Fin T)) (j : ℕ) :
    bootSampleAutocovLag X T ε j = sampleAutocovLag X T j + (T : ℝ)⁻¹ *
      ∑ r : Fin T, if j ≤ r.1 then secondOrderResidual X T j (r.1 + 1) * ε r else 0 := by rfl
@[simp, grind =] lemma bootSampleAutocovLag_apply (X : ℤ → ℝ) (T : ℕ)
    (ε : EuclideanSpace ℝ (Fin T)) (j : ℕ) : bootSampleAutocovLag X T ε j = sampleAutocovLag X T j +
      (T : ℝ)⁻¹ * ∑ r : Fin T, if j ≤ r.1 then secondOrderResidual X T j (r.1 + 1) * ε r else 0 :=
  by rfl
lemma bootSampleAutocovLag_sub_sampleAutocovLag (X : ℤ → ℝ) (T : ℕ)
    (ε : EuclideanSpace ℝ (Fin T)) (j : ℕ) : bootSampleAutocovLag X T ε j - sampleAutocovLag X T j =
      (T : ℝ)⁻¹ * ∑ r : Fin T, if j ≤ r.1 then secondOrderResidual X T j (r.1 + 1) * ε r else 0 :=
  add_sub_cancel_left _ _
private lemma sum_fin_ite_eq_sum_Icc (T j : ℕ) (f : ℕ → ℝ) (g : Fin T → ℝ)
    (hfg : ∀ r : Fin T, j ≤ r.1 → g r = f (r.1 + 1)) :
    (∑ r : Fin T, if j ≤ r.1 then g r else 0) = ∑ i ∈ Icc (j + 1) T, f i := by
  rw [← sum_filter]; refine sum_bij (fun (r : Fin T) _ ↦ r.1 + 1)
    (fun _ hr ↦ by have := (mem_filter.mp hr).2; exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ by simp only [mem_Icc] at hi; exact ⟨⟨i - 1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
    (fun r hr ↦ hfg r (mem_filter.mp hr).2)
/-- Equivalence with the 1-indexed sum over `i ∈ Finset.Icc (j + 1) T` in `\eqref{eq.bootSigma}`. -/
theorem bootSampleAutocovLag_sub_eq_sum_Icc (X : ℤ → ℝ) (T : ℕ)
    (ε : EuclideanSpace ℝ (Fin T)) (j : ℕ) :
    bootSampleAutocovLag X T ε j - sampleAutocovLag X T j = (T : ℝ)⁻¹ * ∑ i ∈ Icc (j + 1) T,
      secondOrderResidual X T j i * (if h : i - 1 < T then ε ⟨i - 1, h⟩ else 0) := by
  rw [bootSampleAutocovLag_sub_sampleAutocovLag]; congr 1
  exact sum_fin_ite_eq_sum_Icc T j _ _ fun r _ ↦ by simp [r.isLt]

/-- Step 3 of Algorithm 1: bootstrap sample lag-$j$ autocorrelation $\widehat{\rho}_j^*$. -/
noncomputable def bootSampleAutocorrLag (X : ℤ → ℝ) (T : ℕ) (ε : EuclideanSpace ℝ (Fin T))
    (j : ℕ) : ℝ := bootSampleAutocovLag X T ε j / bootSampleAutocovLag X T ε 0
lemma bootSampleAutocorrLag_def (X : ℤ → ℝ) (T : ℕ) (ε : EuclideanSpace ℝ (Fin T)) (j : ℕ) :
    bootSampleAutocorrLag X T ε j =
      bootSampleAutocovLag X T ε j / bootSampleAutocovLag X T ε 0 := by rfl
@[simp, grind =] lemma bootSampleAutocorrLag_apply (X : ℤ → ℝ) (T : ℕ)
    (ε : EuclideanSpace ℝ (Fin T)) (j : ℕ) : bootSampleAutocorrLag X T ε j =
      bootSampleAutocovLag X T ε j / bootSampleAutocovLag X T ε 0 := by rfl
/-- Step 3 of Algorithm 1 (`\eqref{eq.defBootCov}`): bootstrap Yule–Walker AR($p$) estimator. -/
noncomputable def bootSampleARCoeffs (X : ℤ → ℝ) (T p : ℕ)
    (ε : EuclideanSpace ℝ (Fin T)) : Fin p → ℝ :=
  (matrixMoorePenrose (toeplitzCovMatrix p (bootSampleAutocovLag X T ε))).mulVec
    (lagCovVec p (bootSampleAutocovLag X T ε))
lemma bootSampleARCoeffs_def (X : ℤ → ℝ) (T p : ℕ) (ε : EuclideanSpace ℝ (Fin T)) :
    bootSampleARCoeffs X T p ε =
      (matrixMoorePenrose (toeplitzCovMatrix p (bootSampleAutocovLag X T ε))).mulVec
        (lagCovVec p (bootSampleAutocovLag X T ε)) := by rfl
@[simp, grind =] lemma bootSampleARCoeffs_apply (X : ℤ → ℝ) (T p : ℕ)
    (ε : EuclideanSpace ℝ (Fin T)) (k : Fin p) : bootSampleARCoeffs X T p ε k =
      ((matrixMoorePenrose (toeplitzCovMatrix p (bootSampleAutocovLag X T ε))).mulVec
        (lagCovVec p (bootSampleAutocovLag X T ε))) k := by rfl

/-- Step 3 of Algorithm 1: simultaneous autocovariance bootstrap root $\delta^*_\sigma$. -/
noncomputable def bootAutocovRoot (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty)
    (ε : EuclideanSpace ℝ (Fin T)) : ℝ :=
  √(T : ℝ) * ℋ.sup' hℋ fun j ↦ |bootSampleAutocovLag X T ε j - sampleAutocovLag X T j|
lemma bootAutocovRoot_def (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty)
    (ε : EuclideanSpace ℝ (Fin T)) : bootAutocovRoot X T ℋ hℋ ε =
      √(T : ℝ) * ℋ.sup' hℋ fun j ↦ |bootSampleAutocovLag X T ε j - sampleAutocovLag X T j| := by rfl
@[simp, grind =] lemma bootAutocovRoot_apply (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty)
    (ε : EuclideanSpace ℝ (Fin T)) : bootAutocovRoot X T ℋ hℋ ε =
      √(T : ℝ) * ℋ.sup' hℋ fun j ↦ |bootSampleAutocovLag X T ε j - sampleAutocovLag X T j| := by rfl
/-- Step 3 of Algorithm 1: simultaneous autocorrelation bootstrap root $\delta^*_\rho$. -/
noncomputable def bootAutocorrRoot (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty)
    (ε : EuclideanSpace ℝ (Fin T)) : ℝ :=
  √(T : ℝ) * ℐ.sup' hℐ fun j ↦ |bootSampleAutocorrLag X T ε j - sampleAutocorrLag X T j|
lemma bootAutocorrRoot_def (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty)
    (ε : EuclideanSpace ℝ (Fin T)) : bootAutocorrRoot X T ℐ hℐ ε = √(T : ℝ) *
      ℐ.sup' hℐ fun j ↦ |bootSampleAutocorrLag X T ε j - sampleAutocorrLag X T j| := by rfl
@[simp, grind =] lemma bootAutocorrRoot_apply (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty)
    (ε : EuclideanSpace ℝ (Fin T)) : bootAutocorrRoot X T ℐ hℐ ε = √(T : ℝ) *
      ℐ.sup' hℐ fun j ↦ |bootSampleAutocorrLag X T ε j - sampleAutocorrLag X T j| := by rfl
/-- Step 3 of Algorithm 1: simultaneous AR($p$) coefficient bootstrap root $\delta^*_a$. -/
noncomputable def bootARCoeffsRoot (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)]
    (ε : EuclideanSpace ℝ (Fin T)) : ℝ := √(T : ℝ) * univ.sup' univ_nonempty
  fun j : Fin p ↦ |bootSampleARCoeffs X T p ε j - sampleARCoeffs X T p j|
lemma bootARCoeffsRoot_def (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)] (ε : EuclideanSpace ℝ (Fin T)) :
    bootARCoeffsRoot X T p ε = √(T : ℝ) * univ.sup' univ_nonempty fun j : Fin p ↦
      |bootSampleARCoeffs X T p ε j - sampleARCoeffs X T p j| := by rfl
@[simp, grind =] lemma bootARCoeffsRoot_apply (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)]
    (ε : EuclideanSpace ℝ (Fin T)) : bootARCoeffsRoot X T p ε = √(T : ℝ) * univ.sup' univ_nonempty
      fun j : Fin p ↦ |bootSampleARCoeffs X T p ε j - sampleARCoeffs X T p j| := by rfl
private lemma measurable_sampleAutocovLag {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i : ℤ, Measurable (X i)) (T j : ℕ) :
    Measurable (fun ω ↦ sampleAutocovLag (fun i ↦ X i ω) T j) := by
  simp only [sampleAutocovLag_apply]; exact measurable_const.mul (measurable_sum _ fun i _ ↦
    (hX i).mul (hX _))
private lemma measurable_bootSampleAutocovLag {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i : ℤ, Measurable (X i)) (T j : ℕ) :
    Measurable (fun w : Ω × EuclideanSpace ℝ (Fin T) ↦
      bootSampleAutocovLag (fun i ↦ X i w.1) T w.2 j) := by
  simp only [bootSampleAutocovLag_apply, secondOrderResidual_apply]
  refine ((measurable_sampleAutocovLag hX T j).comp measurable_fst).add (measurable_const.mul ?_)
  refine measurable_sum _ fun r _ ↦ ?_; split_ifs
  · exact ((((hX _).comp measurable_fst).mul ((hX _).comp measurable_fst)).sub
      ((measurable_sampleAutocovLag hX T j).comp measurable_fst)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin T ↦ ℝ) r).measurable.comp measurable_snd)
  · exact measurable_const
private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {s : Finset α}
    (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [show (fun ω ↦ (cons a t hat).sup' _ (fun b ↦ f b ω)) =
      f a ⊔ (fun ω ↦ t.sup' ht (fun b ↦ f b ω)) from funext fun _ ↦ sup'_cons ht _]
    exact (hf a (mem_cons_self a t)).sup (ih fun b hb ↦ hf b (mem_cons_of_mem hb))
/-- Joint measurability of `(ω, ε) ↦ bootAutocovRoot (fun i ↦ X i ω) T ℋ hℋ ε`. -/
theorem measurable_bootAutocovRoot {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i : ℤ, Measurable (X i)) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty) :
    Measurable (fun w : Ω × EuclideanSpace ℝ (Fin T) ↦
      bootAutocovRoot (fun i ↦ X i w.1) T ℋ hℋ w.2) := by
  simp only [bootAutocovRoot_apply]; exact measurable_const.mul (measurable_finset_sup' hℋ fun j _ ↦
    continuous_abs.measurable.comp ((measurable_bootSampleAutocovLag hX T j).sub
      ((measurable_sampleAutocovLag hX T j).comp measurable_fst)))
/-- Joint measurability of `(ω, ε) ↦ bootAutocorrRoot (fun i ↦ X i ω) T ℐ hℐ ε`. -/
theorem measurable_bootAutocorrRoot {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i : ℤ, Measurable (X i)) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty) :
    Measurable (fun w : Ω × EuclideanSpace ℝ (Fin T) ↦
      bootAutocorrRoot (fun i ↦ X i w.1) T ℐ hℐ w.2) := by
  simp only [bootAutocorrRoot_apply, bootSampleAutocorrLag_apply, sampleAutocorrLag_apply]
  exact measurable_const.mul (measurable_finset_sup' hℐ fun j _ ↦ continuous_abs.measurable.comp
    (((measurable_bootSampleAutocovLag hX T j).div (measurable_bootSampleAutocovLag hX T 0)).sub
      (((measurable_sampleAutocovLag hX T j).comp measurable_fst).div
        ((measurable_sampleAutocovLag hX T 0).comp measurable_fst))))
/-- Joint measurability of `(ω, ε) ↦ bootARCoeffsRoot (fun i ↦ X i ω) T p ε`. -/
theorem measurable_bootARCoeffsRoot {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i : ℤ, Measurable (X i)) (T p : ℕ) [Nonempty (Fin p)] :
    Measurable (fun w : Ω × EuclideanSpace ℝ (Fin T) ↦
      bootARCoeffsRoot (fun i ↦ X i w.1) T p w.2) := by
  simp only [bootARCoeffsRoot_apply]
  have hM : Measurable (fun w : Ω × EuclideanSpace ℝ (Fin T) ↦
      matrixMoorePenrose (toeplitzCovMatrix p (bootSampleAutocovLag (fun i ↦ X i w.1) T w.2))) :=
    measurable_matrixMoorePenrose.comp (Matrix.measurable_iff.mpr fun _ _ ↦ by
      simp only [toeplitzCovMatrix_apply]; exact measurable_bootSampleAutocovLag hX T _)
  have hMs : Measurable (fun ω : Ω ↦
      matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag (fun i ↦ X i ω) T))) :=
    measurable_matrixMoorePenrose.comp (Matrix.measurable_iff.mpr fun _ _ ↦ by
      simp only [toeplitzCovMatrix_apply]; exact measurable_sampleAutocovLag hX T _)
  refine measurable_const.mul (measurable_finset_sup' univ_nonempty fun k _ ↦ ?_)
  simp only [bootSampleARCoeffs_apply, sampleARCoeffs_apply, Matrix.mulVec, dotProduct,
    lagCovVec_apply]
  exact continuous_abs.measurable.comp
    ((measurable_sum _ fun j _ ↦
        (hM.eval_matrix (i := k) (j := j)).mul (measurable_bootSampleAutocovLag hX T (j.1 + 1))).sub
      ((measurable_sum _ fun j _ ↦ (hMs.eval_matrix (i := k) (j := j)).mul
        (measurable_sampleAutocovLag hX T (j.1 + 1))).comp measurable_fst))
lemma sampleQuantileFilter_nonempty (B : ℕ) (hB : 0 < B) (δ : Fin B → ℝ) {level : ℝ}
    (hlevel : level ≤ 1) : (univ.filter fun b : Fin B ↦
      level ≤ (B : ℝ)⁻¹ * ∑ c : Fin B, if δ c ≤ δ b then (1 : ℝ) else 0).Nonempty := by
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  obtain ⟨b₀, _, hb₀⟩ := exists_mem_eq_sup' univ_nonempty δ
  refine ⟨b₀, mem_filter.mpr ⟨mem_univ b₀, ?_⟩⟩
  have hle : ∀ c : Fin B, δ c ≤ δ b₀ := fun c ↦ by rw [← hb₀]; exact le_sup' δ (mem_univ c)
  simpa [hle, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.ne' : (B : ℝ) ≠ 0)] using hlevel
/-- Step 4 of Algorithm 1 (`Arxiv.tex:847-851`): empirical sample quantile. -/
noncomputable def sampleQuantile (B : ℕ) (hB : 0 < B) (δ : Fin B → ℝ) (level : ℝ) : ℝ :=
  if hlevel : level ≤ 1 then
    ((univ.filter fun b : Fin B ↦
      level ≤ (B : ℝ)⁻¹ * ∑ c : Fin B, if δ c ≤ δ b then (1 : ℝ) else 0).image δ).min'
      ((sampleQuantileFilter_nonempty B hB δ hlevel).image δ)
  else (univ.image δ).max' (Nonempty.image ⟨⟨0, hB⟩, mem_univ _⟩ δ)
lemma sampleQuantile_def (B : ℕ) (hB : 0 < B) (δ : Fin B → ℝ) (level : ℝ) :
    sampleQuantile B hB δ level = if hlevel : level ≤ 1 then
        ((univ.filter fun b : Fin B ↦
          level ≤ (B : ℝ)⁻¹ * ∑ c : Fin B, if δ c ≤ δ b then (1 : ℝ) else 0).image δ).min'
          ((sampleQuantileFilter_nonempty B hB δ hlevel).image δ)
      else (univ.image δ).max' (Nonempty.image ⟨⟨0, hB⟩, mem_univ _⟩ δ) := by rfl
lemma sampleQuantile_of_le_one (B : ℕ) (hB : 0 < B) (δ : Fin B → ℝ) {level : ℝ}
    (hlevel : level ≤ 1) : sampleQuantile B hB δ level =
      ((univ.filter fun b : Fin B ↦
        level ≤ (B : ℝ)⁻¹ * ∑ c : Fin B, if δ c ≤ δ b then (1 : ℝ) else 0).image δ).min'
        ((sampleQuantileFilter_nonempty B hB δ hlevel).image δ) := by
  simp [sampleQuantile_def, hlevel]
/-- Every empirical sample quantile is attained by some sample element `δ b`. -/
theorem sampleQuantile_mem_range (B : ℕ) (hB : 0 < B) (δ : Fin B → ℝ) (level : ℝ) :
    sampleQuantile B hB δ level ∈ Set.range δ := by
  rw [sampleQuantile_def]; split_ifs with hlevel
  · exact mem_image.mp (min'_mem (α := ℝ) _ _) |>.imp fun _ h ↦ h.2
  · exact mem_image.mp (max'_mem (α := ℝ) _ _) |>.imp fun _ h ↦ h.2
/-- Empirical coverage guarantee of `sampleQuantile` for `level ≤ 1`. -/
theorem empiricalCoverage_sampleQuantile_ge (B : ℕ) (hB : 0 < B) (δ : Fin B → ℝ) {level : ℝ}
    (hlevel : level ≤ 1) :
    level ≤ (B : ℝ)⁻¹ * ∑ c : Fin B, if δ c ≤ sampleQuantile B hB δ level then (1 : ℝ) else 0 := by
  rw [sampleQuantile_of_le_one B hB δ hlevel]
  obtain ⟨b, hb_mem, hb_eq⟩ := mem_image.mp (min'_mem _
    ((sampleQuantileFilter_nonempty B hB δ hlevel).image δ))
  rw [← hb_eq]; exact (mem_filter.mp hb_mem).2
/-- Step 5a of Algorithm 1: simultaneous confidence band membership for autocovariances. -/
def inAutocovConfBand (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty) (σ : ℕ → ℝ)
    (crit : ℝ) : Prop := √(T : ℝ) * (ℋ.sup' hℋ fun j ↦ |sampleAutocovLag X T j - σ j|) ≤ crit
lemma inAutocovConfBand_def (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty) (σ : ℕ → ℝ)
    (crit : ℝ) : inAutocovConfBand X T ℋ hℋ σ crit =
      (√(T : ℝ) * (ℋ.sup' hℋ fun j ↦ |sampleAutocovLag X T j - σ j|) ≤ crit) := by rfl
@[simp, grind =] lemma inAutocovConfBand_iff {X : ℤ → ℝ} {T : ℕ} {ℋ : Finset ℕ} {hℋ : ℋ.Nonempty}
    {σ : ℕ → ℝ} {crit : ℝ} : inAutocovConfBand X T ℋ hℋ σ crit ↔
      √(T : ℝ) * (ℋ.sup' hℋ fun j ↦ |sampleAutocovLag X T j - σ j|) ≤ crit := Iff.rfl
/-- Step 5a of Algorithm 1: simultaneous confidence band membership for autocorrelations. -/
def inAutocorrConfBand (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty) (ρ : ℕ → ℝ)
    (crit : ℝ) : Prop := √(T : ℝ) * (ℐ.sup' hℐ fun j ↦ |sampleAutocorrLag X T j - ρ j|) ≤ crit
lemma inAutocorrConfBand_def (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty) (ρ : ℕ → ℝ)
    (crit : ℝ) : inAutocorrConfBand X T ℐ hℐ ρ crit =
      (√(T : ℝ) * (ℐ.sup' hℐ fun j ↦ |sampleAutocorrLag X T j - ρ j|) ≤ crit) := by rfl
@[simp, grind =] lemma inAutocorrConfBand_iff {X : ℤ → ℝ} {T : ℕ} {ℐ : Finset ℕ} {hℐ : ℐ.Nonempty}
    {ρ : ℕ → ℝ} {crit : ℝ} : inAutocorrConfBand X T ℐ hℐ ρ crit ↔
      √(T : ℝ) * (ℐ.sup' hℐ fun j ↦ |sampleAutocorrLag X T j - ρ j|) ≤ crit := Iff.rfl
/-- Step 5a of Algorithm 1: simultaneous confidence band membership for AR($p$) coefficients. -/
def inARCoeffsConfBand (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)] (a : Fin p → ℝ) (crit : ℝ) : Prop :=
  √(T : ℝ) * (univ.sup' univ_nonempty fun j : Fin p ↦ |sampleARCoeffs X T p j - a j|) ≤ crit
lemma inARCoeffsConfBand_def (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)] (a : Fin p → ℝ) (crit : ℝ) :
    inARCoeffsConfBand X T p a crit = (√(T : ℝ) *
      (univ.sup' univ_nonempty fun j : Fin p ↦ |sampleARCoeffs X T p j - a j|) ≤ crit) := by rfl
@[simp, grind =] lemma inARCoeffsConfBand_iff {X : ℤ → ℝ} {T p : ℕ} [Nonempty (Fin p)]
    {a : Fin p → ℝ} {crit : ℝ} : inARCoeffsConfBand X T p a crit ↔
      √(T : ℝ) * (univ.sup' univ_nonempty fun j : Fin p ↦ |sampleARCoeffs X T p j - a j|) ≤ crit :=
  Iff.rfl
/-- Step 5b of Algorithm 1 (`\eqref{eq.test_sigma}`): autocovariance null-hypothesis rejection. -/
def rejectAutocovNull (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty) (σ_e : ℕ → ℝ)
    (crit : ℝ) : Prop := crit < √(T : ℝ) * (ℋ.sup' hℋ fun j ↦ |sampleAutocovLag X T j - σ_e j|)
lemma rejectAutocovNull_def (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ) (hℋ : ℋ.Nonempty) (σ_e : ℕ → ℝ)
    (crit : ℝ) : rejectAutocovNull X T ℋ hℋ σ_e crit =
      (crit < √(T : ℝ) * (ℋ.sup' hℋ fun j ↦ |sampleAutocovLag X T j - σ_e j|)) := by rfl
@[simp, grind =] lemma rejectAutocovNull_iff {X : ℤ → ℝ} {T : ℕ} {ℋ : Finset ℕ} {hℋ : ℋ.Nonempty}
    {σ_e : ℕ → ℝ} {crit : ℝ} : rejectAutocovNull X T ℋ hℋ σ_e crit ↔
      crit < √(T : ℝ) * (ℋ.sup' hℋ fun j ↦ |sampleAutocovLag X T j - σ_e j|) := Iff.rfl
/-- Step 5b of Algorithm 1 (`\eqref{eq.test_rho}`): autocorrelation null-hypothesis rejection. -/
def rejectAutocorrNull (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty) (ρ_e : ℕ → ℝ)
    (crit : ℝ) : Prop := crit < √(T : ℝ) * (ℐ.sup' hℐ fun j ↦ |sampleAutocorrLag X T j - ρ_e j|)
lemma rejectAutocorrNull_def (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ) (hℐ : ℐ.Nonempty) (ρ_e : ℕ → ℝ)
    (crit : ℝ) : rejectAutocorrNull X T ℐ hℐ ρ_e crit =
      (crit < √(T : ℝ) * (ℐ.sup' hℐ fun j ↦ |sampleAutocorrLag X T j - ρ_e j|)) := by rfl
@[simp, grind =] lemma rejectAutocorrNull_iff {X : ℤ → ℝ} {T : ℕ} {ℐ : Finset ℕ} {hℐ : ℐ.Nonempty}
    {ρ_e : ℕ → ℝ} {crit : ℝ} : rejectAutocorrNull X T ℐ hℐ ρ_e crit ↔
      crit < √(T : ℝ) * (ℐ.sup' hℐ fun j ↦ |sampleAutocorrLag X T j - ρ_e j|) := Iff.rfl
/-- Step 5b of Algorithm 1 (`\eqref{eq.test_a}`): AR($p$) null-hypothesis rejection. -/
def rejectARCoeffsNull (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)] (a_e : Fin p → ℝ)
    (crit : ℝ) : Prop :=
  crit < √(T : ℝ) * (univ.sup' univ_nonempty fun j : Fin p ↦ |sampleARCoeffs X T p j - a_e j|)
lemma rejectARCoeffsNull_def (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)] (a_e : Fin p → ℝ) (crit : ℝ) :
    rejectARCoeffsNull X T p a_e crit = (crit < √(T : ℝ) *
      (univ.sup' univ_nonempty fun j : Fin p ↦ |sampleARCoeffs X T p j - a_e j|)) := by rfl
@[simp, grind =] lemma rejectARCoeffsNull_iff {X : ℤ → ℝ} {T p : ℕ} [Nonempty (Fin p)]
    {a_e : Fin p → ℝ} {crit : ℝ} : rejectARCoeffsNull X T p a_e crit ↔ crit < √(T : ℝ) *
      (univ.sup' univ_nonempty fun j : Fin p ↦ |sampleARCoeffs X T p j - a_e j|) := Iff.rfl
/-- Exact duality between autocovariance test non-rejection and confidence-band membership. -/
theorem not_rejectAutocovNull_iff_inAutocovConfBand (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ)
    (hℋ : ℋ.Nonempty) (σ : ℕ → ℝ) (crit : ℝ) :
    ¬ rejectAutocovNull X T ℋ hℋ σ crit ↔ inAutocovConfBand X T ℋ hℋ σ crit := not_lt
/-- Exact duality between autocorrelation test non-rejection and confidence-band membership. -/
theorem not_rejectAutocorrNull_iff_inAutocorrConfBand (X : ℤ → ℝ) (T : ℕ) (ℐ : Finset ℕ)
    (hℐ : ℐ.Nonempty) (ρ : ℕ → ℝ) (crit : ℝ) :
    ¬ rejectAutocorrNull X T ℐ hℐ ρ crit ↔ inAutocorrConfBand X T ℐ hℐ ρ crit := not_lt
/-- Exact duality between AR($p$) test non-rejection and confidence-band membership. -/
theorem not_rejectARCoeffsNull_iff_inARCoeffsConfBand (X : ℤ → ℝ) (T p : ℕ) [Nonempty (Fin p)]
    (a : Fin p → ℝ) (crit : ℝ) :
    ¬ rejectARCoeffsNull X T p a crit ↔ inARCoeffsConfBand X T p a crit := not_lt

/-! ### Section 3: Conditional Bootstrap Laws, Kolmogorov Distance, and Gaussian Moments -/

/-- Conditional probability bridge on `P.prod Q` ($Prob^*(\cdot)$, `Arxiv.tex:714`). -/
theorem condExp_bootstrap_indicator_ae_eq {Ω Ξ α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [mα : MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] {obs : Ω → α} (hobs : Measurable obs) {S : α × Ξ → ℝ}
    (hS : Measurable S) (x : ℝ) :
    (P.prod Q)[{w : Ω × Ξ | S (obs w.1, w.2) ≤ x}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun w : Ω × Ξ ↦ obs w.1) mα] =ᵐ[P.prod Q]
      fun w : Ω × Ξ ↦ Q.real {ε : Ξ | S (obs w.1, ε) ≤ x} := by
  have hm : MeasurableSpace.comap (fun w : Ω × Ξ ↦ obs w.1) mα ≤ Prod.instMeasurableSpace :=
    (hobs.comp measurable_fst).comap_le
  let _ : IsFiniteMeasure ((P.prod Q).trim hm) := isFiniteMeasure_trim hm
  let f : Ω × Ξ → ℝ := {w : Ω × Ξ | S (obs w.1, w.2) ≤ x}.indicator (fun _ ↦ (1 : ℝ))
  let g : Ω × Ξ → ℝ := fun w ↦ Q.real {ε : Ξ | S (obs w.1, ε) ≤ x}
  have hf_int : Integrable f (P.prod Q) := (integrable_const (1 : ℝ)).indicator
    ((hS.comp ((hobs.comp measurable_fst).prodMk measurable_snd)) measurableSet_Iic)
  have hQ_meas : Measurable (fun a : α ↦ Q.real {ε : Ξ | S (a, ε) ≤ x}) :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hS measurableSet_Iic))
  have hgm : @StronglyMeasurable (Ω × Ξ) ℝ _
      (MeasurableSpace.comap (fun w : Ω × Ξ ↦ obs w.1) mα) g :=
    hQ_meas.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hg_int : Integrable g (P.prod Q) := Integrable.of_bound
    (hQ_meas.comp (hobs.comp measurable_fst)).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦
      by rw [Real.norm_of_nonneg measureReal_nonneg]
         exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int (fun _ _ _ ↦ hg_int.integrableOn)
    (fun s hs _ ↦ ?_) hgm.aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hs
  have hrect : (fun w : Ω × Ξ ↦ obs w.1) ⁻¹' B = (obs ⁻¹' B) ×ˢ (Set.univ : Set Ξ) := by
    ext ⟨_, _⟩; simp
  rw [hrect, setIntegral_prod _ hg_int.integrableOn, setIntegral_prod _ hf_int.integrableOn]
  refine setIntegral_congr_ae (hobs hB) (Eventually.of_forall fun ω _ ↦ ?_); dsimp only [f, g]
  have hslice : (fun ε : Ξ ↦ ({w : Ω × Ξ | S (obs w.1, w.2) ≤ x}.indicator (fun _ ↦ (1 : ℝ)))
      (ω, ε)) = {ε : Ξ | S (obs ω, ε) ≤ x}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ε; simp [Set.indicator]
  have hsω : MeasurableSet {ε : Ξ | S (obs ω, ε) ≤ x} :=
    (hS.comp (measurable_const.prodMk measurable_id)) measurableSet_Iic
  rw [setIntegral_univ, setIntegral_univ, integral_const, probReal_univ, one_smul, hslice,
    integral_indicator hsω, setIntegral_const, smul_eq_mul, mul_one]
/-- Right-continuity of the CDF `x ↦ μ.real {z | f z ≤ x}` along `x + 1 / (n + 1)`. -/
theorem tendsto_measureReal_le_add_one_div {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] {f : Θ → ℝ} (hf : Measurable f) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ μ.real {z | f z ≤ x + 1 / ((n : ℝ) + 1)}) atTop
      (𝓝 (μ.real {z | f z ≤ x})) := by
  let s (n : ℕ) : Set Θ := {z | f z ≤ x + 1 / ((n : ℝ) + 1)}
  have hs (n : ℕ) : NullMeasurableSet (s n) μ := (hf measurableSet_Iic).nullMeasurableSet
  have hanti : Antitone s := fun m n hmn z hz ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    change f z ≤ _ at hz ⊢; linarith
  have hinter : (⋂ n : ℕ, s n) = {z | f z ≤ x} := by
    ext z; simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    have ht : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun hz ↦ ge_of_tendsto' ht hz, fun hz n ↦ ?_⟩
    have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have ht := tendsto_measure_iInter_atTop hs hanti ⟨0, measure_ne_top μ (s 0)⟩
  rw [hinter] at ht; exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
/-- Rational-supremum representation of the Kolmogorov distance between two finite-measure CDFs. -/
theorem sSup_kolmogorov_eq_iSup_rat {Ω Ξ Θ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Θ]
    (Q : Measure Ξ) [IsFiniteMeasure Q] (ν : Measure Θ) [IsFiniteMeasure ν] {Y : Ω → Ξ → ℝ}
    {g : Θ → ℝ} (ω : Ω) (hYω : Measurable (Y ω)) (hg : Measurable g) :
    sSup (Set.range fun x : ℝ ↦ |Q.real {ε | Y ω ε ≤ x} - ν.real {z | g z ≤ x}|) =
      ⨆ q : ℚ, |Q.real {ε | Y ω ε ≤ (q : ℝ)} - ν.real {z | g z ≤ (q : ℝ)}| := by
  let φ (x : ℝ) : ℝ := |Q.real {ε | Y ω ε ≤ x} - ν.real {z | g z ≤ x}|
  have hφ_le (x : ℝ) : φ x ≤ Q.real Set.univ + ν.real Set.univ := by
    have h1 : Q.real {ε | Y ω ε ≤ x} ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ _)
    have h2 : ν.real {z | g z ≤ x} ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := Q) (s := {ε | Y ω ε ≤ x})],
      by linarith [measureReal_nonneg (μ := ν) (s := {z | g z ≤ x})]⟩
  have hbdd_R : BddAbove (Set.range φ) := ⟨_, by rintro _ ⟨y, rfl⟩; exact hφ_le y⟩
  have hbdd_Q : BddAbove (Set.range fun q : ℚ ↦ φ (q : ℝ)) :=
    ⟨_, by rintro _ ⟨q, rfl⟩; exact hφ_le (q : ℝ)⟩
  refine le_antisymm (csSup_le (Set.range_nonempty φ) ?_)
    (ciSup_le fun q ↦ le_csSup hbdd_R ⟨(q : ℝ), rfl⟩)
  rintro _ ⟨x, rfl⟩; choose qn hqn using fun n : ℕ ↦
    exists_rat_btwn (lt_add_of_pos_right x (one_div_pos.mpr (by positivity : (0 : ℝ) < n + 1)))
  have htQ : Tendsto (fun n ↦ Q.real {ε | Y ω ε ≤ (qn n : ℝ)}) atTop (𝓝 (Q.real {ε | Y ω ε ≤ x})) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measureReal_le_add_one_div hYω x)
      (fun n ↦ measureReal_mono fun _ hz ↦ hz.trans (hqn n).1.le)
      (fun n ↦ measureReal_mono fun _ hz ↦ hz.trans (hqn n).2.le)
  have htν : Tendsto (fun n ↦ ν.real {z | g z ≤ (qn n : ℝ)}) atTop (𝓝 (ν.real {z | g z ≤ x})) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measureReal_le_add_one_div hg x)
      (fun n ↦ measureReal_mono fun _ hz ↦ hz.trans (hqn n).1.le)
      (fun n ↦ measureReal_mono fun _ hz ↦ hz.trans (hqn n).2.le)
  exact le_of_tendsto' ((htQ.sub htν).abs) fun n ↦ le_ciSup hbdd_Q (qn n)
/-- Measurability of the conditional Kolmogorov supremum distance (`Arxiv.tex:877`). -/
theorem measurable_sSup_kolmogorov {Ω Ξ Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Θ] (Q : Measure Ξ) [IsFiniteMeasure Q] (ν : Measure Θ) [IsFiniteMeasure ν]
    {Y : Ω → Ξ → ℝ} (hY : Measurable (Function.uncurry Y)) {g : Θ → ℝ} (hg : Measurable g) :
    Measurable (fun ω : Ω ↦
      sSup (Set.range fun x : ℝ ↦ |Q.real {ε | Y ω ε ≤ x} - ν.real {z | g z ≤ x}|)) := by
  have heq : (fun ω : Ω ↦
      sSup (Set.range fun x : ℝ ↦ |Q.real {ε | Y ω ε ≤ x} - ν.real {z | g z ≤ x}|)) =
      fun ω : Ω ↦ ⨆ q : ℚ, |Q.real {ε | Y ω ε ≤ (q : ℝ)} - ν.real {z | g z ≤ (q : ℝ)}| :=
    funext fun ω ↦ sSup_kolmogorov_eq_iSup_rat Q ν ω (hY.comp measurable_prodMk_left) hg
  rw [heq]; refine Measurable.iSup fun q ↦ continuous_abs.measurable.comp <|
    (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hY measurableSet_Iic))).sub
      measurable_const
/-- Positive semidefiniteness of the covariance matrix of linear multiplier forms. -/
theorem posSemidef_linear_bootstrapCovMatrix {ι : Type*} [Finite ι] {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) (k : ℝ) (T : ℕ) (W : ι → Fin T → ℝ) :
    (Matrix.of fun j₁ j₂ : ι ↦ ∑ r₁ : Fin T, ∑ r₂ : Fin T,
      W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k)).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι; let L : Matrix ι (Fin T) ℝ := Matrix.of W
  have hmat : (Matrix.of fun j₁ j₂ : ι ↦ ∑ r₁ : Fin T, ∑ r₂ : Fin T,
      W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k)) = L * kernelMatrix K k T * Lᴴ := by
    ext j₁ j₂; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, kernelMatrix_apply, L, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring
  rw [hmat]; exact (hK.posSemidef_kernelMatrix k T).mul_mul_conjTranspose_same L
/-- Exact centered multivariate Gaussian law of linear forms under `bootstrapMultiplierMeasure`. -/
theorem hasLaw_linear_bootstrapMultiplierMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℝ → ℝ} (hK : IsLagWindowKernel K) (k : ℝ) (T : ℕ) (W : ι → Fin T → ℝ) :
    HasLaw (fun ε : EuclideanSpace ℝ (Fin T) ↦ WithLp.toLp 2 (fun j : ι ↦ ∑ r : Fin T, W j r * ε r))
      (multivariateGaussian 0 (Matrix.of fun j₁ j₂ : ι ↦ ∑ r₁ : Fin T, ∑ r₂ : Fin T,
        W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k)))
      (bootstrapMultiplierMeasure K k T) := by
  let L : Matrix ι (Fin T) ℝ := Matrix.of W
  have hfun : (fun ε : EuclideanSpace ℝ (Fin T) ↦
      WithLp.toLp 2 (fun j : ι ↦ ∑ r : Fin T, W j r * ε r)) = fun ε ↦ L.toEuclideanLin ε + 0 := by
    ext ε j; simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcov : L * kernelMatrix K k T * L.transpose = Matrix.of fun j₁ j₂ : ι ↦ ∑ r₁ : Fin T,
      ∑ r₂ : Fin T, W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) := by
    ext j₁ j₂; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      kernelMatrix_apply, L, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring
  refine ⟨L.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable.congr
    (Eventually.of_forall fun ε ↦ by simpa using (congrFun hfun ε).symm), ?_⟩
  rw [bootstrapMultiplierMeasure_def, hfun,
    TauCeti.Probability.map_affine_multivariateGaussian 0 (hK.posSemidef_kernelMatrix k T) L 0,
    map_zero, add_zero, hcov]
/-- Exact conditional multivariate Gaussian law of `j ∈ ℋ ↦ √T (σ̂*_j - σ̂_j)`. -/
theorem hasLaw_sqrt_bootSampleAutocovLag_sub (X : ℤ → ℝ) (T : ℕ) (ℋ : Finset ℕ)
    {K : ℝ → ℝ} (hK : IsLagWindowKernel K) (k : ℝ) :
    HasLaw (fun ε : EuclideanSpace ℝ (Fin T) ↦ WithLp.toLp 2 (fun j : ℋ ↦
        Real.sqrt (T : ℝ) * (bootSampleAutocovLag X T ε j.1 - sampleAutocovLag X T j.1)))
      (multivariateGaussian 0 (Matrix.of fun j₁ j₂ : ℋ ↦ (T : ℝ)⁻¹ *
        ∑ i₁ ∈ Finset.Icc (j₁.1 + 1) T, ∑ i₂ ∈ Finset.Icc (j₂.1 + 1) T,
          secondOrderResidual X T j₁.1 i₁ * secondOrderResidual X T j₂.1 i₂ *
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k)))
      (bootstrapMultiplierMeasure K k T) := by
  let W (j : ℋ) (r : Fin T) : ℝ :=
    if j.1 ≤ r.1 then Real.sqrt (T : ℝ) * (T : ℝ)⁻¹ * secondOrderResidual X T j.1 (r.1 + 1) else 0
  have hlaw := hasLaw_linear_bootstrapMultiplierMeasure hK k T W
  have hfun : (fun ε : EuclideanSpace ℝ (Fin T) ↦ WithLp.toLp 2 (fun j : ℋ ↦
      Real.sqrt (T : ℝ) * (bootSampleAutocovLag X T ε j.1 - sampleAutocovLag X T j.1))) =
      fun ε ↦ WithLp.toLp 2 (fun j : ℋ ↦ ∑ r : Fin T, W j r * ε r) := by
    ext ε j; simp only [bootSampleAutocovLag_sub_sampleAutocovLag, Finset.mul_sum, W]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
  have hcov : (Matrix.of fun j₁ j₂ : ℋ ↦ ∑ r₁ : Fin T, ∑ r₂ : Fin T,
      W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k)) =
      Matrix.of fun j₁ j₂ : ℋ ↦ (T : ℝ)⁻¹ *
        ∑ i₁ ∈ Finset.Icc (j₁.1 + 1) T, ∑ i₂ ∈ Finset.Icc (j₂.1 + 1) T,
          secondOrderResidual X T j₁.1 i₁ * secondOrderResidual X T j₂.1 i₂ *
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k) := by
    ext j₁ j₂; simp only [Matrix.of_apply]; rcases eq_or_ne T 0 with rfl | hT0
    · simp
    · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      have hscale : (√(T : ℝ) * (T : ℝ)⁻¹) * (√(T : ℝ) * (T : ℝ)⁻¹) = (T : ℝ)⁻¹ := by
        rw [show (√(T : ℝ) * (T : ℝ)⁻¹) * (√(T : ℝ) * (T : ℝ)⁻¹) =
          (√(T : ℝ) ^ 2 * (T : ℝ)⁻¹) * (T : ℝ)⁻¹ by ring,
          Real.sq_sqrt hT_pos.le, mul_inv_cancel₀ hT_pos.ne', one_mul]
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      let f₁ (i₁ : ℕ) : ℝ := ∑ i₂ ∈ Finset.Icc (j₂.1 + 1) T,
        (T : ℝ)⁻¹ * (secondOrderResidual X T j₁.1 i₁ * secondOrderResidual X T j₂.1 i₂ *
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k))
      let g₁ (r₁ : Fin T) : ℝ := ∑ r₂ : Fin T,
        W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k)
      rw [← sum_fin_ite_eq_sum_Icc T j₁.1 f₁ g₁]
      · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; by_cases hr₁ : j₁.1 ≤ r₁.1 <;> simp [g₁, W, hr₁]
      · intro r₁ hr₁; dsimp only [f₁, g₁]
        rw [← sum_fin_ite_eq_sum_Icc T j₂.1
          (fun i₂ ↦ (T : ℝ)⁻¹ * (secondOrderResidual X T j₁.1 (r₁.1 + 1) *
            secondOrderResidual X T j₂.1 i₂ * K ((((r₁.1 + 1 : ℕ) : ℝ) - (i₂ : ℝ)) / k)))
          (fun r₂ ↦ W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k))]
        · refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
          by_cases hr₂ : j₂.1 ≤ r₂.1 <;> simp [W, hr₁, hr₂]
        · intro r₂ hr₂; dsimp only [W]; rw [ite_eq_left hr₁, ite_eq_left hr₂]
          rw [show (((r₁.1 + 1 : ℕ) : ℝ) - ((r₂.1 + 1 : ℕ) : ℝ)) / k =
            ((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k by push_cast; ring]
          linear_combination (secondOrderResidual X T j₁.1 (r₁.1 + 1) *
            secondOrderResidual X T j₂.1 (r₂.1 + 1) * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k)) * hscale
  rwa [hfun, ← hcov]

/-- Exact Gaussian $L^q$ norm identity for linear multiplier forms. -/
theorem eLpNorm_linear_bootstrapMultiplierMeasure_eq {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    (k : ℝ) (T : ℕ) (w : Fin T → ℝ) (q : ℝ) :
    (eLpNorm (fun ε : EuclideanSpace ℝ (Fin T) ↦ ∑ r : Fin T, w r * ε r)
        (ENNReal.ofReal q) (bootstrapMultiplierMeasure K k T)).toReal =
      (eLpNorm id (ENNReal.ofReal q) (gaussianReal 0 1)).toReal *
        Real.sqrt (∑ r₁ : Fin T, ∑ r₂ : Fin T, K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) * w r₁ * w r₂) :=
  by
    set μ := bootstrapMultiplierMeasure K k T; let u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 w
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin T)) := innerSL ℝ u
    have hL : (fun ε : EuclideanSpace ℝ (Fin T) ↦ ∑ r : Fin T, w r * ε r) = L := by
      ext ε; simp [L, u, PiLp.inner_apply, mul_comm]
    let v : ℝ := Var[L; μ]; have hv_nn : 0 ≤ v := variance_nonneg L μ
    have hv_eq : v = ∑ r₁ : Fin T, ∑ r₂ : Fin T,
        K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) * w r₁ * w r₂ := by
      dsimp only [v, μ]
      rw [bootstrapMultiplierMeasure_def, ← covariance_self L.measurable.aemeasurable]
      change cov[fun ε ↦ ⟪u, ε⟫, fun ε ↦ ⟪u, ε⟫; multivariateGaussian 0 (kernelMatrix K k T)] = _
      rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id u u,
        covarianceBilin_multivariateGaussian (hK.posSemidef_kernelMatrix k T)]
      simp only [u, dotProduct, Matrix.mulVec, kernelMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring
    have hmean : μ[L] = 0 := by
      rw [IsGaussian.integral_dual L, integral_id_bootstrapMultiplierMeasure, map_zero]
    have hmap : μ.map L = (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt v * z) := by
      rw [IsGaussian.map_eq_gaussianReal L, hmean, gaussianReal_map_const_mul (Real.sqrt v),
        mul_zero]; congr 1; ext; simp [v, Real.sq_sqrt hv_nn]
    have heLp : eLpNorm L (ENNReal.ofReal q) μ =
        ‖Real.sqrt v‖ₑ * eLpNorm id (ENNReal.ofReal q) (gaussianReal 0 1) := by
      have h1 := (eLpNorm_map_measure (f := L) (g := id) (p := ENNReal.ofReal q) (μ := μ)
        aestronglyMeasurable_id L.measurable.aemeasurable).symm
      have h2 := eLpNorm_map_measure (f := fun z : ℝ ↦ Real.sqrt v * z) (g := id)
        (p := ENNReal.ofReal q) (μ := gaussianReal 0 1) aestronglyMeasurable_id
        (measurable_const_mul _).aemeasurable
      simp only [Function.id_comp] at h1 h2; rw [h1, hmap, h2]
      exact eLpNorm_const_smul (Real.sqrt v) id (ENNReal.ofReal q) (gaussianReal 0 1)
    rw [hL, heLp, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg v),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg v), hv_eq, mul_comm]

/-- Conditional Gaussian $L^q$ moment bound (`\eqref{eq.half_Cov}`, `Arxiv.tex:2105-2108`). -/
theorem eLpNorm_linear_bootstrapMultiplierMeasure_le {q : ℝ} (hq : 1 ≤ q) :
    ∃ Cq > 0, ∀ {K : ℝ → ℝ}, IsLagWindowKernel K → ∀ {k : ℝ}, 0 < k →
      ∀ (T : ℕ) (w : Fin T → ℝ),
        (eLpNorm (fun ε : EuclideanSpace ℝ (Fin T) ↦ ∑ r : Fin T, w r * ε r)
            (ENNReal.ofReal q) (bootstrapMultiplierMeasure K k T)).toReal ≤
          Cq * Real.sqrt (2 * ∑' s : ℕ, K ((s : ℝ) / k)) * Real.sqrt (∑ r : Fin T, (w r) ^ 2) := by
  let Cq : ℝ := (eLpNorm id (ENNReal.ofReal q) (gaussianReal 0 1)).toReal
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hmem : MemLp id (ENNReal.ofReal q) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (ENNReal.ofReal q) ENNReal.ofReal_ne_top
  have hne0 : eLpNorm id (ENNReal.ofReal q) (gaussianReal 0 1) ≠ 0 := fun h0 ↦ by
    have hvar : Var[id; gaussianReal 0 1] = 0 := by
      rw [variance_congr ((eLpNorm_eq_zero_iff hq0).mp h0), variance_zero]
    rw [variance_id_gaussianReal] at hvar; norm_num at hvar
  have hCq_pos : 0 < Cq := ENNReal.toReal_pos hne0 hmem.eLpNorm_ne_top
  refine ⟨Cq, hCq_pos, fun {K} hK {k} hk T w ↦ ?_⟩
  rw [eLpNorm_linear_bootstrapMultiplierMeasure_eq hK k T w q]
  let u (n : ℕ) : ℝ := if h : n < T then w ⟨n, h⟩ else 0
  have hwu (r : Fin T) : w r = u r.1 := by simp [u, r.isLt]
  have hsum_range : (∑ r₁ : Fin T, ∑ r₂ : Fin T, K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) * w r₁ * w r₂) =
      ∑ i₁ ∈ range T, ∑ i₂ ∈ range T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u i₁ * u i₂ := by
    simp_rw [hwu]; rw [Fin.sum_univ_eq_sum_range
      (fun i₁ ↦ ∑ r₂ : Fin T, K (((i₁ : ℝ) - (r₂.1 : ℝ)) / k) * u i₁ * u r₂.1) T]
    exact sum_congr rfl fun i₁ _ ↦
      Fin.sum_univ_eq_sum_range (fun i₂ ↦ K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u i₁ * u i₂) T
  have hsq_range : (∑ i ∈ range T, (u i) ^ 2) = ∑ r : Fin T, (w r) ^ 2 := by
    simp_rw [hwu]; exact (Fin.sum_univ_eq_sum_range (fun i ↦ (u i) ^ 2) T).symm
  have hv_le : ∑ r₁ : Fin T, ∑ r₂ : Fin T, K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) * w r₁ * w r₂ ≤
      (2 * ∑' s : ℕ, K ((s : ℝ) / k)) * ∑ r : Fin T, (w r) ^ 2 := by
    refine (le_abs_self _).trans ?_; rw [hsum_range]
    refine (abs_sum_nat_kernel_mul_le hK hk (range T) (range T) u u).trans_eq ?_
    rw [hsq_range, mul_assoc, Real.mul_self_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hB_nn : 0 ≤ 2 * ∑' s : ℕ, K ((s : ℝ) / k) :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ hK.nonneg _)
  have hsqrt := (Real.sqrt_le_sqrt hv_le).trans_eq (Real.sqrt_mul hB_nn _)
  exact (mul_le_mul_of_nonneg_left hsqrt hCq_pos.le).trans_eq (mul_assoc _ _ _).symm
/-- Genuine-carrier non-vacuity witness for `BootstrapProcedure`. -/
theorem exists_nontrivial_bootstrap_witness :
    ∃ (K : ℝ → ℝ) (X : ℤ → ℝ) (δ : Fin 2 → ℝ),
      IsLagWindowKernel K ∧ secondOrderResidual X 2 1 2 ≠ 0 ∧
      IsProbabilityMeasure (bootstrapMultiplierMeasure K 1 2) ∧
      cov[fun ε ↦ ε 0, fun ε ↦ ε 1; bootstrapMultiplierMeasure K 1 2] = Real.exp (-1 / 2) ∧
      sampleQuantile 2 (by decide) δ (1 / 2) = 1 ∧
      inAutocovConfBand X 2 {0} (singleton_nonempty 0) (fun _ ↦ 1) 1 ∧
      rejectAutocovNull X 2 {0} (singleton_nonempty 0) (fun _ ↦ 10) 1 := by
  let K (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)
  let X (i : ℤ) : ℝ := if i = 1 then 1 else -1; let δ : Fin 2 → ℝ := ![1, 3]
  have hK : IsLagWindowKernel K := isLagWindowKernel_gaussian
  have hres : secondOrderResidual X 2 1 2 ≠ 0 := by
    rw [secondOrderResidual_apply, sampleAutocovLag_apply]; norm_num [X, Icc_eq_cons_Ico]
  have hcov : cov[fun ε ↦ ε 0, fun ε ↦ ε 1; bootstrapMultiplierMeasure K 1 2] =
      Real.exp (-1 / 2) := by
    rw [hK.covariance_eval_bootstrapMultiplierMeasure 1 2 0 1]; dsimp only [K]; congr 1; norm_num
  have hq : sampleQuantile 2 (by decide) δ (1 / 2) = 1 := by
    have hle1 : sampleQuantile 2 (by decide) δ (1 / 2) ≤ 1 := by
      rw [sampleQuantile_of_le_one 2 (by decide) δ (by norm_num)]
      refine min'_le _ (δ 0) (mem_image_of_mem δ (mem_filter.mpr ⟨mem_univ 0, ?_⟩))
      simp [Fin.sum_univ_two, δ]
    obtain ⟨b, hb⟩ := sampleQuantile_mem_range 2 (by decide) δ (1 / 2); fin_cases b
    · exact hb.symm
    · exfalso; have hb3 : 3 = sampleQuantile 2 (by decide) δ (1 / 2) := hb; linarith
  have hX0 : sampleAutocovLag X 2 0 = 1 := by
    rw [sampleAutocovLag_apply]; norm_num [X, Icc_eq_cons_Ico]
  have hband : inAutocovConfBand X 2 {0} (singleton_nonempty 0) (fun _ ↦ 1) 1 := by
    rw [inAutocovConfBand_iff, sup'_singleton, hX0]; norm_num
  have hrej : rejectAutocovNull X 2 {0} (singleton_nonempty 0) (fun _ ↦ 10) 1 := by
    rw [rejectAutocovNull_iff, sup'_singleton, hX0]
    have hsqrt : (1 : ℝ) < √2 := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by norm_num)
    norm_num at *; linarith
  exact ⟨K, X, δ, hK, hres, inferInstance, hcov, hq, hband, hrej⟩
end Papers.arxiv_2110_14067
