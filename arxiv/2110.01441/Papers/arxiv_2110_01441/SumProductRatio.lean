/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2110_01441.AlgebraOfRandomVariables

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Sum and Sample Mean of Random Variables (Section 6.1, Example 6.3)

This module formalizes Example 6.3 (`SamplingDistrTheory.tex`, lines 762–797) of Luigi Negro,
*"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`) (Example 6.4 follows in
`ProductRatioReciprocal.lean`):

1. **Coordinate sum (`sumCoord_isAbsContRealRV`, `sumCoordDensity_eq_integral_hyperplane`)**:
   * Sum `Y = ∑ i, X_i` via Corollary 4.5 (`distribution_isAbsContRealRV_of_ge`) and its
     hyperplane parametrization over `EuclideanSpace ℝ (Fin (k - 1))`.
2. **Two-variable convolution (`sum_two_indep_isAbsContRealRV`)**:
   * Convolution density `y ↦ ∫ t, f₁ t * f₂ (y - t)` for `k = 2` independent absolutely
     continuous real random variables.
3. **Sample mean (`sampleMeanDensity`, `sampleMean_isAbsContRealRV`)**:
   * Density of `Z = (1 / k) ∑ i, X_i` for i.i.d. `X_i` with the exact normalization factor `√k`
     (correcting the printed factor `k` in `SamplingDistrTheory.tex` line 794, accompanied by a
     compiling counterexample `sampleMean_erratum_counterexample`).

## Main declarations

* `Papers.«arxiv-2110.01441».sumCoordDensity`
* `Papers.«arxiv-2110.01441».sumCoord_isAbsContRealRV`
* `Papers.«arxiv-2110.01441».sumHyperplaneParam`
* `Papers.«arxiv-2110.01441».sumCoordDensity_eq_integral_hyperplane`
* `Papers.«arxiv-2110.01441».sum_two_indep_isAbsContRealRV`
* `Papers.«arxiv-2110.01441».sampleMeanDensity`
* `Papers.«arxiv-2110.01441».sampleMean_isAbsContRealRV`
* `Papers.«arxiv-2110.01441».sampleMean_erratum_counterexample`

## Source correspondence

* `SamplingDistrTheory.tex` (Section 6.1, Example 6.3, lines
  762–797).

## Formalization notes

* In `SamplingDistrTheory.tex` (Section 6.1, Example 6.3, line 794), the sample mean
  `Z = (1 / k) ∑_{i=1}^k X_i` is written as
  `f_Z(y) = k f_Y(ky) = k ∫_{∑ x_i = ky} ∏ f(x_i) dℋ^{k-1}`,
  omitting the `1 / √k` Jacobian factor inside `f_Y(ky)`. The true prefactor is `k / √k = √k`
  (`sampleMean_isAbsContRealRV`, `sampleMean_erratum_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2110_01441

private def realToEucl1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
      map_add' := fun a b ↦ by ext i; simp
      map_smul' := fun c a ↦ by ext i; simp }
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by ext x i; simp [Subsingleton.elim (0 : Fin 1) i])
    (by ext; change (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)).ofLp 0 = 1; rfl)
  norm_map' := fun t ↦ by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma realToEucl1_apply (t : ℝ) : (realToEucl1 t).ofLp 0 = t := rfl

private lemma realToEucl1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realToEucl1.symm x = x.ofLp 0 :=
  rfl

private lemma det_one_add_ones_vecMulVec (m : ℕ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) +
      Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ))).det =
    (m : ℝ) + 1 := by
  have hmat :
      (1 : Matrix (Fin m) (Fin m) ℝ) +
        Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ (1 : ℝ)) =
      1 + Matrix.replicateCol Unit (fun _ : Fin m ↦ (1 : ℝ)) *
        Matrix.replicateRow Unit (fun _ : Fin m ↦ (1 : ℝ)) := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

/-! ### Example 6.3: Sum of Random Variables and Sample Mean (`\label{Sum}`) -/

section SumAndSampleMean

/-- Explicit density `f_Y(y) = ∫_{∑ x_i = y} (f_X(x) / √k) dμHE[k - 1](x)` of the coordinate sum
`Y = ∑ i, X_i` (`SamplingDistrTheory.tex`, line 770). -/
def sumCoordDensity (k : ℕ) (f_X : EuclideanSpace ℝ (Fin k) → ℝ) (y : ℝ) : ℝ :=
  ∫ x in {x : EuclideanSpace ℝ (Fin k) | ∑ i, x.ofLp i = y},
    f_X x / Real.sqrt k ∂μHE[k - 1]

/-- **Example 6.3(i) (`\label{Sum}`)**: if `X : Ω → EuclideanSpace ℝ (Fin k)` (`k ≥ 1`) is an
absolutely continuous random vector with density `f_X`, then `Y = ∑ i, X_i` is an absolutely
continuous real random variable with density `sumCoordDensity k f_X`. -/
theorem sumCoord_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) :
    IsAbsContRealRV (fun ω ↦ ∑ i, (X ω).ofLp i) P (sumCoordDensity k f_X) := by
  let sumLin : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    ∑ i : Fin k, EuclideanSpace.proj (𝕜 := ℝ) i
  have hsum_apply (x : EuclideanSpace ℝ (Fin k)) : sumLin x = ∑ i, x.ofLp i := by
    simp [sumLin]
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ ∑ i, x.ofLp i
  have hφ_eq : φ = sumLin := funext fun x ↦ (hsum_apply x).symm
  have hφ_lip : LocallyLipschitz φ := by
    rw [hφ_eq]
    exact sumLin.contDiff.locallyLipschitz
  have hnorm_fd (x : EuclideanSpace ℝ (Fin k)) : ‖fderiv ℝ φ x‖ = Real.sqrt k := by
    rw [hφ_eq, sumLin.fderiv]
    let v₁ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun _ : Fin k ↦ (1 : ℝ)
    have hv₁_norm : ‖v₁‖ = Real.sqrt k := by
      rw [EuclideanSpace.norm_eq]
      simp [v₁]
    have hsum_v₁ : sumLin v₁ = k := by
      simp [sumLin, v₁]
    have hle : ‖sumLin‖ ≤ Real.sqrt k := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg k) fun z ↦ ?_
      have hinner : sumLin z = ⟪v₁, z⟫ := by
        rw [PiLp.inner_apply]
        simp [sumLin, v₁]
      rw [hinner]
      calc |⟪v₁, z⟫| ≤ ‖v₁‖ * ‖z‖ := abs_real_inner_le_norm v₁ z
        _ = Real.sqrt k * ‖z‖ := by rw [hv₁_norm]
    have hge : Real.sqrt k ≤ ‖sumLin‖ := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
      have hv₁_pos : 0 < ‖v₁‖ := by rw [hv₁_norm]; exact Real.sqrt_pos.mpr hk_pos
      have h1 := sumLin.le_opNorm v₁
      rw [hsum_v₁, hv₁_norm, Real.norm_of_nonneg hk_pos.le] at h1
      have h2 : (k : ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk_pos.le).symm
      nlinarith
    exact le_antisymm hle hge
  have hrank : ∀ᵐ x ∂volume, 0 < ‖fderiv ℝ φ x‖ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [hnorm_fd]
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk))
  have hdist := distribution_isAbsContRealRV_of_ge hk hX hφ_lip hrank
  have hsurj : Surjective φ := by
    intro y
    refine ⟨WithLp.toLp 2 fun i : Fin k ↦ if i = ⟨0, hk⟩ then y else 0, ?_⟩
    simp [φ]
  have hdens_eq (y : ℝ) : realImageDensityOfGe φ f_X y = sumCoordDensity k f_X y := by
    rw [realImageDensityOfGe_def]
    dsimp only [sumCoordDensity]
    rw [ite_eq_left (mem_range.mpr (hsurj y))]
    simp_rw [hnorm_fd]
    rfl
  have hcomp : (fun ω ↦ ∑ i, (X ω).ofLp i) = φ ∘ X := rfl
  rw [hcomp]
  refine ⟨hdist.1, hdist.2.1.congr (Filter.Eventually.of_forall hdens_eq), ?_, ?_⟩
  · filter_upwards [hdist.2.2.1] with y hy
    rwa [← hdens_eq y]
  · rw [hdist.2.2.2]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hdens_eq y]

/-- Hyperplane parametrization `ψ_y(u) = (u_0, ..., u_{k-2}, y - ∑ u_j)` of
`{x ∈ ℝ^k | ∑ x_i = y}` (`SamplingDistrTheory.tex`, line 772). -/
def sumHyperplaneParam (k : ℕ) (y : ℝ)
    (u : EuclideanSpace ℝ (Fin (k - 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦
    if h : i.1 < k - 1 then u.ofLp ⟨i.1, h⟩ else y - ∑ j : Fin (k - 1), u.ofLp j

private def sumHyperplaneLinear (k : ℕ) :
    EuclideanSpace ℝ (Fin (k - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 fun i : Fin k ↦
    if h : i.1 < k - 1 then v.ofLp ⟨i.1, h⟩ else -∑ j : Fin (k - 1), v.ofLp j
  map_add' v w := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs with hi
    · rfl
    · simp [Finset.sum_add_distrib, neg_add_rev, add_comm]
  map_smul' c v := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with hi <;> simp [Finset.mul_sum]

private lemma mJacobian_sumHyperplaneParam {k : ℕ} (hk : 1 ≤ k) (y : ℝ)
    (u : EuclideanSpace ℝ (Fin (k - 1))) :
    mJacobian (k - 1) (sumHyperplaneParam k y) u = Real.sqrt k := by
  let L := (sumHyperplaneLinear k).toContinuousLinearMap
  have hdiff : sumHyperplaneParam k y =
      fun v ↦ L v + WithLp.toLp 2 fun i : Fin k ↦ if i.1 < k - 1 then 0 else y := by
    ext v i
    dsimp only [sumHyperplaneParam, L, sumHyperplaneLinear, LinearMap.coe_toContinuousLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp only [WithLp.ofLp_add, Pi.add_apply]
    by_cases hi : i.1 < k - 1 <;> simp [hi, sub_eq_neg_add]
  have hfd : fderiv ℝ (sumHyperplaneParam k y) u = L := by
    rw [hdiff]
    exact (L.hasFDerivAt.add_const _).fderiv
  rw [mJacobian_def, hfd, mJacobianLinear_eq_sqrt_det_gram]
  congr 1
  let vGram : Fin (k - 1) → EuclideanSpace ℝ (Fin k) :=
    fun j ↦ L.toLinearMap ((EuclideanSpace.basisFun (Fin (k - 1)) ℝ) j)
  have hvGram_apply (j : Fin (k - 1)) (i : Fin k) :
      (vGram j).ofLp i = if h : i.1 < k - 1 then (if (⟨i.1, h⟩ : Fin (k - 1)) = j then 1 else 0)
        else -1 := by
    dsimp only [vGram, L, LinearMap.coe_toContinuousLinearMap, sumHyperplaneLinear,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.basisFun_apply]
    by_cases hi : i.1 < k - 1
    · rw [dite_eq_left hi, dite_eq_left hi]
      by_cases hij : (⟨i.1, hi⟩ : Fin (k - 1)) = j
      · subst hij; simp
      · simp [hij]
    · rw [dite_eq_right hi, dite_eq_right hi]
      simp [EuclideanSpace.single, PiLp.single_apply]
  have hgram_entry (a c : Fin (k - 1)) :
      Matrix.gram ℝ vGram a c = (if a = c then (1 : ℝ) else 0) + 1 := by
    rw [Matrix.gram_apply, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hcast : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hsplit : (∑ i : Fin k, (vGram c).ofLp i * (vGram a).ofLp i) =
        (∑ j : Fin (k - 1), (vGram c).ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩ *
          (vGram a).ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩) +
        (vGram c).ofLp ⟨k - 1, Nat.sub_lt (Nat.succ_le_iff.mp hk) zero_lt_one⟩ *
          (vGram a).ofLp ⟨k - 1, Nat.sub_lt (Nat.succ_le_iff.mp hk) zero_lt_one⟩ := by
      rw [← Fin.sum_congr' _ hcast, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    have hlast_c : (vGram c).ofLp ⟨k - 1, Nat.sub_lt (Nat.succ_le_iff.mp hk) zero_lt_one⟩ = -1 := by
      rw [hvGram_apply]; simp
    have hlast_a : (vGram a).ofLp ⟨k - 1, Nat.sub_lt (Nat.succ_le_iff.mp hk) zero_lt_one⟩ = -1 := by
      rw [hvGram_apply]; simp
    have hsum_head :
        (∑ j : Fin (k - 1), (vGram c).ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩ *
          (vGram a).ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩) =
        if a = c then 1 else 0 := by
      have hterm (j : Fin (k - 1)) :
          (vGram c).ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩ *
            (vGram a).ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩ =
          if j = c ∧ j = a then 1 else 0 := by
        rw [hvGram_apply, hvGram_apply, dite_eq_left j.2, dite_eq_left j.2]
        simp only [Fin.eta]
        by_cases hjc : j = c <;> by_cases hja : j = a <;> simp [hjc, hja]
      simp_rw [hterm]
      by_cases hac : a = c
      · subst hac; simp
      · rw [ite_eq_right (fun h ↦ hac h)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right (fun h ↦ hac (h.2.symm.trans h.1))]
    rw [hsum_head, hlast_c, hlast_a]
    ring
  have hgram_eq : Matrix.gram ℝ vGram =
      (1 : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) +
        Matrix.vecMulVec (fun _ : Fin (k - 1) ↦ (1 : ℝ)) (fun _ : Fin (k - 1) ↦ (1 : ℝ)) := by
    ext a c
    rw [hgram_entry]
    simp [Matrix.one_apply, Matrix.vecMulVec_apply]
  rw [hgram_eq, det_one_add_ones_vecMulVec, Nat.cast_sub hk, Nat.cast_one]
  ring

/-- **Example 6.3 (`\label{Sum}`, hyperplane formula, line 775)**: for nonnegative measurable `f_X`,
`sumCoordDensity k f_X y = ∫_{ℝ^{k-1}} f_X(u, y - ∑ u_j) du`. -/
theorem sumCoordDensity_eq_integral_hyperplane {k : ℕ} (hk : 1 ≤ k)
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ} (hf_meas : Measurable f_X)
    (hf_nn : ∀ x, 0 ≤ f_X x) (y : ℝ) :
    sumCoordDensity k f_X y =
      ∫ u : EuclideanSpace ℝ (Fin (k - 1)), f_X (sumHyperplaneParam k y u) := by
  let ψ := sumHyperplaneParam k y
  have hψ_lip : LocallyLipschitz ψ := by
    let L := (sumHyperplaneLinear k).toContinuousLinearMap
    have hdiff : ψ = fun v ↦ L v + WithLp.toLp 2 fun i : Fin k ↦ if i.1 < k - 1 then 0 else y := by
      ext v i
      dsimp only [ψ, sumHyperplaneParam, L, sumHyperplaneLinear,
        LinearMap.coe_toContinuousLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [WithLp.ofLp_add, Pi.add_apply]
      by_cases hi : i.1 < k - 1 <;> simp [hi, sub_eq_neg_add]
    rw [hdiff]
    exact (L.contDiff.add contDiff_const).locallyLipschitz
  have hψ_inj : Injective ψ := by
    intro u₁ u₂ h
    ext j
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp ⟨j.1,
      Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩) h
    dsimp only [ψ, sumHyperplaneParam] at hi
    rwa [dite_eq_left j.2, dite_eq_left j.2] at hi
  have hψ_range : range ψ = {x : EuclideanSpace ℝ (Fin k) | ∑ i, x.ofLp i = y} := by
    ext x
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩
      have hcast : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [← Fin.sum_congr' _ hcast, Fin.sum_univ_castSucc]
      have hhead : (∑ j : Fin (k - 1),
          (ψ u).ofLp (Fin.cast hcast j.castSucc)) = ∑ j : Fin (k - 1), u.ofLp j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [ψ, sumHyperplaneParam]
      have hlast : (ψ u).ofLp (Fin.cast hcast (Fin.last (k - 1))) =
          y - ∑ j : Fin (k - 1), u.ofLp j := by
        simp [ψ, sumHyperplaneParam]
      rw [hhead, hlast]
      ring
    · intro hx
      let u : EuclideanSpace ℝ (Fin (k - 1)) :=
        WithLp.toLp 2 fun j : Fin (k - 1) ↦
          x.ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩
      refine ⟨u, ?_⟩
      ext i
      dsimp only [ψ, sumHyperplaneParam, u]
      split_ifs with hi
      · rfl
      · have hcast : k - 1 + 1 = k := Nat.sub_add_cancel hk
        have hi_eq : i = Fin.cast hcast (Fin.last (k - 1)) := by
          ext; have := i.2; simp; omega
        have hx' := hx
        rw [← Fin.sum_congr' _ hcast, Fin.sum_univ_castSucc] at hx'
        have hhead : (∑ j : Fin (k - 1), x.ofLp (Fin.cast hcast j.castSucc)) =
            ∑ j : Fin (k - 1), x.ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩ := rfl
        rw [hi_eq, ← hx', hhead]
        ring
  have hk_pos : (0 : ℝ) < Real.sqrt k :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk))
  have hmeas_g :
      Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ENNReal.ofReal (f_X x / Real.sqrt k)) :=
    ENNReal.measurable_ofReal.comp (hf_meas.div_const _)
  have hlint :
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin k) | ∑ i, x.ofLp i = y},
        ENNReal.ofReal (f_X x / Real.sqrt k) ∂μHE[k - 1]) =
      ∫⁻ u : EuclideanSpace ℝ (Fin (k - 1)), ENNReal.ofReal (f_X (ψ u)) := by
    rw [← hψ_range, ← image_univ,
      parametrizedManifold_lintegral_image hψ_lip MeasurableSet.univ hψ_inj.injOn hmeas_g,
      setLIntegral_univ]
    refine lintegral_congr fun u ↦ ?_
    rw [mJacobian_sumHyperplaneParam hk y u,
      ← ENNReal.ofReal_mul hk_pos.le,
      mul_div_cancel₀ _ hk_pos.ne']
  rw [sumCoordDensity,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ div_nonneg (hf_nn x) hk_pos.le)
      (hf_meas.div_const _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ hf_nn (ψ u))
      (hf_meas.comp hψ_lip.continuous.measurable).aestronglyMeasurable,
    hlint]

private lemma exists_measurable_nonneg_density_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ} (hX : IsAbsContRealRV X P f) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧ g =ᵐ[volume] f ∧ IsAbsContRealRV X P g := by
  let g : ℝ → ℝ := fun t ↦ max (hX.2.1.mk f t) 0
  have hg_meas : Measurable g := hX.2.1.measurable_mk.max measurable_const
  have hg_ae : g =ᵐ[volume] f := by
    filter_upwards [hX.2.1.ae_eq_mk, hX.2.2.1] with t hmk hnn
    dsimp [g]
    rw [← hmk]
    exact max_eq_left hnn
  have hwith : P.map X = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
    rw [hX.2.2.2]
    exact withDensity_congr_ae (hg_ae.symm.mono fun t ht ↦ by dsimp only; rw [ht])
  exact ⟨g, hg_meas, fun _ ↦ le_max_right _ _, hg_ae,
    ⟨hX.1, hg_meas.aemeasurable, ae_of_all _ fun _ ↦ le_max_right _ _, hwith⟩⟩

/-- **Example 6.3(ii) (`\label{Sum}`, `k = 2` convolution formula, line 780)**: if `X₁, X₂ : Ω → ℝ`
are independent absolutely continuous real random variables with densities `f₁, f₂`,
then `X₁ + X₂` is an absolutely continuous real random variable with density
`y ↦ ∫ t : ℝ, f₁ t * f₂ (y - t)`. -/
theorem sum_two_indep_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hind : IndepFun X₁ X₂ P)
    (hX₁ : IsAbsContRealRV X₁ P f₁) (hX₂ : IsAbsContRealRV X₂ P f₂) :
    IsAbsContRealRV (fun ω ↦ X₁ ω + X₂ ω) P (fun y ↦ ∫ t : ℝ, f₁ t * f₂ (y - t)) := by
  obtain ⟨g₁, hg₁_meas, hg₁_nn, hg₁_ae, hgX₁⟩ := exists_measurable_nonneg_density_real hX₁
  obtain ⟨g₂, hg₂_meas, hg₂_nn, hg₂_ae, hgX₂⟩ := exists_measurable_nonneg_density_real hX₂
  let Xfam : Fin 2 → Ω → ℝ := ![X₁, X₂]
  let ffam : Fin 2 → ℝ → ℝ := ![g₁, g₂]
  have hind_fam : iIndepFun Xfam P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS_eq : S = ({0, 1} : Finset (Fin 2)) := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]
      simpa [Xfam] using
        hind.measure_inter_preimage_eq_mul (sets 0) (sets 1) (hsets 0 h0) (hsets 1 h1)
    · have hS_eq : S = ({0} : Finset (Fin 2)) := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]; simp
    · have hS_eq : S = ({1} : Finset (Fin 2)) := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]; simp
    · have hS_eq : S = ∅ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]; simp
  have hX_vec := isAbsContRandomVec_of_iIndepFun (f := ffam) hind_fam fun i ↦ by
    fin_cases i
    · simpa [Xfam, ffam] using hgX₁
    · simpa [Xfam, ffam] using hgX₂
  have hsum_vec := sumCoord_isAbsContRealRV (by decide : 1 ≤ 2) hX_vec
  have hsum_eq :
      (fun ω ↦ ∑ i : Fin 2,
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun j : Fin 2 ↦ Xfam j ω).ofLp i) =
      fun ω ↦ X₁ ω + X₂ ω := by
    ext ω; simp [Fin.sum_univ_two, Xfam]
  rw [hsum_eq] at hsum_vec
  let e1m : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := realToEucl1.toHomeomorph.toMeasurableEquiv
  have he1_mp : MeasurePreserving e1m volume volume := realToEucl1.measurePreserving
  have hmp_sub (y : ℝ) : MeasurePreserving (fun t : ℝ ↦ y - t) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) y).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hdens_eq (y : ℝ) :
      sumCoordDensity 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, ffam i (x.ofLp i)) y =
        ∫ t : ℝ, f₁ t * f₂ (y - t) := by
    have hf_prod_meas :
        Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, ffam i (x.ofLp i)) := by
      simp only [Fin.prod_univ_two, ffam, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (hg₁_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable).mul
        (hg₂_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable)
    have hf_prod_nn (x : EuclideanSpace ℝ (Fin 2)) :
        0 ≤ ∏ i : Fin 2, ffam i (x.ofLp i) := by
      simp only [Fin.prod_univ_two, ffam, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_nonneg (hg₁_nn _) (hg₂_nn _)
    rw [sumCoordDensity_eq_integral_hyperplane (by decide : 1 ≤ 2) hf_prod_meas hf_prod_nn y,
      ← he1_mp.map_eq, e1m.measurableEmbedding.integral_map]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_ae, (hmp_sub y).quasiMeasurePreserving.ae hg₂_ae] with t ht1 ht2
    simp [e1m, sumHyperplaneParam, Fin.prod_univ_two, ffam, realToEucl1_apply, ht1, ht2]
  refine ⟨hsum_vec.1, hsum_vec.2.1.congr (Filter.Eventually.of_forall hdens_eq), ?_, ?_⟩
  · filter_upwards [hsum_vec.2.2.1] with y hy
    rwa [← hdens_eq y]
  · rw [hsum_vec.2.2.2]
    exact withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hdens_eq y])

private lemma map_withDensity_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (hmp : MeasurePreserving e μ ν) (g : α → ℝ≥0∞) :
    (μ.withDensity g).map e = ν.withDensity (g ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← hmp.map_eq, ← lintegral_indicator (e.measurable hs),
    ← lintegral_indicator hs, e.measurableEmbedding.lintegral_map]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ s <;> simp [hx]

/-- Corrected density of the sample mean `Z = (1 / k) ∑_{i=1}^k X_i` for i.i.d. random variables
with common density `f`: `f_Z(y) = √k ∫_{∑ x_i = k y} ∏_{i=1}^k f(x_i) dμHE[k - 1](x)`
(correcting the printed prefactor `k` in `SamplingDistrTheory.tex`, line 794). -/
def sampleMeanDensity (k : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.sqrt k *
    ∫ x in {x : EuclideanSpace ℝ (Fin k) | ∑ i, x.ofLp i = (k : ℝ) * y},
      (∏ i : Fin k, f (x.ofLp i)) ∂μHE[k - 1]

/-- **Example 6.3(iii) (`\label{Sum}`, sample mean, line 794, repaired)**: if `X_1, ..., X_k`
(`k ≥ 1`) are i.i.d. absolutely continuous real random variables with common density `f`, then
`Z = (1 / k) ∑ i, X_i` is an absolutely continuous real random variable with density
`sampleMeanDensity k f`. -/
theorem sampleMean_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {X : Fin k → Ω → ℝ} {f : ℝ → ℝ}
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hk⟩) P P)
    (hX0 : IsAbsContRealRV (X ⟨0, hk⟩) P f) :
    IsAbsContRealRV (fun ω ↦ (1 / (k : ℝ)) * ∑ i, X i ω) P (sampleMeanDensity k f) := by
  have hXi (i : Fin k) : IsAbsContRealRV (X i) P f := by
    have hid := hident i
    refine ⟨hid.aemeasurable_fst, hX0.2.1, hX0.2.2.1, ?_⟩
    rw [hid.map_eq, hX0.2.2.2]
  have hvec := isAbsContRandomVec_of_iid hind hXi
  have hsum := sumCoord_isAbsContRealRV hk hvec
  let Y : Ω → ℝ := fun ω ↦ ∑ i, ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j : Fin k ↦ X j ω).ofLp i
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hZ_eq : (fun ω ↦ (1 / (k : ℝ)) * ∑ i, X i ω) =
      fun ω ↦ realToEucl1.symm
        (((k : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (realToEucl1 (Y ω)) + 0) := by
    ext ω
    simp only [Y, realToEucl1_apply, realToEucl1_symm_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, one_div, add_zero,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rfl
  let A : Matrix (Fin 1) (Fin 1) ℝ := (k : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hdetA : A.det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simp [A, hk_pos.ne']
  let e1m : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := realToEucl1.toHomeomorph.toMeasurableEquiv
  have he1_mp : MeasurePreserving e1m volume volume := realToEucl1.measurePreserving
  have hY_vec : IsAbsContRandomVec (fun ω ↦ realToEucl1 (Y ω)) P (fun z ↦ sumCoordDensity k
      (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i, f (x.ofLp i)) (z.ofLp 0)) := by
    refine ⟨realToEucl1.continuous.aemeasurable.comp_aemeasurable hsum.1,
      hsum.2.1.comp_quasiMeasurePreserving he1_mp.symm.quasiMeasurePreserving, ?_, ?_⟩
    · exact he1_mp.symm.quasiMeasurePreserving.ae hsum.2.2.1
    · change Measure.map (⇑e1m ∘ Y) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable e1m.measurable.aemeasurable hsum.1,
        hsum.2.2.2]
      exact map_withDensity_of_measurePreserving e1m he1_mp _
  have haff := affine_isAbsCont_of_invertible hdetA 0 hY_vec
  have hdens_eq (y : ℝ) :
      (sumCoordDensity k (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i, f (x.ofLp i))
        ((A⁻¹.toEuclideanLin (realToEucl1 y - 0)).ofLp 0)) / |A.det| =
      sampleMeanDensity k f y := by
    have hA_inv : (A⁻¹.toEuclideanLin (realToEucl1 y - 0)).ofLp 0 = (k : ℝ) * y := by
      have hA_eq : A = Matrix.of fun (_ _ : Fin 1) ↦ (k : ℝ)⁻¹ := by
        ext i j; fin_cases i; fin_cases j; simp [A]
      have hinv : A⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (k : ℝ) := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i; fin_cases j
        simp [hA_eq, Matrix.mul_apply, hk_pos.ne']
      simp [hinv, realToEucl1_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have hdet_abs : |A.det| = (k : ℝ)⁻¹ := by
      rw [Matrix.det_fin_one]
      simp [A, abs_of_pos (inv_pos.mpr hk_pos)]
    rw [hA_inv, hdet_abs, div_inv_eq_mul, mul_comm]
    dsimp only [sumCoordDensity, sampleMeanDensity]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
    have hmul_sqrt : (k : ℝ) * (Real.sqrt k)⁻¹ = Real.sqrt k := by
      calc (k : ℝ) * (Real.sqrt k)⁻¹ = (Real.sqrt k * Real.sqrt k) * (Real.sqrt k)⁻¹ := by
            rw [Real.mul_self_sqrt hk_pos.le]
        _ = Real.sqrt k := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hk_pos).ne', mul_one]
    calc (k : ℝ) * ((∫ x in {x : EuclideanSpace ℝ (Fin k) | ∑ i, x.ofLp i = (k : ℝ) * y},
            ∏ i, f (x.ofLp i) ∂μHE[k - 1]) * (Real.sqrt k)⁻¹) =
          ((k : ℝ) * (Real.sqrt k)⁻¹) *
            ∫ x in {x : EuclideanSpace ℝ (Fin k) | ∑ i, x.ofLp i = (k : ℝ) * y},
              ∏ i, f (x.ofLp i) ∂μHE[k - 1] := by ring
      _ = Real.sqrt k *
            ∫ x in {x : EuclideanSpace ℝ (Fin k) | ∑ i, x.ofLp i = (k : ℝ) * y},
              ∏ i, f (x.ofLp i) ∂μHE[k - 1] := by rw [hmul_sqrt]
  rw [hZ_eq]
  refine ⟨realToEucl1.symm.continuous.aemeasurable.comp_aemeasurable haff.1, ?_, ?_, ?_⟩
  · exact (haff.2.1.comp_quasiMeasurePreserving he1_mp.quasiMeasurePreserving).congr
      (Filter.Eventually.of_forall hdens_eq)
  · filter_upwards [he1_mp.quasiMeasurePreserving.ae haff.2.2.1] with y hy
    change 0 ≤ sumCoordDensity k (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i, f (x.ofLp i))
      ((A⁻¹.toEuclideanLin (realToEucl1 y - 0)).ofLp 0) / |A.det| at hy
    rwa [hdens_eq y] at hy
  · change Measure.map (⇑e1m.symm ∘ fun ω ↦ A.toEuclideanLin (realToEucl1 (Y ω)) + 0) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable e1m.symm.measurable.aemeasurable haff.1,
      haff.2.2.2]
    refine (map_withDensity_of_measurePreserving e1m.symm he1_mp.symm _).trans
      (withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    simp only [Function.comp_apply, MeasurableEquiv.symm_symm]
    congr 1
    exact hdens_eq y

/-- **Source Erratum Counterexample (`SamplingDistrTheory.tex`, Example 6.3, line 794)**:
For `k = 2` i.i.d. standard normal variables `X₁, X₂ ~ 𝒩(0, 1)`, the paper's printed formula
`f_Z^{paper}(y) = k ∫_{x₁ + x₂ = k y} f(x₁) f(x₂) dℋ¹(x)` has prefactor `k = 2` instead of
`√k = √2`, so `f_Z^{paper}(y) = √2 · sampleMeanDensity 2 (gaussianPDFReal 0 1) y` and its
integral over `ℝ` equals `√2 ≠ 1` (violating normalization of a probability density). -/
theorem sampleMean_erratum_counterexample :
    let f := gaussianPDFReal 0 1
    let paperPrintedDensity : ℝ → ℝ := fun y ↦
      (2 : ℝ) * ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ∑ i, x.ofLp i = (2 : ℝ) * y},
        (∏ i : Fin 2, f (x.ofLp i)) ∂μHE[1]
    (∀ y : ℝ, paperPrintedDensity y = Real.sqrt 2 * sampleMeanDensity 2 f y) ∧
    (∫ y : ℝ, sampleMeanDensity 2 f y) = 1 ∧
    (∫ y : ℝ, paperPrintedDensity y) ≠ 1 := by
  intro f paperPrintedDensity
  have hrel : ∀ y : ℝ, paperPrintedDensity y = Real.sqrt 2 * sampleMeanDensity 2 f y := by
    intro y
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    change (2 : ℝ) * ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ∑ i, x.ofLp i = (2 : ℝ) * y},
        (∏ i : Fin 2, f (x.ofLp i)) ∂μHE[1] =
      Real.sqrt 2 * (Real.sqrt 2 *
        ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ∑ i, x.ofLp i = (2 : ℝ) * y},
          (∏ i : Fin 2, f (x.ofLp i)) ∂μHE[1])
    conv_lhs => arg 1; rw [h2]
    rw [mul_assoc]
  let μ0 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let e2 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := μ0.map e2
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ω ↦ ω.ofLp i
  have hXi_meas (i : Fin 2) : Measurable (X i) :=
    (measurable_pi_apply i).comp e2.symm.measurable
  have hind : iIndepFun X P := by
    have hbase : iIndepFun (fun i (x : Fin 2 → ℝ) ↦ x i) μ0 :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hbase ⊢
    intro S sets hsets
    have h1 (i : Fin 2) (hi : i ∈ S) :
        P (X i ⁻¹' sets i) = μ0 ((fun x : Fin 2 → ℝ ↦ x i) ⁻¹' sets i) := by
      dsimp only [P]
      rw [Measure.map_apply e2.measurable (hXi_meas i (hsets i hi))]
      rfl
    have h2 :
        P (⋂ i ∈ S, X i ⁻¹' sets i) =
          μ0 (⋂ i ∈ S, (fun x : Fin 2 → ℝ ↦ x i) ⁻¹' sets i) := by
      dsimp only [P]
      rw [Measure.map_apply e2.measurable
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ hXi_meas i (hsets i hi))]
      simp only [Set.preimage_iInter]
      rfl
    rw [h2, hbase S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ (h1 i hi).symm
  have hlaw_i (i : Fin 2) : HasLaw (X i) (gaussianReal 0 1) P := by
    refine ⟨(hXi_meas i).aemeasurable, ?_⟩
    dsimp only [P]
    rw [Measure.map_map (hXi_meas i) e2.measurable]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq
  have hident (i : Fin 2) : IdentDistrib (X i) (X 0) P P :=
    (hlaw_i i).identDistrib (hlaw_i 0)
  have hX0 : IsAbsContRealRV (X 0) P f := by
    refine ⟨(hlaw_i 0).aemeasurable, (measurable_gaussianPDFReal 0 1).aemeasurable,
      ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x, ?_⟩
    rw [(hlaw_i 0).map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  have hZ := sampleMean_isAbsContRealRV (by decide : 1 ≤ 2) hind hident hX0
  have hint_one : (∫ y : ℝ, sampleMeanDensity 2 f y) = 1 := by
    have hlint_one : (∫⁻ y : ℝ, ENNReal.ofReal (sampleMeanDensity 2 f y)) = 1 := by
      have hu := congrArg (· Set.univ) hZ.2.2.2
      rw [Measure.map_apply_of_aemeasurable hZ.1 MeasurableSet.univ, preimage_univ, measure_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
      exact hu.symm
    have hintegrable : Integrable (sampleMeanDensity 2 f) :=
      ⟨hZ.2.1.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hZ.2.2.1).mpr (hlint_one ▸ ENNReal.one_lt_top)⟩
    rw [integral_eq_lintegral_of_nonneg_ae hZ.2.2.1 hintegrable.aestronglyMeasurable,
      hlint_one, ENNReal.toReal_one]
  refine ⟨hrel, hint_one, ?_⟩
  have hpaper_eq : paperPrintedDensity = fun y ↦ Real.sqrt 2 * sampleMeanDensity 2 f y :=
    funext hrel
  rw [hpaper_eq, integral_const_mul, hint_one, mul_one]
  intro hsqrt_eq
  have hsq : Real.sqrt 2 ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsqrt_eq
  rw [Real.sq_sqrt zero_le_two, one_pow] at hsq
  norm_num at hsq

end SumAndSampleMean

end Papers.arxiv_2110_01441
