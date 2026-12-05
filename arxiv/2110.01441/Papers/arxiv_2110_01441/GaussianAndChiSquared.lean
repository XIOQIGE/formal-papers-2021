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

public import Papers.arxiv_2110_01441.AlgebraOfRandomVariables
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Independence

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Normal and Multivariate Normal Distributions (Section 6.3)

This module formalizes Section 6.3 (`SamplingDistrTheory.tex`, lines 925–1031) of Luigi Negro,
*"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`):

1. **Univariate & Multivariate Normal Distributions (Section 6.3, lines 925–955)**:
   * Zero-variance / zero-covariance Dirac specializations (`normal_zero_var_eq_dirac`,
     `multivariateNormal_zero_cov_eq_dirac`).
   * Projection characterization `IsMultivariateNormal X P a Σ` via 1-dimensional projections
     `⟪l, X⟫ ~ 𝒩(⟪l, a⟫, ⟪Σ l, l⟫)` and equivalence with `HasLaw X (multivariateGaussian a Σ) P`
     (`isMultivariateNormal_iff_hasLaw`).
   * **Proposition 6.8 (`\label{Basic Normal}`)**:
     - `(i)` Uniqueness from mean vector `a` and covariance matrix `Σ`
       (`multivariateNormal_unique`).
     - `(ii)` Coordinate independence `IndepFun (X_i) (X_j) P ↔ Σ i j = 0`
       (`multivariateNormal_coord_indepFun_iff`).
     - `(iii)` Linear pushforward `A X ~ 𝒩(A a, A Σ Aᵀ)` (`multivariateNormal_map_matrix`).
     - `(iv)` Nondegenerate positive-definite density `multivariateGaussianPDFReal a Σ`
       (`multivariateNormal_isAbsCont_of_posDef`).
2. **Degenerate Multivariate Normal Representation & `μHE[m]`-Density (Proposition 6.9,
   lines 961–1031)**:
   * Representation `X = S^{1/2} P Y + a` with `P ∈ ℝ^{k × m}` having orthonormal columns
     (`Pᵀ * P = 1`), `range P = range S^{1/2}`, and `Y ~ 𝒩(0, I_m)`
     (`degenerate_multivariateNormal_repr_and_density`, `degenerate_multivariateNormal_iff`), and
     `HasMeasureDensity (P.map X) μHE[m]` on `range (fun y ↦ (S^{1/2} P) y + a)` via Example 6.2.

## Source correspondence

* `SamplingDistrTheory.tex` (Section 6.3, lines 925–1031:
  Proposition 6.8 `\label{Basic Normal}` and Proposition 6.9).

## Formalization notes

* Proposition 6.9 (`SamplingDistrTheory.tex`, lines 961–974) omits `range P = range S^{1/2}` on the
  orthogonal matrix `P ∈ ℝ^{k × m}`; without this condition the converse implication fails for
  `S = diag(1, 0)` and `P = (0, 1)ᵀ` (`degenerateNormal_erratum_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2110_01441

/-! ### Section 6.3: Normal and Multivariate Normal Distributions -/

private def realToEucl1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  invFun x := x.ofLp 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

section MultivariateNormal

/-- Zero-variance univariate normal convention (`SamplingDistrTheory.tex`, line 933):
`𝒩(a, 0)` is the Dirac measure `δ_a` at `a`. -/
theorem normal_zero_var_eq_dirac (a : ℝ) :
    gaussianReal a 0 = Measure.dirac a :=
  gaussianReal_zero_var a

/-- Zero-covariance multivariate normal specialization (`SamplingDistrTheory.tex`, Section 6.3):
`𝒩(a, 0)` on `ℝ^k` is the Dirac measure `δ_a` at `a`. -/
theorem multivariateNormal_zero_cov_eq_dirac {k : ℕ} (a : EuclideanSpace ℝ (Fin k)) :
    multivariateGaussian a (0 : Matrix (Fin k) (Fin k) ℝ) = Measure.dirac a := by
  have hS : (0 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := Matrix.PosSemidef.zero
  apply Measure.ext_of_charFun
  ext l
  rw [charFun_multivariateGaussian hS, charFun_dirac]
  simp [real_inner_comm]

/-- Projection-based definition of a multivariate normal distribution `X ~ 𝒩(a, S)`
(`SamplingDistrTheory.tex`, line 939): `⟪l, X⟫ ~ 𝒩(⟪l, a⟫, ⟪S l, l⟫)` for all `l ∈ ℝ^k`. -/
def IsMultivariateNormal {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω)
    (a : EuclideanSpace ℝ (Fin k)) (S : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  AEMeasurable X P ∧
    ∀ l : EuclideanSpace ℝ (Fin k),
      HasLaw (fun ω ↦ ⟪l, X ω⟫)
        (gaussianReal ⟪l, a⟫ ⟨max ⟪S.toEuclideanLin l, l⟫ 0, le_max_right _ _⟩) P

/-- When `S` is positive semidefinite, `IsMultivariateNormal X P a S` is equivalent to
`HasLaw X (multivariateGaussian a S) P`. -/
theorem isMultivariateNormal_iff_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    IsMultivariateNormal X P a S ↔ HasLaw X (multivariateGaussian a S) P := by
  have hquad_nn (l : EuclideanSpace ℝ (Fin k)) : 0 ≤ ⟪S.toEuclideanLin l, l⟫ := by
    have h1 : ⟪S.toEuclideanLin l, l⟫ = dotProduct l.ofLp (Matrix.mulVec S l.ofLp) := by
      rw [PiLp.inner_apply, dotProduct_comm]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply,
        conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1]
    simpa using hS.re_dotProduct_nonneg l.ofLp
  constructor
  · rintro ⟨hX_meas, hproj⟩
    refine ⟨hX_meas, ?_⟩
    have hP_prob : IsProbabilityMeasure (P.map X) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hX_meas MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    apply Measure.ext_of_charFun
    ext l
    let v_l : ℝ≥0 := ⟨max ⟪S.toEuclideanLin l, l⟫ 0, le_max_right _ _⟩
    have hl_meas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪l, x⟫) := by fun_prop
    have hcf_lhs : charFun (P.map X) l = charFun ((P.map X).map (fun x ↦ ⟪l, x⟫)) 1 := by
      rw [charFun_apply, charFun_apply_real, integral_map hl_meas.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [real_inner_comm]
    have hmap_proj : (P.map X).map (fun x ↦ ⟪l, x⟫) = gaussianReal ⟪l, a⟫ v_l :=
      calc (P.map X).map (fun x ↦ ⟪l, x⟫)
          = Measure.map ((fun x ↦ ⟪l, x⟫) ∘ X) P :=
            AEMeasurable.map_map_of_aemeasurable hl_meas.aemeasurable hX_meas
        _ = gaussianReal ⟪l, a⟫ v_l := (hproj l).map_eq
    have hinner_S : dotProduct l.ofLp (Matrix.mulVec S l.ofLp) = ⟪S.toEuclideanLin l, l⟫ := by
      rw [PiLp.inner_apply, dotProduct_comm]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply,
        conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hv_coe : (v_l : ℝ) = ⟪S.toEuclideanLin l, l⟫ := max_eq_left (hquad_nn l)
    rw [hcf_lhs, hmap_proj, charFun_gaussianReal, charFun_multivariateGaussian hS, hinner_S, hv_coe]
    simp only [real_inner_comm]
    push_cast
    congr 1
    ring
  · intro hX
    refine ⟨hX.aemeasurable, fun l ↦ ?_⟩
    let v_l : ℝ≥0 := ⟨max ⟪S.toEuclideanLin l, l⟫ 0, le_max_right _ _⟩
    have hl_meas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪l, x⟫) := by fun_prop
    refine ⟨hl_meas.aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hmap_l : Measure.map (fun ω ↦ ⟪l, X ω⟫) P =
        (multivariateGaussian a S).map (fun x ↦ ⟪l, x⟫) :=
      calc Measure.map (fun ω ↦ ⟪l, X ω⟫) P
          = Measure.map ((fun x ↦ ⟪l, x⟫) ∘ X) P := rfl
        _ = (P.map X).map (fun x ↦ ⟪l, x⟫) :=
            (AEMeasurable.map_map_of_aemeasurable hl_meas.aemeasurable hX.aemeasurable).symm
        _ = (multivariateGaussian a S).map (fun x ↦ ⟪l, x⟫) := by rw [hX.map_eq]
    change Measure.map (fun ω ↦ ⟪l, X ω⟫) P = gaussianReal ⟪l, a⟫ v_l
    rw [hmap_l]
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply_real, charFun_gaussianReal]
    have hcf_mv := charFun_multivariateGaussian (μ := a) hS (t • l)
    rw [charFun_apply] at hcf_mv
    have hint_eq : (∫ x : EuclideanSpace ℝ (Fin k),
        Complex.exp (↑⟪x, t • l⟫ * Complex.I) ∂multivariateGaussian a S) =
        ∫ x : EuclideanSpace ℝ (Fin k),
          Complex.exp (↑t * ↑⟪l, x⟫ * Complex.I) ∂multivariateGaussian a S := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_right, real_inner_comm x l]
      push_cast
      congr 1
    have hinner_S : dotProduct l.ofLp (Matrix.mulVec S l.ofLp) = ⟪S.toEuclideanLin l, l⟫ := by
      rw [PiLp.inner_apply, dotProduct_comm]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply,
        conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hv_coe : (v_l : ℝ) = ⟪S.toEuclideanLin l, l⟫ := max_eq_left (hquad_nn l)
    rw [integral_map hl_meas.aemeasurable (by fun_prop), ← hint_eq, hcf_mv, hv_coe]
    simp only [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have hdot_smul : dotProduct (t • l).ofLp (Matrix.mulVec S (t • l).ofLp) =
        t ^ 2 * ⟪S.toEuclideanLin l, l⟫ := by
      rw [← hinner_S]
      simp only [dotProduct, Matrix.mulVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot_smul]
    rw [real_inner_comm l (S.toEuclideanLin l)]
    push_cast
    congr 1
    ring

/-- **Proposition 6.8(i) (`\label{Basic Normal}`)**: the mean vector `a` and covariance matrix `S`
uniquely determine the law `P.map X = multivariateGaussian a S`. -/
theorem multivariateNormal_unique {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (hX : IsMultivariateNormal X P a S) :
    P.map X = multivariateGaussian a S :=
  ((isMultivariateNormal_iff_hasLaw hS).mp hX).map_eq

/-- **Proposition 6.8(ii) (`\label{Basic Normal}`)**: for `X ~ 𝒩(a, S)` with `S` positive
semidefinite, two coordinates `X_i` and `X_j` are independent if and only if `S i j = 0`. -/
theorem multivariateNormal_coord_indepFun_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian a S) P) (i j : Fin k) :
    IndepFun (fun ω ↦ (X ω).ofLp i) (fun ω ↦ (X ω).ofLp j) P ↔ S i j = 0 := by
  let Ai : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ c ↦ if c = i then 1 else 0
  let Bj : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ c ↦ if c = j then 1 else 0
  have hAi (ω : Ω) : Ai.toEuclideanLin (X ω) = realToEucl1 ((X ω).ofLp i) := by
    ext r; fin_cases r
    simp [Ai, realToEucl1, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hBj (ω : Ω) : Bj.toEuclideanLin (X ω) = realToEucl1 ((X ω).ofLp j) := by
    ext r; fin_cases r
    simp [Bj, realToEucl1, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hmat_entry : (Ai * S * Bj.transpose = 0) ↔ S i j = 0 := by
    constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
      simpa [Ai, Bj, Matrix.mul_apply] using h00
    · intro h0
      ext r s; fin_cases r; fin_cases s
      simpa [Ai, Bj, Matrix.mul_apply] using h0
  have hind_iff :=
    TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hX Ai Bj
  rw [← hmat_entry, ← hind_iff]
  constructor
  · intro hij
    have hcomp := hij.comp realToEucl1.continuous.measurable realToEucl1.continuous.measurable
    convert hcomp using 1 <;> ext ω <;> simp [hAi ω, hBj ω]
  · intro hij
    have hcomp :=
      hij.comp realToEucl1.symm.continuous.measurable realToEucl1.symm.continuous.measurable
    convert hcomp using 1 <;> ext ω <;> simp [hAi ω, hBj ω]

/-- **Proposition 6.8(iii) (`\label{Basic Normal}`)**: for every matrix `A ∈ ℝ^{m × k}`,
`A X ~ 𝒩(A a, A S Aᵀ)`. -/
theorem multivariateNormal_map_matrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k m : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian a S) P) (A : Matrix (Fin m) (Fin k) ℝ) :
    HasLaw (fun ω ↦ A.toEuclideanLin (X ω))
      (multivariateGaussian (A.toEuclideanLin a) (A * S * A.transpose)) P := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian a hS A 0
  simp only [add_zero] at hmap
  refine ⟨A.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable.comp_aemeasurable
    hX.aemeasurable, ?_⟩
  calc Measure.map (fun ω ↦ A.toEuclideanLin (X ω)) P
      = Measure.map ((⇑A.toEuclideanLin.toContinuousLinearMap) ∘ X) P := rfl
    _ = (P.map X).map (⇑A.toEuclideanLin.toContinuousLinearMap) :=
        (AEMeasurable.map_map_of_aemeasurable
          A.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hX.aemeasurable).symm
    _ = (multivariateGaussian a S).map (fun x ↦ A.toEuclideanLin x) := by rw [hX.map_eq]; rfl
    _ = multivariateGaussian (A.toEuclideanLin a) (A * S * A.transpose) := hmap

/-- **Proposition 6.8(iv) (`\label{Basic Normal}`)**: when `S` is positive definite,
`X ~ 𝒩(a, S)` is an absolutely continuous random vector with Lebesgue density
`multivariateGaussianPDFReal a S`. -/
theorem multivariateNormal_isAbsCont_of_posDef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin k)}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian a S) P) :
    IsAbsContRandomVec X P (TauCeti.Probability.multivariateGaussianPDFReal a S) := by
  refine ⟨hX.aemeasurable,
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal a S).aemeasurable,
    ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg a S x, ?_⟩
  rw [hX.map_eq, TauCeti.Probability.multivariateGaussian_eq_withDensity hS a,
    TauCeti.Probability.multivariateGaussianPDF_def]

private lemma toEuclideanLin_one_apply {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin u = u := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma degenerateNormal_affineJacobian_eq {k m : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin k) (Fin m) ℝ} (hQ_orth : Q.transpose * Q = 1)
    (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range (CFC.sqrt S).toEuclideanLin) :
    affineJacobian (CFC.sqrt S * Q) m =
      ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < hS.isHermitian.eigenvalues j),
        Real.sqrt (hS.isHermitian.eigenvalues j) := by
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hR_pos : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hR_trans : (CFC.sqrt S).transpose = CFC.sqrt S :=
    (Matrix.conjTranspose_eq_transpose_of_trivial (A := CFC.sqrt S)).symm.trans
      hR_pos.isHermitian.eq
  have hS_trans : S.transpose = S :=
    (Matrix.conjTranspose_eq_transpose_of_trivial (A := S)).symm.trans hS.isHermitian.eq
  have hAtA : (CFC.sqrt S * Q).transpose * (CFC.sqrt S * Q) = Q.transpose * S * Q := by
    rw [Matrix.transpose_mul, hR_trans, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt S), hRR,
      ← Matrix.mul_assoc]
  have hgram_eq :
      (Matrix.gram ℝ fun j : Fin m ↦
        (CFC.sqrt S * Q).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ j)) =
        Q.transpose * S * Q := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hcol (s : Fin m) (r : Fin k) :
        ((CFC.sqrt S * Q).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ s)).ofLp r =
          (CFC.sqrt S * Q) r s := by
      change ∑ l : Fin m, (CFC.sqrt S * Q) r l *
          (EuclideanSpace.basisFun (Fin m) ℝ s).ofLp l = (CFC.sqrt S * Q) r s
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    simp_rw [hcol]
    have hij :
        (∑ r : Fin k, (CFC.sqrt S * Q) r j * (CFC.sqrt S * Q) r i) =
          ((CFC.sqrt S * Q).transpose * (CFC.sqrt S * Q)) j i := by
      rw [Matrix.mul_apply]
      rfl
    have hsym : (Q.transpose * S * Q).transpose = Q.transpose * S * Q := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_trans,
        Matrix.mul_assoc]
    have hsym_ij : (Q.transpose * S * Q) j i = (Q.transpose * S * Q) i j := by
      simpa using congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) hsym
    rw [hij, hAtA, hsym_ij]
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.range S.toEuclideanLin
  let T_R : R →ₗ[ℝ] R :=
    S.toEuclideanLin.restrict fun x _ ↦ LinearMap.mem_range_self S.toEuclideanLin x
  have hrange_Q_R : LinearMap.range Q.toEuclideanLin = R :=
    hQ_range.trans hS.range_toEuclideanLin_sqrt
  let eQ : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] R :=
    { toFun := fun u ↦ ⟨Q.toEuclideanLin u, hrange_Q_R ▸ LinearMap.mem_range_self _ u⟩
      invFun := fun w ↦ Q.transpose.toEuclideanLin w.1
      map_add' := fun u v ↦ Subtype.ext (map_add _ u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul _ c u)
      left_inv := fun u ↦ by
        dsimp only
        rw [← toEuclideanLin_mul_apply, hQ_orth, toEuclideanLin_one_apply]
      right_inv := fun w ↦ by
        dsimp only
        apply Subtype.ext
        change Q.toEuclideanLin (Q.transpose.toEuclideanLin w.1) = w.1
        have hw : w.1 ∈ LinearMap.range Q.toEuclideanLin := hrange_Q_R.symm ▸ w.2
        obtain ⟨u, hu⟩ := hw
        rw [← hu, ← toEuclideanLin_mul_apply Q.transpose Q u, hQ_orth, toEuclideanLin_one_apply] }
  let bQ : Module.Basis (Fin m) ℝ R := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map eQ
  have htoMat_bQ : LinearMap.toMatrix bQ bQ T_R = Q.transpose * S * Q := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr]
    simp only [LinearEquiv.trans_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    change (eQ.symm (T_R (eQ (EuclideanSpace.basisFun (Fin m) ℝ j)))).ofLp i =
      (Q.transpose * S * Q) i j
    have hval :
        eQ.symm (T_R (eQ (EuclideanSpace.basisFun (Fin m) ℝ j))) =
          (Q.transpose * S * Q).toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ j) := by
      dsimp only [eQ, T_R]
      rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      rfl
    rw [hval]
    change ∑ l : Fin m, (Q.transpose * S * Q) i l *
        (EuclideanSpace.basisFun (Fin m) ℝ j).ofLp l = (Q.transpose * S * Q) i j
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hdet_Q : (Q.transpose * S * Q).det = LinearMap.det T_R := by
    rw [← htoMat_bQ, LinearMap.det_toMatrix]
  let hH := hS.isHermitian
  let Ipos := {j : Fin k // 0 < hH.eigenvalues j}
  have heig_mem (j : Ipos) : hH.eigenvectorBasis j.1 ∈ R := by
    refine ⟨(hH.eigenvalues j.1)⁻¹ • hH.eigenvectorBasis j.1, ?_⟩
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
      smul_smul, inv_mul_cancel₀ j.2.ne', one_smul]
  let vE : Ipos → R := fun j ↦ ⟨hH.eigenvectorBasis j.1, heig_mem j⟩
  have hvE_li : LinearIndependent ℝ vE := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : ∑ i : Ipos, c i • hH.eigenvectorBasis i.1 = 0 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, vE] using
        congrArg Subtype.val hc
    have hli0 : LinearIndependent ℝ (fun i : Ipos ↦ hH.eigenvectorBasis i.1) :=
      (hH.eigenvectorBasis.orthonormal.comp (Subtype.val : Ipos → Fin k)
        Subtype.val_injective).linearIndependent
    exact Fintype.linearIndependent_iff.mp hli0 c hval j
  have hvE_span : ⊤ ≤ Submodule.span ℝ (Set.range vE) := by
    intro x _
    obtain ⟨w, hw⟩ := x.2
    have hw_repr : w = ∑ j : Fin k, hH.eigenvectorBasis.repr w j • hH.eigenvectorBasis j :=
      (hH.eigenvectorBasis.sum_repr w).symm
    have hx_sum : x.1 =
        ∑ j : Fin k,
          (hH.eigenvectorBasis.repr w j * hH.eigenvalues j) • hH.eigenvectorBasis j := by
      rw [← hw]
      conv_lhs => rw [hw_repr, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    have hx_sub : x.1 =
        ∑ j : Ipos, (hH.eigenvectorBasis.repr w j.1 * hH.eigenvalues j.1) • (vE j).1 := by
      rw [hx_sum, ← Fintype.sum_subtype_add_sum_subtype
        (fun j : Fin k ↦ 0 < hH.eigenvalues j)
        (fun j ↦ (hH.eigenvectorBasis.repr w j * hH.eigenvalues j) • hH.eigenvectorBasis j)]
      have hzero : (∑ j : {j : Fin k // ¬ 0 < hH.eigenvalues j},
          (hH.eigenvectorBasis.repr w j.1 * hH.eigenvalues j.1) •
            hH.eigenvectorBasis j.1) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj0 : hH.eigenvalues j.1 = 0 :=
          le_antisymm (not_lt.mp j.2) (hS.eigenvalues_nonneg j.1)
        simp [hj0]
      rw [hzero, add_zero]
    have hx_eq : x = ∑ j : Ipos,
        (hH.eigenvectorBasis.repr w j.1 * hH.eigenvalues j.1) • vE j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hx_sub
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bE : Module.Basis Ipos ℝ R := Module.Basis.mk hvE_li hvE_span
  have htoMat_bE :
      LinearMap.toMatrix bE bE T_R = Matrix.diagonal (fun j : Ipos ↦ hH.eigenvalues j.1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.mk_apply]
    have hTe : T_R (vE j) = hH.eigenvalues j.1 • bE j := by
      apply Subtype.ext
      change S.toEuclideanLin (hH.eigenvectorBasis j.1) =
        (hH.eigenvalues j.1 • (bE j)).1
      rw [hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
        SetLike.val_smul, Module.Basis.mk_apply]
    rw [hTe, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hdet_E : LinearMap.det T_R =
      ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < hH.eigenvalues j), hH.eigenvalues j := by
    rw [← LinearMap.det_toMatrix bE T_R, htoMat_bE, Matrix.det_diagonal]
    symm
    exact Finset.prod_subtype (Finset.univ.filter (fun j ↦ 0 < hH.eigenvalues j))
      (fun j ↦ by simp) hH.eigenvalues
  rw [affineJacobian_def, mJacobianLinear_eq_sqrt_det_gram, hgram_eq, hdet_Q, hdet_E]
  exact Real.sqrt_prod _ fun j _ ↦ hS.eigenvalues_nonneg j

/-- **Proposition 6.9 (Degenerate multivariate normal representation & `μHE[m]`-density,
`SamplingDistrTheory.tex`, lines 961–1031)**: let `S ∈ ℝ^{k × k}` be positive semidefinite with
`m = rank S`.
1. If `Q ∈ ℝ^{k × m}` has orthonormal columns (`Qᵀ * Q = 1`) with `range Q = range (CFC.sqrt S)`,
   then `affineJacobian (S^{1/2} Q) m = ∏_{λ_j > 0} √λ_j`, the hyperplane density evaluates to
   `exp (-‖y‖² / 2) / ((2π)^{m / 2} ∏_{λ_j > 0} √λ_j)` at `(S^{1/2} Q) y + a`, and for
   `Y ~ 𝒩(0, I_m)`, `X := S^{1/2} Q Y + a` has law `𝒩(a, S)` with `μHE[m]`-density
   `affineImageDensity m (S^{1/2} Q) a (multivariateGaussianPDFReal 0 1)`.
2. Conversely, if `X ~ 𝒩(a, S)`, there exists an orthogonal matrix `Q ∈ ℝ^{k × m}` (`Qᵀ * Q = 1`)
   with `range Q = range (CFC.sqrt S)` such that `(multivariateGaussian 0 I_m).map (S^{1/2} Q · + a)
   = multivariateGaussian a S`. -/
theorem degenerate_multivariateNormal_repr_and_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ}
    {a : EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (hrank : Matrix.rank S = m) :
    (∀ (Q : Matrix (Fin k) (Fin m) ℝ),
      Q.transpose * Q = 1 →
      LinearMap.range Q.toEuclideanLin = LinearMap.range (CFC.sqrt S).toEuclideanLin →
      affineJacobian (CFC.sqrt S * Q) m =
        (∏ j ∈ Finset.univ.filter (fun j ↦ 0 < hS.isHermitian.eigenvalues j),
          Real.sqrt (hS.isHermitian.eigenvalues j)) ∧
      (∀ y : EuclideanSpace ℝ (Fin m),
        affineImageDensity m (CFC.sqrt S * Q) a
          (TauCeti.Probability.multivariateGaussianPDFReal 0 1)
          ((CFC.sqrt S * Q).toEuclideanLin y + a) =
          Real.exp (-‖y‖ ^ 2 / 2) /
            ((2 * Real.pi) ^ ((m : ℝ) / 2) *
              ∏ j ∈ Finset.univ.filter (fun j ↦ 0 < hS.isHermitian.eigenvalues j),
                Real.sqrt (hS.isHermitian.eigenvalues j))) ∧
      ∀ (Y : Ω → EuclideanSpace ℝ (Fin m)),
        HasLaw Y (multivariateGaussian 0 1) P →
        let X : Ω → EuclideanSpace ℝ (Fin k) :=
          fun ω ↦ (CFC.sqrt S * Q).toEuclideanLin (Y ω) + a
        HasLaw X (multivariateGaussian a S) P ∧
        HasMeasureDensity (P.map X) μHE[m]
          (affineImageDensity m (CFC.sqrt S * Q) a
            (TauCeti.Probability.multivariateGaussianPDFReal 0 1))) ∧
    (∃ Q : Matrix (Fin k) (Fin m) ℝ,
      Q.transpose * Q = 1 ∧
      LinearMap.range Q.toEuclideanLin = LinearMap.range (CFC.sqrt S).toEuclideanLin ∧
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (fun y ↦ (CFC.sqrt S * Q).toEuclideanLin y + a) =
        multivariateGaussian a S) := by
  have hR_pos : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hrange_sqrt :
      LinearMap.range (CFC.sqrt S).toEuclideanLin = LinearMap.range S.toEuclideanLin :=
    hS.range_toEuclideanLin_sqrt
  have hfin_range : Module.finrank ℝ (LinearMap.range (CFC.sqrt S).toEuclideanLin) = m := by
    rw [hrange_sqrt]
    let eK : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] (Fin k → ℝ) := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
    have hcomp : S.mulVecLin ∘ₗ eK.toLinearMap = eK.toLinearMap ∘ₗ S.toEuclideanLin := by
      ext x i; rfl
    have hrange : LinearMap.range (S.mulVecLin ∘ₗ eK.toLinearMap) =
        Submodule.map eK.toLinearMap (LinearMap.range S.toEuclideanLin) := by
      rw [hcomp, LinearMap.range_comp]
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eK)] at hrange
    rw [← hrank, Matrix.rank, hrange, LinearEquiv.finrank_map_eq]
  have hlaw_of_Q (Q : Matrix (Fin k) (Fin m) ℝ) (hQ_orth : Q.transpose * Q = 1)
      (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range (CFC.sqrt S).toEuclideanLin) :
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (fun y ↦ (CFC.sqrt S * Q).toEuclideanLin y + a) =
        multivariateGaussian a S := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian
      0 Matrix.PosSemidef.one (CFC.sqrt S * Q) a]
    simp only [map_zero, zero_add, Matrix.mul_one, Matrix.transpose_mul]
    congr 1
    have hproj_id : ∀ x : EuclideanSpace ℝ (Fin k),
        (Q * Q.transpose).toEuclideanLin ((CFC.sqrt S).toEuclideanLin x) =
          (CFC.sqrt S).toEuclideanLin x := by
      intro x
      have hx_mem : (CFC.sqrt S).toEuclideanLin x ∈ LinearMap.range Q.toEuclideanLin :=
        hQ_range.symm ▸ LinearMap.mem_range_self (CFC.sqrt S).toEuclideanLin x
      obtain ⟨y, hy⟩ := hx_mem
      rw [← hy, ← toEuclideanLin_mul_apply, Matrix.mul_assoc Q Q.transpose Q,
        hQ_orth, Matrix.mul_one]
    have hmat_eq : (CFC.sqrt S * Q * (Q.transpose * (CFC.sqrt S).transpose)).toEuclideanLin =
        (CFC.sqrt S * CFC.sqrt S).toEuclideanLin := by
      ext x
      have h1 : (CFC.sqrt S * Q * (Q.transpose * (CFC.sqrt S).transpose)).toEuclideanLin x =
          (CFC.sqrt S).toEuclideanLin
            ((Q * Q.transpose).toEuclideanLin ((CFC.sqrt S).transpose.toEuclideanLin x)) := by
        rw [Matrix.mul_assoc (CFC.sqrt S) Q (Q.transpose * (CFC.sqrt S).transpose),
          ← Matrix.mul_assoc Q Q.transpose (CFC.sqrt S).transpose,
          toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      have hR_trans : (CFC.sqrt S).transpose = CFC.sqrt S :=
        (Matrix.conjTranspose_eq_transpose_of_trivial (A := CFC.sqrt S)).symm.trans
          hR_pos.isHermitian.eq
      rw [h1, hR_trans, hproj_id x, ← toEuclideanLin_mul_apply]
    ext i j
    have hentry := congrArg (fun L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) ↦
      (L (EuclideanSpace.single j 1)).ofLp i) hmat_eq
    have heval (M : Matrix (Fin k) (Fin k) ℝ) :
        (M.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i = M i j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    rw [heval, heval, hRR] at hentry
    exact hentry
  have hrange_AQ_eq (Q : Matrix (Fin k) (Fin m) ℝ)
      (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range (CFC.sqrt S).toEuclideanLin) :
      LinearMap.range (CFC.sqrt S * Q).toEuclideanLin =
        LinearMap.range (CFC.sqrt S).toEuclideanLin := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨Q.toEuclideanLin u, (toEuclideanLin_mul_apply (CFC.sqrt S) Q u).symm⟩
    · intro hz
      rw [hrange_sqrt] at hz
      obtain ⟨w, rfl⟩ := hz
      have hw_mem : (CFC.sqrt S).toEuclideanLin w ∈ LinearMap.range Q.toEuclideanLin :=
        hQ_range.symm ▸ LinearMap.mem_range_self (CFC.sqrt S).toEuclideanLin w
      obtain ⟨u, hu⟩ := hw_mem
      refine ⟨u, ?_⟩
      rw [toEuclideanLin_mul_apply, hu, ← toEuclideanLin_mul_apply, hRR]
  have hrank_AQ (Q : Matrix (Fin k) (Fin m) ℝ)
      (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range (CFC.sqrt S).toEuclideanLin) :
      Matrix.rank (CFC.sqrt S * Q) = m := by
    let eM : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
    let eK : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] (Fin k → ℝ) := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
    have hcomp : (CFC.sqrt S * Q).mulVecLin ∘ₗ eM.toLinearMap =
        eK.toLinearMap ∘ₗ (CFC.sqrt S * Q).toEuclideanLin := by
      ext x i; rfl
    have hrange_mat : LinearMap.range ((CFC.sqrt S * Q).mulVecLin ∘ₗ eM.toLinearMap) =
        Submodule.map eK.toLinearMap (LinearMap.range (CFC.sqrt S * Q).toEuclideanLin) := by
      rw [hcomp, LinearMap.range_comp]
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eM)] at hrange_mat
    rw [Matrix.rank, hrange_mat, hrange_AQ_eq Q hQ_range, LinearEquiv.finrank_map_eq, hfin_range]
  refine ⟨fun Q hQ_orth hQ_range ↦ ?_, ?_⟩
  · have hjac := degenerateNormal_affineJacobian_eq hS hQ_orth hQ_range
    refine ⟨hjac, fun y ↦ ?_, fun Y hY ↦ ?_⟩
    · have hker_eq : LinearMap.ker (CFC.sqrt S * Q).toEuclideanLin = ⊥ := by
        have hsum := LinearMap.finrank_range_add_finrank_ker (CFC.sqrt S * Q).toEuclideanLin
        have hfin_rng :
            Module.finrank ℝ (LinearMap.range (CFC.sqrt S * Q).toEuclideanLin) = m := by
          rw [hrange_AQ_eq Q hQ_range, hfin_range]
        rw [hfin_rng, finrank_euclideanSpace_fin] at hsum
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hA_inj : Injective (CFC.sqrt S * Q).toEuclideanLin := LinearMap.ker_eq_bot.mp hker_eq
      have hfib_y : {u : EuclideanSpace ℝ (Fin m) |
          (CFC.sqrt S * Q).toEuclideanLin u + a = (CFC.sqrt S * Q).toEuclideanLin y + a} =
          {y} := by
        ext u
        simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h ↦ hA_inj (add_right_cancel h), fun h ↦ h ▸ rfl⟩
      rw [affineImageDensity_def, ite_eq_left (mem_range_self y), hfib_y, Nat.sub_self,
        euclideanHausdorffMeasure_zero_eq_count, integral_singleton, hjac,
        TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, inv_one, sub_zero,
        toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, Measure.real_def,
        Measure.count_singleton, ENNReal.toReal_one, one_smul, mul_one]
      rw [show -(m : ℝ) / 2 = -((m : ℝ) / 2) from by ring,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    · dsimp only
      let T_aff : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) :=
        fun y ↦ (CFC.sqrt S * Q).toEuclideanLin y + a
      have hT_meas : Measurable T_aff :=
        (CFC.sqrt S * Q).toEuclideanLin.toContinuousLinearMap.measurable.add_const a
      have hX_meas : AEMeasurable (fun ω ↦ T_aff (Y ω)) P :=
        hT_meas.aemeasurable.comp_aemeasurable hY.aemeasurable
      have hX_law : HasLaw (fun ω ↦ T_aff (Y ω)) (multivariateGaussian a S) P := by
        refine ⟨hX_meas, ?_⟩
        calc Measure.map (fun ω ↦ T_aff (Y ω)) P
            = Measure.map (T_aff ∘ Y) P := rfl
          _ = (P.map Y).map T_aff :=
              (AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable hY.aemeasurable).symm
          _ = (multivariateGaussian 0 1).map T_aff := by rw [hY.map_eq]
          _ = multivariateGaussian a S := hlaw_of_Q Q hQ_orth hQ_range
      have hY_ac : IsAbsContRandomVec Y P (TauCeti.Probability.multivariateGaussianPDFReal 0 1) :=
        multivariateNormal_isAbsCont_of_posDef Matrix.PosDef.one hY
      exact ⟨hX_law, affine_hasMeasureDensity_of_rank (hrank_AQ Q hQ_range) a hY_ac⟩
  · let R := LinearMap.range (CFC.sqrt S).toEuclideanLin
    let eR : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] R :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin_range.symm)).trans
        (stdOrthonormalBasis ℝ R).repr.symm
    let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      R.subtypeₗᵢ.comp eR.toLinearIsometry
    let bM := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let bK := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    let Q : Matrix (Fin k) (Fin m) ℝ := LinearMap.toMatrix bM bK ι.toLinearMap
    have hcol (r : Fin k) (s : Fin m) :
        Q r s = (ι ((EuclideanSpace.basisFun (Fin m) ℝ) s)).ofLp r := by
      simp [Q, bM, bK, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
    have hQ_lin : Q.toEuclideanLin = ι.toLinearMap := by
      ext u r
      have hu : u = ∑ s : Fin m, u.ofLp s • (EuclideanSpace.basisFun (Fin m) ℝ) s := by
        simpa [EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u).symm
      let toFn : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin k → ℝ) :=
        (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap.comp ι.toLinearMap
      calc (Q.toEuclideanLin u).ofLp r
          = ∑ s : Fin m, Q r s * u.ofLp s := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        _ = ∑ s : Fin m, toFn (u.ofLp s • (EuclideanSpace.basisFun (Fin m) ℝ) s) r := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp [toFn, hcol r s, mul_comm]
        _ = toFn (∑ s : Fin m, u.ofLp s • (EuclideanSpace.basisFun (Fin m) ℝ) s) r := by
            rw [map_sum, Finset.sum_apply]
        _ = (ι u).ofLp r := by rw [← hu]; rfl
    have hQ_orth : Q.transpose * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : ⟪ι ((EuclideanSpace.basisFun (Fin m) ℝ) i),
          ι ((EuclideanSpace.basisFun (Fin m) ℝ) j)⟫ =
          ⟪(EuclideanSpace.basisFun (Fin m) ℝ) i,
            (EuclideanSpace.basisFun (Fin m) ℝ) j⟫ := ι.inner_map_map _ _
      rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal i j,
        PiLp.inner_apply] at hinner
      simp only [RCLike.inner_apply, conj_trivial] at hinner
      simp only [hcol, Matrix.transpose_apply]
      convert hinner using 2 with r
      ring
    have hQ_range : LinearMap.range Q.toEuclideanLin = R := by
      rw [hQ_lin]
      ext z
      simp only [LinearMap.mem_range]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (eR u).2, fun hz ↦ ⟨eR.symm ⟨z, hz⟩, by dsimp [ι]; simp⟩⟩
    exact ⟨Q, hQ_orth, hQ_range, hlaw_of_Q Q hQ_orth hQ_range⟩

/-- **Proposition 6.9 (`if and only if` sample representation on `(Ω, P)`,
`SamplingDistrTheory.tex`, lines 961–974)**: for `S ∈ ℝ^{k × k}` positive semidefinite with
`m = rank S`, a random vector `X : Ω → ℝ^k` satisfies `X ~ 𝒩(a, S)` if and only if there exist a
matrix `Q ∈ ℝ^{k × m}` with orthonormal columns (`Qᵀ * Q = 1`) and `range Q = range (CFC.sqrt S)`,
together with `m` independent standard normal random variables `Y_1, ..., Y_m ~ 𝒩(0, 1)` on
`(Ω, P)`, such that `X =ᵐ[P] S^{1/2} Q Y + a`. -/
theorem degenerate_multivariateNormal_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ}
    {a : EuclideanSpace ℝ (Fin k)} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (hrank : Matrix.rank S = m)
    (X : Ω → EuclideanSpace ℝ (Fin k)) :
    HasLaw X (multivariateGaussian a S) P ↔
      ∃ (Q : Matrix (Fin k) (Fin m) ℝ) (Y : Fin m → Ω → ℝ),
        Q.transpose * Q = 1 ∧
        LinearMap.range Q.toEuclideanLin = LinearMap.range (CFC.sqrt S).toEuclideanLin ∧
        iIndepFun Y P ∧ (∀ i, HasLaw (Y i) (gaussianReal 0 1) P) ∧
        X =ᵐ[P] fun ω ↦
          (CFC.sqrt S * Q).toEuclideanLin
            ((EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ Y i ω)) + a := by
  have hrep := degenerate_multivariateNormal_repr_and_density (P := P) (a := a) hS hrank
  constructor
  · intro hX
    obtain ⟨Q, hQ_orth, hQ_range, -⟩ := hrep.2
    let L : Matrix (Fin k) (Fin m) ℝ := CFC.sqrt S * Q
    let G : Matrix (Fin m) (Fin m) ℝ := Q.transpose * S * Q
    have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
    have hR_pos : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
    have hR_trans : (CFC.sqrt S).transpose = CFC.sqrt S :=
      (Matrix.conjTranspose_eq_transpose_of_trivial (A := CFC.sqrt S)).symm.trans
        hR_pos.isHermitian.eq
    have hS_trans : S.transpose = S :=
      (Matrix.conjTranspose_eq_transpose_of_trivial (A := S)).symm.trans hS.isHermitian.eq
    have hLtL : L.transpose * L = G := by
      dsimp only [L, G]
      rw [Matrix.transpose_mul, hR_trans, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt S), hRR,
        ← Matrix.mul_assoc]
    have hL_inj : Injective L.toEuclideanLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hQu_ker : Q.toEuclideanLin u ∈ LinearMap.ker (CFC.sqrt S).toEuclideanLin := by
        simpa [L, toEuclideanLin_mul_apply] using hu
      have hQu_rng : Q.toEuclideanLin u ∈ LinearMap.range (CFC.sqrt S).toEuclideanLin :=
        hQ_range ▸ LinearMap.mem_range_self Q.toEuclideanLin u
      obtain ⟨w, hw⟩ := hQu_rng
      have hsq : ‖Q.toEuclideanLin u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rhs; rw [← hw]
        have hadj : ((CFC.sqrt S).toEuclideanLin).adjoint = (CFC.sqrt S).toEuclideanLin := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            (Matrix.conjTranspose_eq_transpose_of_trivial (A := CFC.sqrt S)).trans hR_trans]
        rw [← LinearMap.adjoint_inner_left, hadj, LinearMap.mem_ker.mp hQu_ker, inner_zero_left]
      have hQu0 : Q.toEuclideanLin u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      calc u = (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin u := (toEuclideanLin_one_apply u).symm
        _ = (Q.transpose * Q).toEuclideanLin u := by rw [hQ_orth]
        _ = Q.transpose.toEuclideanLin (Q.toEuclideanLin u) := toEuclideanLin_mul_apply _ _ u
        _ = 0 := by rw [hQu0, map_zero]
    have hG_herm : G.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp only [G]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_trans,
        Matrix.mul_assoc]
    have hG_pd : G.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hG_herm, fun u hu ↦ ?_⟩
      let uE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
      have huE : uE ≠ 0 := fun h0 ↦ hu (congrArg WithLp.ofLp h0)
      have hLu_ne : L.toEuclideanLin uE ≠ 0 := fun h0 ↦ huE (hL_inj (h0.trans (map_zero _).symm))
      have hquad : star u ⬝ᵥ (Matrix.mulVec G u) = ‖L.toEuclideanLin uE‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← hLtL, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [star_trivial, dotProduct, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have heq : (Matrix.mulVec L u) r = (L.toEuclideanLin uE).ofLp r := rfl
        rw [heq]
      rw [hquad]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hLu_ne)
    have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
    let B : Matrix (Fin m) (Fin k) ℝ := G⁻¹ * L.transpose
    have hBL : B * L = 1 := by
      dsimp only [B]
      rw [Matrix.mul_assoc, hLtL, Matrix.nonsing_inv_mul G hG_unit]
    have hproj_id (x : EuclideanSpace ℝ (Fin k)) :
        (Q * Q.transpose).toEuclideanLin ((CFC.sqrt S).toEuclideanLin x) =
          (CFC.sqrt S).toEuclideanLin x := by
      obtain ⟨y, hy⟩ := hQ_range.symm ▸ LinearMap.mem_range_self (CFC.sqrt S).toEuclideanLin x
      rw [← hy, ← toEuclideanLin_mul_apply, Matrix.mul_assoc Q Q.transpose Q,
        hQ_orth, Matrix.mul_one]
    have hLLt : L * L.transpose = S := by
      have hmat_eq : (L * L.transpose).toEuclideanLin = S.toEuclideanLin := by
        ext x
        dsimp only [L]
        rw [Matrix.transpose_mul, hR_trans, Matrix.mul_assoc,
          ← Matrix.mul_assoc Q Q.transpose (CFC.sqrt S),
          toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hproj_id x,
          ← toEuclideanLin_mul_apply, hRR]
      ext i j
      have hentry := congrArg (fun M : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) ↦
        (M (EuclideanSpace.single j 1)).ofLp i) hmat_eq
      have heval (M : Matrix (Fin k) (Fin k) ℝ) :
          (M.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i = M i j := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
      rwa [heval, heval] at hentry
    have hBSBt : B * S * B.transpose = 1 := by
      calc B * S * B.transpose = B * (L * L.transpose) * B.transpose := by rw [hLLt]
        _ = (B * L) * (L.transpose * B.transpose) := by simp only [Matrix.mul_assoc]
        _ = (B * L) * (B * L).transpose := by rw [← Matrix.transpose_mul B L]
        _ = 1 := by rw [hBL, Matrix.transpose_one, Matrix.mul_one]
    let Yvec : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ B.toEuclideanLin (X ω - a)
    have hYvec_eq : Yvec = fun ω ↦ B.toEuclideanLin (X ω) + (-B.toEuclideanLin a) := by
      ext ω i
      dsimp only [Yvec]
      rw [map_sub, sub_eq_add_neg]
    have hYvec_law : HasLaw Yvec (multivariateGaussian 0 1) P := by
      have hB_meas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦
          B.toEuclideanLin x + (-B.toEuclideanLin a)) :=
        B.toEuclideanLin.toContinuousLinearMap.measurable.add_const _
      refine ⟨hYvec_eq ▸ hB_meas.aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
      calc Measure.map Yvec P
          = Measure.map ((fun x ↦ B.toEuclideanLin x + (-B.toEuclideanLin a)) ∘ X) P := by
              rw [hYvec_eq]; rfl
        _ = (P.map X).map (fun x ↦ B.toEuclideanLin x + (-B.toEuclideanLin a)) :=
              (AEMeasurable.map_map_of_aemeasurable hB_meas.aemeasurable hX.aemeasurable).symm
        _ = (multivariateGaussian a S).map
              (fun x ↦ B.toEuclideanLin x + (-B.toEuclideanLin a)) := by
              rw [hX.map_eq]
        _ = multivariateGaussian (B.toEuclideanLin a + (-B.toEuclideanLin a))
              (B * S * B.transpose) :=
              TauCeti.Probability.map_affine_multivariateGaussian a hS B (-B.toEuclideanLin a)
        _ = multivariateGaussian 0 1 := by rw [add_neg_cancel, hBSBt]
    let Y : Fin m → Ω → ℝ := fun i ω ↦ (Yvec ω).ofLp i
    let eOfLp : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
    have hmap_pi : Measure.map (fun ω i ↦ Y i ω) P =
        Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
      have hcomp : (fun ω i ↦ Y i ω) = eOfLp ∘ Yvec := rfl
      rw [hcomp,
        (AEMeasurable.map_map_of_aemeasurable eOfLp.measurable.aemeasurable
          hYvec_law.aemeasurable).symm,
        hYvec_law.map_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
      change Measure.map eOfLp (Measure.map eOfLp.symm (Measure.pi fun _ ↦ gaussianReal 0 1)) = _
      rw [eOfLp.measurable.aemeasurable.map_map_of_aemeasurable
        eOfLp.symm.measurable.aemeasurable]
      simp
    have hY_law (i : Fin m) : HasLaw (Y i) (gaussianReal 0 1) P := by
      have hmeas_eval : Measurable (Function.eval i : (Fin m → ℝ) → ℝ) := measurable_pi_apply i
      have hY_aem : AEMeasurable (Y i) P :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aemeasurable.comp_aemeasurable
          hYvec_law.aemeasurable
      refine ⟨hY_aem, ?_⟩
      have hcomp : Y i = Function.eval i ∘ (fun ω j ↦ Y j ω) := rfl
      have hpi_aem : AEMeasurable (fun ω j ↦ Y j ω) P :=
        eOfLp.measurable.aemeasurable.comp_aemeasurable hYvec_law.aemeasurable
      rw [hcomp, (AEMeasurable.map_map_of_aemeasurable hmeas_eval.aemeasurable hpi_aem).symm,
        hmap_pi, (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).map_eq]
    have hY_indep : iIndepFun Y P := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY_law i).aemeasurable, hmap_pi]
      congr 1; funext i; exact (hY_law i).map_eq.symm
    have hrange_L : LinearMap.range L.toEuclideanLin = LinearMap.range S.toEuclideanLin := by
      rw [← hS.range_toEuclideanLin_sqrt]
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨Q.toEuclideanLin u, (toEuclideanLin_mul_apply (CFC.sqrt S) Q u).symm⟩
      · intro hz
        rw [hS.range_toEuclideanLin_sqrt] at hz
        obtain ⟨w, rfl⟩ := hz
        obtain ⟨u, hu⟩ := hQ_range.symm ▸ LinearMap.mem_range_self (CFC.sqrt S).toEuclideanLin w
        refine ⟨u, ?_⟩
        dsimp only [L]
        rw [toEuclideanLin_mul_apply, hu, ← toEuclideanLin_mul_apply, hRR]
    have hae_mem : ∀ᵐ ω ∂P,
        X ω ∈ (AffineSubspace.mk' a (LinearMap.range S.toEuclideanLin) :
          Set (EuclideanSpace ℝ (Fin k))) := by
      have hclosed : IsClosed (AffineSubspace.mk' a (LinearMap.range S.toEuclideanLin) :
          Set (EuclideanSpace ℝ (Fin k))) := by
        have hsub : (AffineSubspace.mk' a (LinearMap.range S.toEuclideanLin) :
            Set (EuclideanSpace ℝ (Fin k))) =
            (fun v ↦ v + a) ''
              (LinearMap.range S.toEuclideanLin : Set (EuclideanSpace ℝ (Fin k))) := by
          ext x
          simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, mem_image]
          exact ⟨fun hx ↦ ⟨x - a, hx, sub_add_cancel x a⟩, fun ⟨v, hv, h⟩ ↦ h ▸ by simpa using hv⟩
        rw [hsub]
        exact (Homeomorph.addRight a).isClosed_image.mpr
          (LinearMap.range S.toEuclideanLin).isClosed_of_finiteDimensional
      rw [ae_iff]
      change P (X ⁻¹' (AffineSubspace.mk' a (LinearMap.range S.toEuclideanLin) :
        Set (EuclideanSpace ℝ (Fin k)))ᶜ) = 0
      rw [← Measure.map_apply₀ hX.aemeasurable hclosed.measurableSet.compl.nullMeasurableSet,
        hX.map_eq]
      exact ae_iff.mp (TauCeti.Probability.ae_mem_affineRange_multivariateGaussian hS a)
    have hX_ae : X =ᵐ[P] fun ω ↦
        L.toEuclideanLin ((EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ Y i ω)) + a := by
      filter_upwards [hae_mem] with ω hω
      have hdiff : X ω - a ∈ LinearMap.range L.toEuclideanLin := by
        rw [hrange_L]
        simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hω
      obtain ⟨y, hy⟩ := hdiff
      have heq_vec : (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ Y i ω) = y := by
        change Yvec ω = y
        dsimp only [Yvec]
        rw [← hy, ← toEuclideanLin_mul_apply, hBL, toEuclideanLin_one_apply]
      rw [heq_vec, hy, sub_add_cancel]
    exact ⟨Q, Y, hQ_orth, hQ_range, hY_indep, hY_law, hX_ae⟩
  · rintro ⟨Q, Y, hQ_orth, hQ_range, hindep, hY, hX_ae⟩
    let Yvec : Ω → EuclideanSpace ℝ (Fin m) :=
      fun ω ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ Y i ω)
    have hpi_law : Measure.map (fun ω i ↦ Y i ω) P =
        Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
      have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY i).aemeasurable).mp hindep
      rw [h1]
      congr 1; funext i; exact (hY i).map_eq
    let eToLp : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) := MeasurableEquiv.toLp 2 (Fin m → ℝ)
    have hYvec_law : HasLaw Yvec (multivariateGaussian 0 1) P := by
      have hcomp : Yvec = eToLp ∘ (fun ω i ↦ Y i ω) := rfl
      have hpi_aem : AEMeasurable (fun ω i ↦ Y i ω) P :=
        AEMeasurable.of_eval fun i ↦ (hY i).aemeasurable
      refine ⟨hcomp ▸ eToLp.measurable.aemeasurable.comp_aemeasurable hpi_aem, ?_⟩
      rw [hcomp,
        (AEMeasurable.map_map_of_aemeasurable eToLp.measurable.aemeasurable hpi_aem).symm,
        hpi_law, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
      rfl
    have hlaw_rep := (hrep.1 Q hQ_orth hQ_range).2.2 Yvec hYvec_law
    refine ⟨hlaw_rep.1.aemeasurable.congr hX_ae.symm, ?_⟩
    rw [Measure.map_congr hX_ae, hlaw_rep.1.map_eq]

/-- **Source erratum counterexample for Proposition 6.9 (`SamplingDistrTheory.tex`, lines
961–974)**: without requiring `range Q = range (CFC.sqrt S)`, the backward implication in
Proposition 6.9 fails even for `k = 2`, `m = 1`, `a = 0`, `S = diag(1, 0)` (positive semidefinite
of rank `1`), `Q = (0, 1)ᵀ` (`Qᵀ * Q = 1`), and `Y ~ 𝒩(0, 1)`: `X = S^{1/2} Q Y + a = 0` is
identically zero and therefore does not have law `𝒩(0, S)`. -/
theorem degenerateNormal_erratum_counterexample :
    let a : EuclideanSpace ℝ (Fin 2) := 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let P : Measure ℝ := gaussianReal 0 1
    let Y : Fin 1 → ℝ → ℝ := fun _ ω ↦ ω
    let X : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ (CFC.sqrt S * Q).toEuclideanLin
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun i ↦ Y i ω)) + a
    S.PosSemidef ∧ Matrix.rank S = 1 ∧ IsProbabilityMeasure P ∧
      Q.transpose * Q = 1 ∧ iIndepFun Y P ∧ (∀ i, HasLaw (Y i) (gaussianReal 0 1) P) ∧
      ¬ HasLaw X (multivariateGaussian a S) P := by
  dsimp only
  set a : EuclideanSpace ℝ (Fin 2) := 0
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  set Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  set P : Measure ℝ := gaussianReal 0 1
  set Y : Fin 1 → ℝ → ℝ := fun _ ω ↦ ω
  set X : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ (CFC.sqrt S * Q).toEuclideanLin
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun i ↦ Y i ω)) + a
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_rank : Matrix.rank S = 1 := by
    rw [show S = Matrix.diagonal ![1, 0] from rfl]
    have heq : LinearMap.range S.mulVecLin =
        Submodule.span ℝ {(Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)} := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w 0, ?_⟩
        ext i; fin_cases i <;> simp [S, Matrix.mulVec_diagonal]
      · rintro ⟨c, rfl⟩
        refine ⟨Pi.single 0 c, ?_⟩
        ext i; fin_cases i <;> simp [S, Matrix.mulVec_diagonal]
    rw [Matrix.rank, heq]
    exact finrank_span_singleton (by intro h0; have := congrFun h0 0; simp at this)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hQ_orth : Q.transpose * Q = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Matrix.mul_apply]
  have hY_law : ∀ i : Fin 1, HasLaw (Y i) (gaussianReal 0 1) P := fun _ ↦
    ⟨aemeasurable_id, Measure.map_id⟩
  have hY_indep : iIndepFun Y P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases hs : s = ∅
    · subst hs; simp
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hs_eq : s = {i} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩
      subst hs_eq; simp
  have hSQ : S * Q = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Q, Matrix.mul_apply]
  have hR_pos : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hR_trans : (CFC.sqrt S).transpose = CFC.sqrt S :=
    (Matrix.conjTranspose_eq_transpose_of_trivial (A := CFC.sqrt S)).symm.trans
      hR_pos.isHermitian.eq
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hX0 : ∀ ω, X ω = 0 := by
    intro ω
    set u := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun i ↦ Y i ω)
    have hnorm0 : ‖(CFC.sqrt S * Q).toEuclideanLin u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, toEuclideanLin_mul_apply]
      have hadj : ((CFC.sqrt S).toEuclideanLin).adjoint = (CFC.sqrt S).toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          (Matrix.conjTranspose_eq_transpose_of_trivial (A := CFC.sqrt S)).trans hR_trans]
      rw [← LinearMap.adjoint_inner_left, hadj, ← toEuclideanLin_mul_apply, hRR,
        ← toEuclideanLin_mul_apply, hSQ, map_zero, LinearMap.zero_apply, inner_zero_left]
    have hzero : (CFC.sqrt S * Q).toEuclideanLin u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    simp only [X, a]
    rw [hzero, zero_add]
  refine ⟨hS, hS_rank, hP_prob, hQ_orth, hY_indep, hY_law, fun hX ↦ ?_⟩
  let l : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hproj := ((isMultivariateNormal_iff_hasLaw hS).mpr hX).2 l
  have hl_var : ⟪S.toEuclideanLin l, l⟫ = 1 := by
    have hSl : S.toEuclideanLin l = l := by
      ext i; fin_cases i <;>
        simp [l, S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    rw [hSl, PiLp.inner_apply]
    simp [l, EuclideanSpace.single]
  have hproj_eq : (fun ω ↦ ⟪l, X ω⟫) = fun _ ↦ 0 := funext fun ω ↦ by rw [hX0 ω, inner_zero_right]
  have hla0 : ⟪l, a⟫ = 0 := by simp [a]
  have hmap_dirac : Measure.map (fun ω ↦ ⟪l, X ω⟫) P = Measure.dirac 0 := by
    rw [hproj_eq, Measure.map_const, measure_univ, one_smul]
  have hv_ne : (⟨max ⟪S.toEuclideanLin l, l⟫ 0, le_max_right _ _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h1 : ((⟨max ⟪S.toEuclideanLin l, l⟫ 0, le_max_right _ _⟩ : ℝ≥0) : ℝ) = 0 :=
      congrArg NNReal.toReal h
    change max ⟪S.toEuclideanLin l, l⟫ 0 = 0 at h1
    rw [hl_var] at h1
    norm_num at h1
  have hdirac_eq : Measure.dirac (0 : ℝ) =
      gaussianReal 0 ⟨max ⟪S.toEuclideanLin l, l⟫ 0, le_max_right _ _⟩ := by
    rw [← hmap_dirac, hproj.map_eq, hla0]
  have h1 : (Measure.dirac (0 : ℝ)) {0} = 1 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
  have h0 : gaussianReal 0 ⟨max ⟪S.toEuclideanLin l, l⟫ 0, le_max_right _ _⟩ {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ (measure_singleton 0)]
  exact one_ne_zero (h1.symm.trans ((congrArg (fun μ : Measure ℝ ↦ μ {0}) hdirac_eq).trans h0))

end MultivariateNormal

end Papers.arxiv_2110_01441
