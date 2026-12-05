module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2105_10673.SingularValueInfSup
public import Papers.arxiv_2105_10673.FullNormScaleDependence
public import Papers.arxiv_2105_10673.HDivSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Concrete Non-Degenerate Continuous and Discrete Inf–Sup Instantiations

This module provides non-degenerate continuous and discrete instantiations of Sections 2–4 of
V. Jain and M. Gerritsma, *"Estimation and numerical validation of inf-sup constant for bilinear
form `(p, div u)`"*, `arXiv:2105.10673v1`:

1. `exists_mimeticIncidence_infSup_witness`: concrete `2 × 3` mimetic divergence incidence
   witness (`E21.HasFullRowRank`, singular `S_x`, `β = β_h = 1`, `0 < β_{H(div)} < 1`).
2. `exists_conformingMixedDofSpace`: non-degenerate `Fin 2 × Fin 3` conforming mixed
   `H(div; (0, 1)^2) × L^2((0, 1)^2)` space on `squareDomain 1 = (0, 1)^2` with a nontrivial
   divergence-free velocity mode, exact mass/incidence matrices, singular `S_x`, `β = β_h = 1`,
   and `0 < β_{H(div)} < 1`.
3. `quadGridDivIncidence`, `quadGridDivIncidence_infSup`: general `K_x × K_y` 2D rectangular
   quadrilateral grid discrete divergence incidence matrix and its inf–sup constants for arbitrary
   SPD mass matrices `M1`, `M2` (e.g., `M1 = 1`, `M2 = 1` via `Matrix.PosDef.one`).

## Source correspondence

- `stability_constant3.tex` Section 4 (lines 323–360,
  ``, ``):
  `exists_mimeticIncidence_infSup_witness`, `exists_conformingMixedDofSpace`,
  `quadGridDivIncidence`, `quadGridDivIncidence_infSup`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Filter MeasureTheory Matrix Module Set SobolevDiv TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace MatrixOrder Topology

section NonVacuityWitness

/-- Concrete `2 × 3` mimetic divergence incidence witness (`M2 = 2 • 1`, `M1 = 1`) with full row
rank, singular `matrixSx E21 M2`, `β = β_h = 1`, and `0 < fullHDivInfSupConst M1 E21 M2 < 1`. -/
theorem exists_mimeticIncidence_infSup_witness :
    ∃ (E21 : Matrix (Fin 2) (Fin 3) ℝ) (M2 : Matrix (Fin 2) (Fin 2) ℝ)
      (M1 : Matrix (Fin 3) (Fin 3) ℝ) (hM2 : M2.PosDef),
      Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      E21.HasFullRowRank ∧
      M1.PosDef ∧
      ¬ IsUnit (matrixSx E21 M2) ∧
      reducedInfSupConst E21 M2 M1 = 1 ∧
      numericInfSupConst E21 hM2 = 1 ∧
      0 < fullHDivInfSupConst M1 E21 M2 ∧
      fullHDivInfSupConst M1 E21 M2 < 1 := by
  let E21 : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin _ ↦
      if i = 0 then (if j = 0 then -1 else if j = 1 then 1 else 0)
      else (if j = 1 then -1 else if j = 2 then 1 else 0)
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let M1 : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hM2 : M2.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hM1 : M1.PosDef := Matrix.PosDef.one
  have hE_rank : E21.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_def]
    intro y
    refine ⟨fun j ↦ if j = 0 then -y 0 else if j = 1 then 0 else y 1, ?_⟩
    ext i
    fin_cases i <;> simp [E21, mulVec, dotProduct, Fin.sum_univ_three]
  have hcard : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
  obtain ⟨hfull_pos, hfull_lt⟩ := fullHDivInfSupConst_lt_one hE_rank hM1 hM2
  exact ⟨E21, M2, M1, hM2, hcard, hE_rank, hM1,
    not_isUnit_matrixSx_of_card_lt hM2 hcard,
    reducedInfSupConst_eq_one_of_hasFullRowRank hE_rank hM2 hM1,
    numericInfSupConst_eq_one_of_hasFullRowRank hE_rank hM2,
    hfull_pos, hfull_lt⟩

/-! ### Non-Degenerate `Fin 2 × Fin 3` Conforming Mixed `H(div; (0, 1)^2) × L^2` Space -/

private lemma setIntegral_squareDomain_one_coord (g : ℝ → ℝ) :
    ∫ x in (squareDomain 1 : Set (EuclideanSpace ℝ (Fin 2))), g (x.ofLp 0) ∂volume =
      ∫ t in Ioo (0 : ℝ) 1, g t ∂volume := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (x.ofLp 0, x.ofLp 1)
  have hf_emb : MeasurableEmbedding f :=
    (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ).measurableEmbedding.comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).toHomeomorph.measurableEmbedding
  have hf_mp : MeasurePreserving f volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo fun _ : Fin 2 ↦ ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : f ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      (squareDomain 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, SetLike.mem_coe,
      mem_squareDomain_iff, Fin.forall_fin_two, f]
  have hfun : ∀ x : EuclideanSpace ℝ (Fin 2),
      g (x.ofLp 0) = (fun z : ℝ × ℝ ↦ g z.1 * (1 : ℝ)) (f x) := fun _ ↦ (mul_one _).symm
  simp_rw [hfun]
  rw [← hpre, hf_mp.setIntegral_preimage_emb hf_emb (fun z : ℝ × ℝ ↦ g z.1 * (1 : ℝ))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul g (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1),
    integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one, mul_one]

private lemma integral_Ioo_sub_half_pow (k : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, (t - 1 / 2) ^ k ∂volume =
      ((1 / 2 : ℝ) ^ (k + 1) - (-(1 / 2 : ℝ)) ^ (k + 1)) / (k + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) (1 / 2 : ℝ),
    integral_pow]
  norm_num

private def e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
private def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1

private lemma inner_e0_e0 : ⟪e0, e0⟫_ℝ = 1 := by
  rw [e0, real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, one_pow]

private lemma inner_e1_e1 : ⟪e1, e1⟫_ℝ = 1 := by
  rw [e1, real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1, one_pow]

private lemma inner_e0_e1 : ⟪e0, e1⟫_ℝ = 0 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

private def proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

private def oneDVelField : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  proj0.smulRight e0

private lemma trace_oneDVelField :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) oneDVelField.toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h0 : oneDVelField.toLinearMap (b 0) = b 0 := by
    ext i; fin_cases i <;> simp [oneDVelField, proj0, b, e0]
  have h1 : oneDVelField.toLinearMap (b 1) = 0 := by
    ext i; fin_cases i <;> simp [oneDVelField, proj0, b]
  have hM00 : LinearMap.toMatrix b b oneDVelField.toLinearMap 0 0 = 1 := by
    rw [LinearMap.toMatrix_apply, h0, b.repr_self, Finsupp.single_eq_same]
  have hM11 : LinearMap.toMatrix b b oneDVelField.toLinearMap 1 1 = 0 := by
    rw [LinearMap.toMatrix_apply, h1, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ b oneDVelField.toLinearMap, Matrix.trace,
    Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, hM00, hM11, add_zero]

private lemma proj0_apply (x : EuclideanSpace ℝ (Fin 2)) : proj0 x = x.ofLp 0 := rfl

private def u0Fn (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (proj0 x - 1 / 2) • e0

private def u1Fn (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) * (proj0 x - 1 / 2) ^ 2) • e0

private def u2Fn (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := e1

private lemma contDiff_u0Fn : ContDiff ℝ 1 u0Fn :=
  show ContDiff ℝ 1 (fun x ↦ (proj0 x - 1 / 2) • e0) from
    (proj0.contDiff.sub contDiff_const).smul contDiff_const

private lemma contDiff_u1Fn : ContDiff ℝ 1 u1Fn :=
  show ContDiff ℝ 1 (fun x ↦ ((1 / 2 : ℝ) * (proj0 x - 1 / 2) ^ 2) • e0) from
    (contDiff_const.mul ((proj0.contDiff.sub contDiff_const).pow 2)).smul contDiff_const

private lemma contDiff_u2Fn : ContDiff ℝ 1 u2Fn :=
  show ContDiff ℝ 1 (fun _ ↦ e1) from contDiff_const

private lemma fderiv_u0Fn (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ u0Fn x = oneDVelField := by
  have h : HasFDerivAt u0Fn oneDVelField x :=
    (proj0.hasFDerivAt.sub_const (1 / 2 : ℝ)).smul_const e0
  exact h.fderiv

private lemma fderiv_u1Fn (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ u1Fn x = (proj0 x - 1 / 2) • oneDVelField := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ proj0 y - 1 / 2) proj0 x :=
    proj0.hasFDerivAt.sub_const (1 / 2 : ℝ)
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (proj0 y - 1 / 2) ^ 2)
      ((proj0 x - 1 / 2) • proj0) x := by
    have hmul := (h0.mul h0).const_mul (1 / 2 : ℝ)
    convert hmul using 1
    · ext y; simp only [Pi.mul_apply, sq]
    · ext v; simp; ring
  have h : HasFDerivAt u1Fn (((proj0 x - 1 / 2) • proj0).smulRight e0) x :=
    hsq.smul_const e0
  rw [h.fderiv]
  ext v
  simp [oneDVelField, mul_assoc]

private lemma fderiv_u2Fn (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ u2Fn x = 0 :=
  fderiv_const_apply (𝕜 := ℝ) (x := x) e1

private lemma inner_add_smul_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v0 v1 : V} (h01 : ⟪v0, v1⟫_ℝ = 0) (a0 a1 b0 b1 : ℝ) :
    ⟪a0 • v0 + a1 • v1, b0 • v0 + b1 • v1⟫_ℝ =
      a0 * b0 * ⟪v0, v0⟫_ℝ + a1 * b1 * ⟪v1, v1⟫_ℝ := by
  have h10 : ⟪v1, v0⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h01, h10]
  ring

private lemma norm_sq_add_smul_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v0 v1 : V} (h01 : ⟪v0, v1⟫_ℝ = 0) (a0 a1 : ℝ) :
    ‖a0 • v0 + a1 • v1‖ ^ 2 = a0 ^ 2 * ⟪v0, v0⟫_ℝ + a1 ^ 2 * ⟪v1, v1⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_add_smul_two h01]
  ring

private lemma norm_sq_add_smul_three {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v0 v1 v2 : V} (h01 : ⟪v0, v1⟫_ℝ = 0) (h02 : ⟪v0, v2⟫_ℝ = 0) (h12 : ⟪v1, v2⟫_ℝ = 0)
    (b0 b1 b2 : ℝ) :
    ‖b0 • v0 + b1 • v1 + b2 • v2‖ ^ 2 =
      b0 ^ 2 * ⟪v0, v0⟫_ℝ + b1 ^ 2 * ⟪v1, v1⟫_ℝ + b2 ^ 2 * ⟪v2, v2⟫_ℝ := by
  have h12_orth : ⟪b0 • v0 + b1 • v1, v2⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h02, h12]
    ring
  have hw := norm_sq_add_smul_two h12_orth 1 b2
  rw [one_smul, one_pow, one_mul, real_inner_self_eq_norm_sq, norm_sq_add_smul_two h01] at hw
  exact hw

private def witnessM2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 : ℝ) / 12]
private def witnessM2Inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (12 : ℝ)]
private def witnessM1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(1 : ℝ) / 12, (1 : ℝ) / 320, 1]
private def witnessE21 : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]

private lemma witnessM2_posDef : witnessM2.PosDef := by
  rw [witnessM2, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
private lemma witnessM1_posDef : witnessM1.PosDef := by
  rw [witnessM1, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
private lemma witnessM2_inv_eq : witnessM2⁻¹ = witnessM2Inv := by
  refine Matrix.inv_eq_right_inv ?_
  rw [witnessM2, witnessM2Inv, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
private lemma witnessE21_hasFullRowRank : witnessE21.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_def]; intro y; refine ⟨![y 0, y 1, 0], ?_⟩
  ext i; fin_cases i <;> simp [witnessE21, mulVec, dotProduct, Fin.sum_univ_three]
private lemma witness_pairing_quad (c : Fin 2 → ℝ) (b : Fin 3 → ℝ) :
    c ⬝ᵥ (witnessE21 *ᵥ b) = c 0 * b 0 + c 1 * b 1 := by
  simp [witnessE21, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
private lemma witness_pres_quad (c : Fin 2 → ℝ) :
    c ⬝ᵥ (witnessM2⁻¹ *ᵥ c) = c 0 ^ 2 + 12 * c 1 ^ 2 := by
  rw [witnessM2_inv_eq]
  simp [witnessM2Inv, mulVec_diagonal, dotProduct, Fin.sum_univ_two]; ring

private lemma witness_reduced_quad (b : Fin 3 → ℝ) :
    b ⬝ᵥ (divGramMatrix witnessE21 witnessM2 *ᵥ b) = b 0 ^ 2 + (1 / 12 : ℝ) * b 1 ^ 2 := by
  rw [divGramMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  have hEb : witnessE21 *ᵥ b = ![b 0, b 1] := by
    ext i
    fin_cases i <;> simp [witnessE21, mulVec, dotProduct, Fin.sum_univ_three]
  rw [hEb]
  simp [witnessM2, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

private lemma witness_full_quad (b : Fin 3 → ℝ) :
    b ⬝ᵥ ((witnessM1 + divGramMatrix witnessE21 witnessM2) *ᵥ b) =
      ((1 / 12 : ℝ) * b 0 ^ 2 + (1 / 320 : ℝ) * b 1 ^ 2 + b 2 ^ 2) +
        (b 0 ^ 2 + (1 / 12 : ℝ) * b 1 ^ 2) := by
  rw [add_mulVec, dotProduct_add, witness_reduced_quad]
  have hM1b : b ⬝ᵥ (witnessM1 *ᵥ b) =
      (1 / 12 : ℝ) * b 0 ^ 2 + (1 / 320 : ℝ) * b 1 ^ 2 + b 2 ^ 2 := by
    simp [witnessM1, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    ring
  rw [hM1b]

private lemma inner_toLp_squareDomain {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1)))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1)))
    {φ : ℝ → ℝ} (hfg : ∀ x : EuclideanSpace ℝ (Fin 2), f x * g x = φ (x.ofLp 0)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ t in Ioo (0 : ℝ) 1, φ t ∂volume := by
  rw [L2.inner_def]
  have hae : ∫ x in (squareDomain 1 : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪hf.toLp f x, hg.toLp g x⟫_ℝ ∂volume =
      ∫ x in (squareDomain 1 : Set (EuclideanSpace ℝ (Fin 2))), φ (x.ofLp 0) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm, hfg x]
  rw [hae, setIntegral_squareDomain_one_coord]

private lemma inner_field_ofContDiff_squareDomain
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {φ : ℝ → ℝ} (hfg : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪f x, g x⟫_ℝ = φ (x.ofLp 0)) :
    ⟪SobolevDiv.HDiv.field (HDiv.ofContDiff (mu := volume) (isBounded_squareDomain 1) hf),
      SobolevDiv.HDiv.field (HDiv.ofContDiff (mu := volume) (isBounded_squareDomain 1) hg)⟫_ℝ =
      ∫ t in Ioo (0 : ℝ) 1, φ t ∂volume := by
  rw [L2.inner_def]
  have hae : ∫ x in (squareDomain 1 : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪SobolevDiv.HDiv.field (HDiv.ofContDiff (mu := volume) (isBounded_squareDomain 1) hf) x,
        SobolevDiv.HDiv.field (HDiv.ofContDiff (mu := volume) (isBounded_squareDomain 1) hg) x⟫_ℝ
        ∂volume =
      ∫ x in (squareDomain 1 : Set (EuclideanSpace ℝ (Fin 2))), φ (x.ofLp 0) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [HDiv.field_ofContDiff_ae (mu := volume) (isBounded_squareDomain 1) hf,
      HDiv.field_ofContDiff_ae (mu := volume) (isBounded_squareDomain 1) hg] with x hfx hgx
    rw [hfx, hgx, hfg x]
  rw [hae, setIntegral_squareDomain_one_coord]

private lemma witnessP0_mem :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact continuousOn_const
    (isBounded_squareDomain 1).isCompact_closure (squareDomain 1).isOpen.measurableSet
    subset_closure 2

private lemma witnessP1_mem :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ proj0 x - 1 / 2) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact
    (proj0.continuous.sub continuous_const).continuousOn
    (isBounded_squareDomain 1).isCompact_closure (squareDomain 1).isOpen.measurableSet
    subset_closure 2

private def witnessP0 :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1)) :=
  witnessP0_mem.toLp (fun _ ↦ (1 : ℝ))
private def witnessP1 :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1)) :=
  witnessP1_mem.toLp (fun x ↦ proj0 x - 1 / 2)
private def witnessU0 : HDiv (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1) :=
  HDiv.ofContDiff (isBounded_squareDomain 1) contDiff_u0Fn
private def witnessU1 : HDiv (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1) :=
  HDiv.ofContDiff (isBounded_squareDomain 1) contDiff_u1Fn
private def witnessU2 : HDiv (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1) :=
  HDiv.ofContDiff (isBounded_squareDomain 1) contDiff_u2Fn

private lemma div_witnessU0 : SobolevDiv.HDiv.div witnessU0 = witnessP0 := by
  apply Lp.ext
  dsimp only [witnessU0, witnessP0]
  filter_upwards [HDiv.div_ofContDiff_ae (mu := volume) (isBounded_squareDomain 1) contDiff_u0Fn,
    witnessP0_mem.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, fderiv_u0Fn]
  exact trace_oneDVelField

private lemma div_witnessU1 : SobolevDiv.HDiv.div witnessU1 = witnessP1 := by
  apply Lp.ext
  dsimp only [witnessU1, witnessP1]
  filter_upwards [HDiv.div_ofContDiff_ae (mu := volume) (isBounded_squareDomain 1) contDiff_u1Fn,
    witnessP1_mem.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, fderiv_u1Fn, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (oneDVelField : _) = 1 from
      trace_oneDVelField,
    mul_one]

private lemma div_witnessU2 : SobolevDiv.HDiv.div witnessU2 = 0 := by
  apply Lp.ext
  dsimp only [witnessU2]
  filter_upwards [HDiv.div_ofContDiff_ae (mu := volume) (isBounded_squareDomain 1) contDiff_u2Fn,
    Lp.coeFn_zero ℝ 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1))] with x hx1 hx2
  rw [hx1, hx2, fderiv_u2Fn, ContinuousLinearMap.toLinearMap_zero, map_zero, Pi.zero_apply]

private lemma inner_witnessP0_P0 : ⟪witnessP0, witnessP0⟫_ℝ = 1 := by
  rw [witnessP0, inner_toLp_squareDomain witnessP0_mem witnessP0_mem
    (φ := fun t ↦ (t - 1 / 2) ^ 0) (fun _ ↦ by norm_num), integral_Ioo_sub_half_pow 0]
  norm_num

private lemma inner_witnessP0_P1 : ⟪witnessP0, witnessP1⟫_ℝ = 0 := by
  rw [witnessP0, witnessP1, inner_toLp_squareDomain witnessP0_mem witnessP1_mem
    (φ := fun t ↦ (t - 1 / 2) ^ 1) (fun x ↦ by
      change 1 * (proj0 x - 1 / 2) = (x.ofLp 0 - 1 / 2) ^ 1
      rw [proj0_apply]; ring),
    integral_Ioo_sub_half_pow 1]
  norm_num

private lemma inner_witnessP1_P1 : ⟪witnessP1, witnessP1⟫_ℝ = (1 : ℝ) / 12 := by
  rw [witnessP1, inner_toLp_squareDomain witnessP1_mem witnessP1_mem
    (φ := fun t ↦ (t - 1 / 2) ^ 2) (fun x ↦ by
      change (proj0 x - 1 / 2) * (proj0 x - 1 / 2) = (x.ofLp 0 - 1 / 2) ^ 2
      rw [proj0_apply]; ring),
    integral_Ioo_sub_half_pow 2]
  norm_num

private lemma inner_witnessF0_F0 :
    ⟪SobolevDiv.HDiv.field witnessU0, SobolevDiv.HDiv.field witnessU0⟫_ℝ = (1 : ℝ) / 12 := by
  rw [witnessU0, inner_field_ofContDiff_squareDomain contDiff_u0Fn contDiff_u0Fn
    (φ := fun t ↦ (t - 1 / 2) ^ 2) (fun x ↦ by
      simp only [u0Fn, real_inner_smul_left, real_inner_smul_right, inner_e0_e0, proj0_apply]
      ring),
    integral_Ioo_sub_half_pow 2]
  norm_num

private lemma inner_witnessF1_F1 :
    ⟪SobolevDiv.HDiv.field witnessU1, SobolevDiv.HDiv.field witnessU1⟫_ℝ = (1 : ℝ) / 320 := by
  rw [witnessU1, inner_field_ofContDiff_squareDomain contDiff_u1Fn contDiff_u1Fn
    (φ := fun t ↦ (1 / 4 : ℝ) * (t - 1 / 2) ^ 4) (fun x ↦ by
      simp only [u1Fn, real_inner_smul_left, real_inner_smul_right, inner_e0_e0, proj0_apply]
      ring),
    integral_const_mul, integral_Ioo_sub_half_pow 4]
  norm_num

private lemma inner_witnessF2_F2 :
    ⟪SobolevDiv.HDiv.field witnessU2, SobolevDiv.HDiv.field witnessU2⟫_ℝ = 1 := by
  rw [witnessU2, inner_field_ofContDiff_squareDomain contDiff_u2Fn contDiff_u2Fn
    (φ := fun t ↦ (t - 1 / 2) ^ 0) (fun _ ↦ by simp only [u2Fn, inner_e1_e1, pow_zero]),
    integral_Ioo_sub_half_pow 0]
  norm_num

private lemma inner_witnessF0_F1 :
    ⟪SobolevDiv.HDiv.field witnessU0, SobolevDiv.HDiv.field witnessU1⟫_ℝ = 0 := by
  rw [witnessU0, witnessU1, inner_field_ofContDiff_squareDomain contDiff_u0Fn contDiff_u1Fn
    (φ := fun t ↦ (1 / 2 : ℝ) * (t - 1 / 2) ^ 3) (fun x ↦ by
      simp only [u0Fn, u1Fn, real_inner_smul_left, real_inner_smul_right, inner_e0_e0,
        proj0_apply]
      ring),
    integral_const_mul, integral_Ioo_sub_half_pow 3]
  norm_num

private lemma inner_witnessF0_F2 :
    ⟪SobolevDiv.HDiv.field witnessU0, SobolevDiv.HDiv.field witnessU2⟫_ℝ = 0 := by
  rw [witnessU0, witnessU2, inner_field_ofContDiff_squareDomain contDiff_u0Fn contDiff_u2Fn
    (φ := fun _ ↦ 0) (fun x ↦ by simp only [u0Fn, u2Fn, real_inner_smul_left, inner_e0_e1,
      mul_zero]),
    integral_zero]

private lemma inner_witnessF1_F2 :
    ⟪SobolevDiv.HDiv.field witnessU1, SobolevDiv.HDiv.field witnessU2⟫_ℝ = 0 := by
  rw [witnessU1, witnessU2, inner_field_ofContDiff_squareDomain contDiff_u1Fn contDiff_u2Fn
    (φ := fun _ ↦ 0) (fun x ↦ by simp only [u1Fn, u2Fn, real_inner_smul_left, inner_e0_e1,
      mul_zero]),
    integral_zero]

private def witnessPhiP :
    (Fin 2 → ℝ) →ₗ[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (squareDomain 1)) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight witnessP0 +
    ((12 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight witnessP1

private lemma witnessPhiP_apply (c : Fin 2 → ℝ) :
    witnessPhiP c = c 0 • witnessP0 + (12 * c 1) • witnessP1 := rfl

private def witnessPhiV :
    (Fin 3 → ℝ) →ₗ[ℝ] HDiv (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).smulRight witnessU0 +
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).smulRight witnessU1 +
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).smulRight witnessU2

private lemma witnessPhiV_apply (b : Fin 3 → ℝ) :
    witnessPhiV b = b 0 • witnessU0 + b 1 • witnessU1 + b 2 • witnessU2 := rfl

private lemma witnessPhiP_norm_sq (c : Fin 2 → ℝ) :
    ‖witnessPhiP c‖ ^ 2 = c 0 ^ 2 + 12 * c 1 ^ 2 := by
  rw [witnessPhiP_apply, norm_sq_add_smul_two inner_witnessP0_P1, inner_witnessP0_P0,
    inner_witnessP1_P1]
  ring

private lemma hdiv_div_add3 (b0 b1 b2 : ℝ)
    (v0 v1 v2 : HDiv (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1)) :
    SobolevDiv.HDiv.div (b0 • v0 + b1 • v1 + b2 • v2) =
      b0 • SobolevDiv.HDiv.div v0 + b1 • SobolevDiv.HDiv.div v1 +
        b2 • SobolevDiv.HDiv.div v2 := by
  simp only [map_add, map_smul]

private lemma hdiv_field_add3 (b0 b1 b2 : ℝ)
    (v0 v1 v2 : HDiv (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1)) :
    SobolevDiv.HDiv.field (b0 • v0 + b1 • v1 + b2 • v2) =
      b0 • SobolevDiv.HDiv.field v0 + b1 • SobolevDiv.HDiv.field v1 +
        b2 • SobolevDiv.HDiv.field v2 := by
  simp only [map_add, map_smul]

private lemma witnessPhiV_div (b : Fin 3 → ℝ) :
    SobolevDiv.HDiv.div (witnessPhiV b) = b 0 • witnessP0 + b 1 • witnessP1 := by
  rw [witnessPhiV_apply, hdiv_div_add3, div_witnessU0, div_witnessU1, div_witnessU2,
    smul_zero, add_zero]

private lemma witnessPhiV_field (b : Fin 3 → ℝ) :
    SobolevDiv.HDiv.field (witnessPhiV b) =
      b 0 • SobolevDiv.HDiv.field witnessU0 + b 1 • SobolevDiv.HDiv.field witnessU1 +
        b 2 • SobolevDiv.HDiv.field witnessU2 := by
  rw [witnessPhiV_apply, hdiv_field_add3]

private lemma witnessPhiV_div_norm_sq (b : Fin 3 → ℝ) :
    ‖SobolevDiv.HDiv.div (witnessPhiV b)‖ ^ 2 = b 0 ^ 2 + (1 / 12 : ℝ) * b 1 ^ 2 := by
  rw [witnessPhiV_div, norm_sq_add_smul_two inner_witnessP0_P1, inner_witnessP0_P0,
    inner_witnessP1_P1]
  ring

private lemma witnessPhiV_norm_sq (b : Fin 3 → ℝ) :
    ‖witnessPhiV b‖ ^ 2 =
      ((1 / 12 : ℝ) * b 0 ^ 2 + (1 / 320 : ℝ) * b 1 ^ 2 + b 2 ^ 2) +
        (b 0 ^ 2 + (1 / 12 : ℝ) * b 1 ^ 2) := by
  rw [HDiv.norm_sq_eq, witnessPhiV_field, witnessPhiV_div_norm_sq,
    norm_sq_add_smul_three inner_witnessF0_F1 inner_witnessF0_F2 inner_witnessF1_F2,
    inner_witnessF0_F0, inner_witnessF1_F1, inner_witnessF2_F2]
  ring

private lemma witnessPhiP_injective : Function.Injective witnessPhiP := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h0 := witnessPhiP_norm_sq c
  rw [hc, norm_zero, zero_pow two_ne_zero] at h0
  ext i
  simp only [Pi.zero_apply]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]

private lemma witnessPhiV_injective : Function.Injective witnessPhiV := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have h0 := witnessPhiV_norm_sq b
  rw [hb, norm_zero, zero_pow two_ne_zero] at h0
  ext i
  simp only [Pi.zero_apply]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (b 0), sq_nonneg (b 1), sq_nonneg (b 2)]

private def witnessDofPres : LinearMap.range witnessPhiP ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.ofInjective witnessPhiP witnessPhiP_injective).symm

private def witnessDofVel : LinearMap.range witnessPhiV ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  (LinearEquiv.ofInjective witnessPhiV witnessPhiV_injective).symm

private lemma witnessDofPres_eq (p : LinearMap.range witnessPhiP) :
    p.1 = witnessPhiP (witnessDofPres p) :=
  (congrArg Subtype.val
    ((LinearEquiv.ofInjective witnessPhiP witnessPhiP_injective).apply_symm_apply p)).symm

private lemma witnessDofVel_eq (u : LinearMap.range witnessPhiV) :
    u.1 = witnessPhiV (witnessDofVel u) :=
  (congrArg Subtype.val
    ((LinearEquiv.ofInjective witnessPhiV witnessPhiV_injective).apply_symm_apply u)).symm

private lemma witness_pairing_coord (c : Fin 2 → ℝ) (b : Fin 3 → ℝ) :
    divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1)
      (witnessPhiP c) (witnessPhiV b) = c ⬝ᵥ (witnessE21 *ᵥ b) := by
  rw [divBilinForm_apply, witnessPhiP_apply, witnessPhiV_div, witness_pairing_quad,
    inner_add_smul_two inner_witnessP0_P1 (c 0) (12 * c 1) (b 0) (b 1),
    inner_witnessP0_P0, inner_witnessP1_P1]
  ring

private lemma witness_pres_coord (c : Fin 2 → ℝ) :
    ‖witnessPhiP c‖ = dualPresNorm witnessM2 c := by
  have h := congrArg Real.sqrt ((witnessPhiP_norm_sq c).trans (witness_pres_quad c).symm)
  rw [Real.sqrt_sq (norm_nonneg (witnessPhiP c))] at h
  rw [dualPresNorm_def]
  exact h

private lemma witness_reduced_coord (b : Fin 3 → ℝ) :
    hDivReducedNorm (witnessPhiV b) = reducedVelNorm witnessE21 witnessM2 b := by
  have h := congrArg Real.sqrt ((witnessPhiV_div_norm_sq b).trans (witness_reduced_quad b).symm)
  rw [Real.sqrt_sq (norm_nonneg (SobolevDiv.HDiv.div (witnessPhiV b)))] at h
  rw [hDivReducedNorm_def, reducedVelNorm_def]
  exact h

private lemma witness_full_coord (b : Fin 3 → ℝ) :
    ‖witnessPhiV b‖ = fullHDivVelNorm witnessM1 witnessE21 witnessM2 b := by
  have h := congrArg Real.sqrt ((witnessPhiV_norm_sq b).trans (witness_full_quad b).symm)
  rw [Real.sqrt_sq (norm_nonneg (witnessPhiV b))] at h
  exact h

private def witnessConformingSpace :
    ConformingMixedDofSpace
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1) (Fin 2) (Fin 3) where
  velSpace := LinearMap.range witnessPhiV
  presSpace := LinearMap.range witnessPhiP
  dofVel := witnessDofVel
  dofPres := witnessDofPres
  M1 := witnessM1
  M2 := witnessM2
  E21 := witnessE21
  pairing_eq p u :=
    (congrArg₂ (fun x y ↦
      divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1) x y)
      (witnessDofPres_eq p) (witnessDofVel_eq u)).trans
      (witness_pairing_coord (witnessDofPres p) (witnessDofVel u))
  presNorm_eq p :=
    (congrArg norm (witnessDofPres_eq p)).trans (witness_pres_coord (witnessDofPres p))
  reducedNorm_eq u :=
    (congrArg hDivReducedNorm (witnessDofVel_eq u)).trans (witness_reduced_coord (witnessDofVel u))
  fullNorm_eq u :=
    (congrArg norm (witnessDofVel_eq u)).trans (witness_full_coord (witnessDofVel u))

/-- Non-degenerate `Fin 2 × Fin 3` conforming mixed space on `squareDomain 1 = (0, 1)^2` spanned
by `u₀(x) = (x₀ - 1/2) e₀`, `u₁(x) = (1/2)(x₀ - 1/2)^2 e₀`, `u₂(x) = e₁` (`div u₂ = 0`) and
`p₀(x) = 1`, `p₁(x) = x₀ - 1/2`, with full row rank, singular `S_x`, `β = β_h = 1`, and
`0 < fullHDivInfSupConst < 1`. -/
theorem exists_conformingMixedDofSpace :
    ∃ (S : ConformingMixedDofSpace
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareDomain 1) (Fin 2) (Fin 3))
      (hM2 : S.M2.PosDef),
      Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      S.E21.HasFullRowRank ∧
      S.M1.PosDef ∧
      ¬ IsUnit (matrixSx S.E21 S.M2) ∧
      reducedInfSupConst S.E21 S.M2 S.M1 = 1 ∧
      numericInfSupConst S.E21 hM2 = 1 ∧
      0 < fullHDivInfSupConst S.M1 S.E21 S.M2 ∧
      fullHDivInfSupConst S.M1 S.E21 S.M2 < 1 := by
  have hcard : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
  obtain ⟨hfull_pos, hfull_lt⟩ :=
    fullHDivInfSupConst_lt_one witnessE21_hasFullRowRank witnessM1_posDef witnessM2_posDef
  exact ⟨witnessConformingSpace, witnessM2_posDef, hcard, witnessE21_hasFullRowRank,
    witnessM1_posDef, not_isUnit_matrixSx_of_card_lt witnessM2_posDef hcard,
    reducedInfSupConst_eq_one_of_hasFullRowRank witnessE21_hasFullRowRank witnessM2_posDef
      witnessM1_posDef,
    numericInfSupConst_eq_one_of_hasFullRowRank witnessE21_hasFullRowRank witnessM2_posDef,
    hfull_pos, hfull_lt⟩

/-! ### 2D Quadrilateral Grid Discrete Divergence Incidence Matrix -/

/-- **2D Rectangular Quadrilateral Grid Discrete Divergence Incidence Matrix (`E^{2,1}`)**:
maps horizontal and vertical edge fluxes on a `K_x × K_y` cell grid to cell-wise net outward flux
`(E21 u) (i, j) = (u (Sum.inl (i.succ, j)) - u (Sum.inl (i.castSucc, j))) +
  (u (Sum.inr (i, j.succ)) - u (Sum.inr (i, j.castSucc)))`. -/
def quadGridDivIncidence (Kx Ky : ℕ) :
    Matrix (Fin Kx × Fin Ky) ((Fin (Kx + 1) × Fin Ky) ⊕ (Fin Kx × Fin (Ky + 1))) ℝ :=
  Matrix.of fun c e ↦ match e with
    | Sum.inl (i, j) =>
        (if i = c.1.succ ∧ j = c.2 then (1 : ℝ) else 0) -
          (if i = c.1.castSucc ∧ j = c.2 then (1 : ℝ) else 0)
    | Sum.inr (i, j) =>
        (if i = c.1 ∧ j = c.2.succ then (1 : ℝ) else 0) -
          (if i = c.1 ∧ j = c.2.castSucc then (1 : ℝ) else 0)

private lemma sum_prod_ite_eq_single {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (f : α × β → ℝ) :
    (∑ p : α × β, (if p.1 = a₀ ∧ p.2 = b₀ then (1 : ℝ) else 0) * f p) = f (a₀, b₀) := by
  have h : ∀ p : α × β, (if p.1 = a₀ ∧ p.2 = b₀ then (1 : ℝ) else 0) * f p =
      if p = (a₀, b₀) then f p else 0 := fun ⟨a, b⟩ ↦ by
    by_cases ha : a = a₀ <;> by_cases hb : b = b₀ <;> simp [ha, hb]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma quadGridDivIncidence_mulVec_apply (Kx Ky : ℕ)
    (u : ((Fin (Kx + 1) × Fin Ky) ⊕ (Fin Kx × Fin (Ky + 1))) → ℝ)
    (i : Fin Kx) (j : Fin Ky) :
    (quadGridDivIncidence Kx Ky *ᵥ u) (i, j) =
      (u (Sum.inl (i.succ, j)) - u (Sum.inl (i.castSucc, j))) +
        (u (Sum.inr (i, j.succ)) - u (Sum.inr (i, j.castSucc))) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, quadGridDivIncidence, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib, sum_prod_ite_eq_single]

/-- **2D Quadrilateral Grid Discrete Inf–Sup Theorem (Section 4)**: for every `1 ≤ K_x, K_y` and
arbitrary SPD mass matrices `M1`, `M2`, `quadGridDivIncidence Kx Ky` has full row rank,
`card (Fin Kx × Fin Ky) < card (...)`, singular `matrixSx`, `reducedInfSupConst = 1`,
`numericInfSupConst = 1`, and `0 < fullHDivInfSupConst < 1` (e.g., `M1 = M2 = 1`). -/
theorem quadGridDivIncidence_infSup {Kx Ky : ℕ} (hKx : 1 ≤ Kx) (hKy : 1 ≤ Ky)
    {M1 : Matrix ((Fin (Kx + 1) × Fin Ky) ⊕ (Fin Kx × Fin (Ky + 1)))
      ((Fin (Kx + 1) × Fin Ky) ⊕ (Fin Kx × Fin (Ky + 1))) ℝ}
    {M2 : Matrix (Fin Kx × Fin Ky) (Fin Kx × Fin Ky) ℝ}
    (hM1 : M1.PosDef) (hM2 : M2.PosDef) :
    (quadGridDivIncidence Kx Ky).HasFullRowRank ∧
      Fintype.card (Fin Kx × Fin Ky) <
        Fintype.card ((Fin (Kx + 1) × Fin Ky) ⊕ (Fin Kx × Fin (Ky + 1))) ∧
      ¬ IsUnit (matrixSx (quadGridDivIncidence Kx Ky) M2) ∧
      reducedInfSupConst (quadGridDivIncidence Kx Ky) M2 M1 = 1 ∧
      numericInfSupConst (quadGridDivIncidence Kx Ky) hM2 = 1 ∧
      0 < fullHDivInfSupConst M1 (quadGridDivIncidence Kx Ky) M2 ∧
      fullHDivInfSupConst M1 (quadGridDivIncidence Kx Ky) M2 < 1 := by
  have hE_rank : (quadGridDivIncidence Kx Ky).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_def]
    intro p
    let u : ((Fin (Kx + 1) × Fin Ky) ⊕ (Fin Kx × Fin (Ky + 1))) → ℝ := fun e ↦ match e with
      | Sum.inl (k, j) =>
          ∑ t ∈ Finset.univ.filter (fun t : Fin Kx ↦ (t : ℕ) < (k : ℕ)), p (t, j)
      | Sum.inr _ => 0
    refine ⟨u, ?_⟩
    ext ⟨i, j⟩
    rw [Matrix.mulVecLin_apply, quadGridDivIncidence_mulVec_apply]
    simp only [u, sub_zero, add_zero]
    have hsub : Finset.univ.filter (fun t : Fin Kx ↦ (t : ℕ) < (i.succ : ℕ)) =
        insert i (Finset.univ.filter (fun t : Fin Kx ↦ (t : ℕ) < (i.castSucc : ℕ))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun t : Fin Kx ↦ (t : ℕ) < (i.castSucc : ℕ)) := by
      simp
    rw [hsub, Finset.sum_insert hnotmem, add_sub_cancel_right]
  have hcard : Fintype.card (Fin Kx × Fin Ky) <
      Fintype.card ((Fin (Kx + 1) × Fin Ky) ⊕ (Fin Kx × Fin (Ky + 1))) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have : Nonempty (Fin Kx × Fin Ky) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  obtain ⟨hfull_pos, hfull_lt⟩ := fullHDivInfSupConst_lt_one hE_rank hM1 hM2
  exact ⟨hE_rank, hcard,
    not_isUnit_matrixSx_of_card_lt hM2 hcard,
    reducedInfSupConst_eq_one_of_hasFullRowRank hE_rank hM2 hM1,
    numericInfSupConst_eq_one_of_hasFullRowRank hE_rank hM2,
    hfull_pos, hfull_lt⟩

end NonVacuityWitness

end Papers.arxiv_2105_10673
