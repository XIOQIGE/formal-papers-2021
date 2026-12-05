module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.DonoghueOneLC
public import Papers.arxiv_2110_15913.DonoghueTwoLCBasis

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralGap

/-!
# Donoghue $m$-Functions: Two Limit-Circle Endpoints (Theorem 3.2 and Remark 3.3)

This module formalizes the main operator-valued Donoghue $m$-function formulas of Section 3
(`\lb{s4}`, lines 840–949 of `main.tex`) under standard Lean axioms:
* **Theorem 3.2 (`\lb{t4.2}`)**:
  * Dirichlet reference formula `(846)`–`(865)` for `M_{T_{0,0}, 𝒩_i}^{Do}(z)` in terms of the
    `2 × 2` matrix `W(z)` (`slTwoLCWMat`).
  * Boundary-value and expanded representations `(3.19)`–`(3.22)` of the Krein perturbation matrix
    `W^{Kr}(z)` (`slTwoLCWKrMat`).
  * Item `(i)` (`(868)`–`(880)`): separated extensions `T_{γ,δ}` for `γ, δ ∈ (0, π)`, including
    invertibility of `K_{γ,δ}(z)` (`slTwoLCKSepMat`).
  * Item `(ii)` (`(888)`–`(900)`): coupled extensions `T_{φ,R}` for `φ ∈ [0, π)` and `R ∈ SL(2, ℝ)`
    with `R_{1,2} ≠ 0`, including invertibility of `K_{φ,R}(z)` (`slTwoLCKCoupledMat`).
  * Item `(iii)` (`(902)`–`(909)`): half-Dirichlet separated extensions `T_{γ,0}` (`γ ∈ (0, π)`),
    including `cot(γ) + ũ_2'(z, a) ≠ 0`.
  * Item `(iv)` (`(910)`–`(917)`): half-Dirichlet separated extensions `T_{0,δ}` (`δ ∈ (0, π)`),
    including `cot(δ) + ũ_1'(z, b) ≠ 0`.
  * Item `(v)` (`(918)`–`(932)`): lower-triangular coupled extensions `T_{φ,R}` (`R_{1,2} = 0`),
    including `k_{φ,R}(z) ≠ 0`.
* **Remark 3.3 (`(3.30)`)**: for `T_min ≥ ε I` (`ε > 0`), characterization of the Krein–von Neumann
  extension `T_{0, R_K}`, proof that `0 ∈ σ(T_{0, R_K})`, and explicit formula `(3.30)` for
  `K_{0, R_K}(z)` on `ρ(T_{0,0}) ∩ ρ(T_{0, R_K})`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function Matrix MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap MatrixGroups NNReal Topology

namespace Papers.arxiv_2110_15913

section TwoLimitCircleDonoghue

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma conj_mem_resolventSet_twoLC {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ A.resolventSet) : conj z ∈ A.resolventSet := by
  by_cases him : z.im = 0
  · rwa [Complex.conj_eq_iff_im.mpr him]
  · exact hA.mem_resolventSet_of_im_ne_zero (by simpa using him)

private lemma resolvent_eq_of_smul_sub_eq_twoLC {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} {z : ℂ}
    (hz : z ∈ A.resolventSet) {y : H} (w : A.domain) (hw : z • (w : H) - A w = y) :
    A.resolvent z y = (w : H) := by
  let r₀ : A.domain := ⟨A.resolvent z y, A.resolvent_mem_domain hz y⟩
  have hr₀ : A r₀ = z • (r₀ : H) - y :=
    sub_eq_zero.mp (by rw [← A.smul_sub_apply_resolvent hz y]; abel)
  have hw' : A w = z • (w : H) - y := sub_eq_zero.mp (by rw [← hw]; abel)
  have hdiff : A (r₀ - w) = z • ((r₀ - w : A.domain) : H) := by
    have hcoe : ((r₀ - w : A.domain) : H) = (r₀ : H) - (w : H) := rfl
    rw [LinearPMap.map_sub, hr₀, hw', hcoe, smul_sub]
    abel
  have hzero := A.eq_zero_of_apply_eq_smul hz (r₀ - w) hdiff
  exact sub_eq_zero.mp (congrArg Subtype.val hzero)

private lemma exists_ne_zero_mulVec_eq_zero_of_det_eq_zero (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det = 0) : ∃ α : Fin 2 → ℂ, α ≠ 0 ∧ M.mulVec α = 0 := by
  rw [Matrix.det_fin_two] at hdet
  by_cases hrow0 : M 0 0 = 0 ∧ M 0 1 = 0
  · by_cases hm10 : M 1 0 = 0
    · refine ⟨![1, 0], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2, hm10]
    · refine ⟨![-M 1 1, M 1 0], fun h0 ↦ hm10 (congrFun h0 1), ?_⟩
      ext i; fin_cases i <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      · simp [hrow0.1, hrow0.2]
      · ring
  · refine ⟨![-M 0 1, M 0 0], fun h0 ↦ hrow0 ⟨congrFun h0 1, neg_eq_zero.mp (congrFun h0 0)⟩, ?_⟩
    ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    · ring
    · linear_combination hdet

private lemma mulVec_transpose_nonsing_inv_transpose {K : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : K.det ≠ 0) (w : Fin 2 → ℂ) :
    Kᵀ.mulVec ((K⁻¹)ᵀ.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hdet), Matrix.transpose_one,
    Matrix.one_mulVec]

/-! ### 1. Matrix Definitions for Theorem 3.2 -/

/-- Pair `(u_1(z, ·), u_2(z, ·))` indexed by `Fin 2`. -/
def slTwoLCUVec (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    Fin 2 → (slMaxOp h).domain :=
  ![slTwoLCU1 h v₁ v₂ z, slTwoLCU2 h v₁ v₂ z]

/-- The `2 × 2` Dirichlet Donoghue matrix `(W_{j,k}(z))_{j,k=1}^2` from `(854)`–`(865)` of
Theorem 3.2 (`0`-indexed on `Fin 2`). -/
def slTwoLCWMat (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let c1 : ℂ := slTwoLCC1 h v₁ v₂ I
  let c2 : ℂ := slTwoLCC2 h v₁ v₂ I
  let ρ : ℂ := slTwoLCProjRatio h v₁ v₂
  let u1a := slTwoLCU1PrimeA h v₁ v₂
  let u1b := slTwoLCU1PrimeB h v₁ v₂
  let u2a := slTwoLCU2PrimeA h v₁ v₂
  let u2b := slTwoLCU2PrimeB h v₁ v₂
  !![c1 ^ 2 * (u1b z - u1b (-I)),
      c1 * c2 * (ρ * (u1b (-I) - u1b z) + u2b z + u1a (-I));
     -c1 * c2 * (ρ * (u1b z - u1b (-I)) + u2b (-I) + u1a z),
      c2 ^ 2 * ((u2b (-I) - u2b z + ρ * (u1b z - u1b (-I))) * ρ +
        u2a (-I) - u2a z + ρ * (u1a z - u1a (-I)))]

/-- The `2 × 2` Krein perturbation matrix `(W_{ℓ,k}^{Kr}(z))_{ℓ,k=1}^2` from `(3.19)`–`(3.22)` of
Theorem 3.2 (`0`-indexed on `Fin 2`). -/
def slTwoLCWKrMat (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let c1 : ℂ := slTwoLCC1 h v₁ v₂ I
  let c2 : ℂ := slTwoLCC2 h v₁ v₂ I
  let ρ : ℂ := slTwoLCProjRatio h v₁ v₂
  let u1a := slTwoLCU1PrimeA h v₁ v₂
  let u1b := slTwoLCU1PrimeB h v₁ v₂
  let u2a := slTwoLCU2PrimeA h v₁ v₂
  let u2b := slTwoLCU2PrimeB h v₁ v₂
  !![c1 * (u1b z - u1b (-I)),
      c1 * (u2b z + u1a (-I));
     -c2 * (ρ * (u1b z - u1b (-I)) + u2b (-I) + u1a z),
     -c2 * (ρ * (u2b z + u1a (-I)) + u2a z - u2a (-I))]

/-- The `2 × 2` matrix `K_{γ,δ}(z)` from `(876)`–`(880)` of Theorem 3.2 `(i)`. -/
def slTwoLCKSepMat (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (γ δ : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cot δ : ℂ) + slTwoLCU1PrimeB h v₁ v₂ z, -slTwoLCU1PrimeA h v₁ v₂ z;
     slTwoLCU2PrimeB h v₁ v₂ z, -(Real.cot γ : ℂ) - slTwoLCU2PrimeA h v₁ v₂ z]

/-- The `2 × 2` matrix `K_{φ,R}(z)` from `(897)`–`(900)` of Theorem 3.2 `(ii)`. -/
def slTwoLCKCoupledMat (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-((R 1 1 : ℂ) / (R 0 1 : ℂ)) + slTwoLCU1PrimeB h v₁ v₂ z,
      Complex.exp (-I * φ) / (R 0 1 : ℂ) - slTwoLCU1PrimeA h v₁ v₂ z;
     Complex.exp (I * φ) / (R 0 1 : ℂ) + slTwoLCU2PrimeB h v₁ v₂ z,
      -((R 0 0 : ℂ) / (R 0 1 : ℂ)) - slTwoLCU2PrimeA h v₁ v₂ z]

/-- Combined solution `u_{φ,R}(ζ, ·) = e^{-iφ} R_{2,2} u_2(ζ, ·) + u_1(ζ, ·)` from `(931)` of
Theorem 3.2 `(v)`. -/
def slTwoLCUPhiR (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) (ζ : ℂ) : (slMaxOp h).domain :=
  (Complex.exp (-I * φ) * (R 1 1 : ℂ)) • slTwoLCU2 h v₁ v₂ ζ + slTwoLCU1 h v₁ v₂ ζ

/-- Scalar denominator `k_{φ,R}(z) = -R_{2,1} R_{2,2} - e^{iφ} R_{2,2} ũ_{φ,R}'(z, a) +
ũ_{φ,R}'(z, b)` from `(927)` of Theorem 3.2 `(v)`. -/
def slTwoLCkPhiR (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) (z : ℂ) : ℂ :=
  -(R 1 0 : ℂ) * (R 1 1 : ℂ) -
    Complex.exp (I * φ) * (R 1 1 : ℂ) * bcVal2Left h v₁ (slTwoLCUPhiR h v₁ v₂ φ R z) +
    bcVal2Right h v₁ (slTwoLCUPhiR h v₁ v₂ φ R z)

/-- Boundary-value forms `(3.21)` and `(3.22)` of `W_{2,1}^{Kr}(z)` and `W_{2,2}^{Kr}(z)` in terms
of `v_2(-i, ·)`. -/
theorem slTwoLCWKrMat_one_eq_bcVal {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) (z : ℂ) :
    slTwoLCWKrMat h v₁ v₂ z 1 0 =
      bcVal1Right h v₂ (slTwoLCV2 h v₁ v₂ (-I)) * slTwoLCU1PrimeB h v₁ v₂ z -
        bcVal2Right h v₁ (slTwoLCV2 h v₁ v₂ (-I)) -
        bcVal1Left h v₂ (slTwoLCV2 h v₁ v₂ (-I)) * slTwoLCU1PrimeA h v₁ v₂ z ∧
    slTwoLCWKrMat h v₁ v₂ z 1 1 =
      bcVal1Right h v₂ (slTwoLCV2 h v₁ v₂ (-I)) * slTwoLCU2PrimeB h v₁ v₂ z -
        bcVal1Left h v₂ (slTwoLCV2 h v₁ v₂ (-I)) * slTwoLCU2PrimeA h v₁ v₂ z +
        bcVal2Left h v₁ (slTwoLCV2 h v₁ v₂ (-I)) := by
  have hmI : (-I : ℂ) ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  obtain ⟨h1Lm, h1Rm⟩ := bcVal_slTwoLCU1 hv.1 hmI
  obtain ⟨h2Lm, h2Rm⟩ := bcVal_slTwoLCU2 hv.1 hmI
  have hc2_eq := (norm_and_c_identities_slTwoLC hv).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [slTwoLCWKrMat, slTwoLCV2_def, slTwoLCOrthU2_def, hc2_eq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    bcVal1Left_smul, bcVal1Left_sub, bcVal1Right_smul, bcVal1Right_sub,
    bcVal2Left_smul, bcVal2Left_sub, bcVal2Right_smul, bcVal2Right_sub,
    h1Lm, h1Rm, h2Lm, h2Rm, ← slTwoLCU1PrimeA_def, ← slTwoLCU1PrimeB_def,
    ← slTwoLCU2PrimeA_def, ← slTwoLCU2PrimeB_def]
  exact ⟨by ring, by ring⟩

/-! ### 2. Inner-Product Identities and Dirichlet Donoghue Formula `(846)`–`(865)` -/

private lemma slTwoLCWMat_eq_from_WKrMat (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) (j : Fin 2) :
    slTwoLCWMat h v₁ v₂ z j 0 =
      ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) * slTwoLCWKrMat h v₁ v₂ z j 0 ∧
    slTwoLCWMat h v₁ v₂ z j 1 =
      ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) *
        (slTwoLCWKrMat h v₁ v₂ z j 1 -
          ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * slTwoLCWKrMat h v₁ v₂ z j 0) := by
  fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, slTwoLCWMat, slTwoLCWKrMat, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    exact ⟨by ring, by ring⟩

private lemma mul_inner_basisPlus_UVec_eq_neg_WKrMat {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) (ℓ k : Fin 2) :
    (z + I) * ⟪(slTwoLCBasisPlus hv ℓ : SLHilbert a b r),
        (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r)⟫_ℂ =
      -slTwoLCWKrMat h v₁ v₂ z ℓ k := by
  have hI : I ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  obtain ⟨g11, g12, g21, g22⟩ := mul_inner_slTwoLC_eq hv hI hz
  simp only [Complex.conj_I, sub_neg_eq_add] at g11 g12 g21 g22
  fin_cases ℓ <;> fin_cases k
  · simp only [Fin.isValue, Fin.zero_eta, coe_slTwoLCBasisPlus_zero, slTwoLCUVec, slTwoLCV1_def,
      slTwoLCWKrMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, SetLike.val_smul, inner_smul_left, Complex.conj_ofReal]
    linear_combination ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) * g11
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, coe_slTwoLCBasisPlus_zero, slTwoLCUVec,
      slTwoLCV1_def, slTwoLCWKrMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.val_smul, inner_smul_left,
      Complex.conj_ofReal]
    linear_combination ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) * g12
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, coe_slTwoLCBasisPlus_one, slTwoLCUVec,
      slTwoLCV2_def, slTwoLCOrthU2_def, slTwoLCWKrMat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.val_smul,
      AddSubgroupClass.coe_sub, inner_smul_left, inner_sub_left, Complex.conj_ofReal]
    linear_combination ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) *
      (g21 - ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * g11)
  · simp only [Fin.isValue, Fin.mk_one, coe_slTwoLCBasisPlus_one, slTwoLCUVec,
      slTwoLCV2_def, slTwoLCOrthU2_def, slTwoLCWKrMat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.val_smul, AddSubgroupClass.coe_sub,
      inner_smul_left, inner_sub_left, Complex.conj_ofReal]
    linear_combination ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) *
      (g22 - ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * g12)

private lemma resolvent_slSepExt_zero_apply_UVec_I {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) (hzI : z ≠ I) (k : Fin 2) :
    (slSepExt h v₁ v₂ 0 0).resolvent z (slTwoLCUVec h v₁ v₂ I k : SLHilbert a b r) =
      (z - I)⁻¹ • ((slTwoLCUVec h v₁ v₂ I k : SLHilbert a b r) -
        (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r)) := by
  let T₀ := slSepExt h v₁ v₂ 0 0
  have hI : I ∈ T₀.resolventSet :=
    (isSelfAdjoint_slSepExt hv 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  have hsub_ne : z - I ≠ 0 := sub_ne_zero.mpr hzI
  fin_cases k
  · let uI := slTwoLCU1 h v₁ v₂ I
    let uz := slTwoLCU1 h v₁ v₂ z
    let w : (slMaxOp h).domain := (z - I)⁻¹ • (uI - uz)
    have hw_dom : (w : SLHilbert a b r) ∈ T₀.domain :=
      (mem_slSepExt_zero_domain_of_mem h v₁ v₂ w).mpr <| by
        rw [bcVal1Left_smul, bcVal1Left_sub, (bcVal_slTwoLCU1 hv hI).1, (bcVal_slTwoLCU1 hv hz).1,
          bcVal1Right_smul, bcVal1Right_sub, (bcVal_slTwoLCU1 hv hI).2, (bcVal_slTwoLCU1 hv hz).2]
        exact ⟨by ring, by ring⟩
    refine resolvent_eq_of_smul_sub_eq_twoLC hz ⟨w.1, hw_dom⟩ ?_
    rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨w.1, hw_dom⟩]
    change z • ((z - I)⁻¹ • ((uI : SLHilbert a b r) - (uz : SLHilbert a b r))) -
      slMaxOp h ((z - I)⁻¹ • (uI - uz)) = (uI : SLHilbert a b r)
    rw [LinearPMap.map_smul, LinearPMap.map_sub, slMaxOp_slTwoLCU1 hv hI, slMaxOp_slTwoLCU1 hv hz]
    have hcomb : z • ((z - I)⁻¹ • ((uI : SLHilbert a b r) - (uz : SLHilbert a b r))) -
        (z - I)⁻¹ • (I • (uI : SLHilbert a b r) - z • (uz : SLHilbert a b r)) =
        ((z - I) * (z - I)⁻¹) • (uI : SLHilbert a b r) := by module
    rw [hcomb, mul_inv_cancel₀ hsub_ne, one_smul]
  · let uI := slTwoLCU2 h v₁ v₂ I
    let uz := slTwoLCU2 h v₁ v₂ z
    let w : (slMaxOp h).domain := (z - I)⁻¹ • (uI - uz)
    have hw_dom : (w : SLHilbert a b r) ∈ T₀.domain :=
      (mem_slSepExt_zero_domain_of_mem h v₁ v₂ w).mpr <| by
        rw [bcVal1Left_smul, bcVal1Left_sub, (bcVal_slTwoLCU2 hv hI).1, (bcVal_slTwoLCU2 hv hz).1,
          bcVal1Right_smul, bcVal1Right_sub, (bcVal_slTwoLCU2 hv hI).2, (bcVal_slTwoLCU2 hv hz).2]
        exact ⟨by ring, by ring⟩
    refine resolvent_eq_of_smul_sub_eq_twoLC hz ⟨w.1, hw_dom⟩ ?_
    rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨w.1, hw_dom⟩]
    change z • ((z - I)⁻¹ • ((uI : SLHilbert a b r) - (uz : SLHilbert a b r))) -
      slMaxOp h ((z - I)⁻¹ • (uI - uz)) = (uI : SLHilbert a b r)
    rw [LinearPMap.map_smul, LinearPMap.map_sub, slMaxOp_slTwoLCU2 hv hI, slMaxOp_slTwoLCU2 hv hz]
    have hcomb : z • ((z - I)⁻¹ • ((uI : SLHilbert a b r) - (uz : SLHilbert a b r))) -
        (z - I)⁻¹ • (I • (uI : SLHilbert a b r) - z • (uz : SLHilbert a b r)) =
        ((z - I) * (z - I)⁻¹) • (uI : SLHilbert a b r) := by module
    rw [hcomb, mul_inv_cancel₀ hsub_ne, one_smul]

/-- **Theorem 3.2 (`\lb{t4.2}`, evaluations at `±i`)**: for all separated and coupled extensions,
`M_{T, 𝒩_i}^{Do}(±i) = ±i I_{𝒩_i}`. -/
theorem donoghueMDeficiency_twoLC_I_and_neg_I (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (γ δ φ : ℝ) (R : SL(2, ℝ)) :
    donoghueMDeficiency (slSepExt h v₁ v₂ γ δ) (slMinOp h) (dense_slMinOp_domain h) I =
      I • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus ∧
    donoghueMDeficiency (slSepExt h v₁ v₂ γ δ) (slMinOp h) (dense_slMinOp_domain h) (-I) =
      (-I) • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus ∧
    donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h) (dense_slMinOp_domain h) I =
      I • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus ∧
    donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h) (dense_slMinOp_domain h) (-I) =
      (-I) • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  exact ⟨donoghueM_I _ _, donoghueM_neg_I _ _, donoghueM_I _ _, donoghueM_neg_I _ _⟩

/-- **Theorem 3.2 (`\lb{t4.2}`, Dirichlet reference formula `(847)`–`(865)`)**: for every
`z ∈ ℂ \ ℝ`, `M_{T_{0,0}, 𝒩_i}^{Do}(z)` satisfies both `(847)` and `(848)` in terms of the
orthonormal basis `{v_1(i, ·), v_2(i, ·)}` and `slTwoLCWMat`. -/
theorem donoghueMDeficiency_slSepExt_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z =
      -∑ j : Fin 2, ∑ k : Fin 2,
        ((if j = k then I else 0) + slTwoLCWMat h v₁ v₂ z j k) •
          slDeficiencyRankOne h (slTwoLCBasisPlus hv k : SLHilbert a b r)
            (slTwoLCBasisPlus hv j) ∧
    donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z =
      (-I) • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus -
        ∑ j : Fin 2, ∑ k : Fin 2,
          slTwoLCWMat h v₁ v₂ z j k •
            slDeficiencyRankOne h (slTwoLCBasisPlus hv k : SLHilbert a b r)
              (slTwoLCBasisPlus hv j) := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  obtain ⟨horth, hparseval, _, _⟩ := orthonormal_and_parseval_slTwoLCBasis hv
  have horth_ite := orthonormal_iff_ite.mp horth
  have hz_res : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero hz
  have hI_res : I ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  have hmat_entry (j k : Fin 2) :
      ⟪slTwoLCBasisPlus hv j,
        donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z
          (slTwoLCBasisPlus hv k)⟫_ℂ =
        -(if j = k then I else 0) - slTwoLCWMat h v₁ v₂ z j k := by
    rw [show (if j = k then I else (0 : ℂ)) = I * (if j = k then 1 else 0) by split_ifs <;> ring]
    by_cases hzI : z = I
    · subst hzI
      rw [(donoghueMDeficiency_twoLC_I_and_neg_I h v₁ v₂ 0 0 0 1).1, _root_.smul_apply,
        ContinuousLinearMap.id_apply, inner_smul_right, horth_ite j k]
      have hw0 := mul_inner_basisPlus_UVec_eq_neg_WKrMat hv hI_res j 0
      have hw1 := mul_inner_basisPlus_UVec_eq_neg_WKrMat hv hI_res j 1
      obtain ⟨hW0, hW1⟩ := slTwoLCWMat_eq_from_WKrMat h v₁ v₂ I j
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at *
      · rw [hW0]
        have hcoe : (slTwoLCBasisPlus hv 0 : SLHilbert a b r) =
            ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) • (slTwoLCUVec h v₁ v₂ I 0 : SLHilbert a b r) := rfl
        have hij := horth_ite j 0
        rw [Submodule.coe_inner, hcoe, inner_smul_right] at hij
        linear_combination ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) * hw0 - (I + I) * hij
      · rw [hW1]
        have hcoe : (slTwoLCBasisPlus hv 1 : SLHilbert a b r) =
            ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) •
              ((slTwoLCUVec h v₁ v₂ I 1 : SLHilbert a b r) -
                ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) •
                  (slTwoLCUVec h v₁ v₂ I 0 : SLHilbert a b r)) := rfl
        have hij := horth_ite j 1
        rw [Submodule.coe_inner, hcoe, inner_smul_right, inner_sub_right, inner_smul_right] at hij
        linear_combination ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) *
          (hw1 - ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * hw0) - (I + I) * hij
    · have hz_fac : (z ^ 2 + 1) * (z - I)⁻¹ = z + I := by
        have h1 : z ^ 2 + 1 = (z + I) * (z - I) := by linear_combination Complex.I_sq
        rw [h1, mul_inv_cancel_right₀ (sub_ne_zero.mpr hzI)]
      rw [donoghueMDeficiency_def, inner_donoghueM_apply]
      have hw0 := mul_inner_basisPlus_UVec_eq_neg_WKrMat hv hz_res j 0
      have hw1 := mul_inner_basisPlus_UVec_eq_neg_WKrMat hv hz_res j 1
      obtain ⟨hW0, hW1⟩ := slTwoLCWMat_eq_from_WKrMat h v₁ v₂ z j
      have hij := horth_ite j k
      rw [Submodule.coe_inner] at hij
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at *
      · have hcoe : (slTwoLCBasisPlus hv 0 : SLHilbert a b r) =
            ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) • (slTwoLCUVec h v₁ v₂ I 0 : SLHilbert a b r) := rfl
        have hres : (slSepExt h v₁ v₂ 0 0).resolvent z (slTwoLCBasisPlus hv 0 : SLHilbert a b r) =
            (z - I)⁻¹ • ((slTwoLCBasisPlus hv 0 : SLHilbert a b r) -
              ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) • (slTwoLCUVec h v₁ v₂ z 0 : SLHilbert a b r)) := by
          nth_rw 1 [hcoe]
          rw [map_smul, resolvent_slSepExt_zero_apply_UVec_I hv.1 hz_res hzI 0,
            smul_comm _ (z - I)⁻¹, smul_sub, ← hcoe]
        rw [hres, hW0, hij, inner_smul_right, inner_sub_right, hij, inner_smul_right]
        linear_combination -((if j = 0 then (1 : ℂ) else 0) -
          ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) *
            ⟪(slTwoLCBasisPlus hv j : SLHilbert a b r),
              (slTwoLCUVec h v₁ v₂ z 0 : SLHilbert a b r)⟫_ℂ) * hz_fac +
          ((slTwoLCC1 h v₁ v₂ I : ℝ) : ℂ) * hw0
      · have hcoe : (slTwoLCBasisPlus hv 1 : SLHilbert a b r) =
            ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) •
              ((slTwoLCUVec h v₁ v₂ I 1 : SLHilbert a b r) -
                ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) •
                  (slTwoLCUVec h v₁ v₂ I 0 : SLHilbert a b r)) := rfl
        have hres : (slSepExt h v₁ v₂ 0 0).resolvent z (slTwoLCBasisPlus hv 1 : SLHilbert a b r) =
            (z - I)⁻¹ • ((slTwoLCBasisPlus hv 1 : SLHilbert a b r) -
              ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) •
                ((slTwoLCUVec h v₁ v₂ z 1 : SLHilbert a b r) -
                  ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) •
                    (slTwoLCUVec h v₁ v₂ z 0 : SLHilbert a b r))) := by
          nth_rw 1 [hcoe]
          rw [map_smul, map_sub, map_smul,
            resolvent_slSepExt_zero_apply_UVec_I hv.1 hz_res hzI 1,
            resolvent_slSepExt_zero_apply_UVec_I hv.1 hz_res hzI 0, hcoe]
          module
        rw [hres, hW1, hij, inner_smul_right, inner_sub_right, hij, inner_smul_right,
          inner_sub_right, inner_smul_right]
        linear_combination -((if j = 1 then (1 : ℂ) else 0) -
          ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) *
            (⟪(slTwoLCBasisPlus hv j : SLHilbert a b r),
                (slTwoLCUVec h v₁ v₂ z 1 : SLHilbert a b r)⟫_ℂ -
              ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) *
                ⟪(slTwoLCBasisPlus hv j : SLHilbert a b r),
                  (slTwoLCUVec h v₁ v₂ z 0 : SLHilbert a b r)⟫_ℂ)) * hz_fac +
          ((slTwoLCC2 h v₁ v₂ I : ℝ) : ℂ) *
            (hw1 - ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * hw0)
  have hsecond : donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z =
      (-I) • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus -
        ∑ j : Fin 2, ∑ k : Fin 2,
          slTwoLCWMat h v₁ v₂ z j k •
            slDeficiencyRankOne h (slTwoLCBasisPlus hv k : SLHilbert a b r)
              (slTwoLCBasisPlus hv j) := by
    refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    rw [hparseval ξ, hparseval η]
    simp only [Fin.sum_univ_two, map_add, map_smul, _root_.sub_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, slDeficiencyRankOne_apply,
      inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      ← Submodule.coe_inner, hmat_entry, horth_ite,
      Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    ring
  refine ⟨hsecond.trans ?_, hsecond⟩
  refine ContinuousLinearMap.ext fun η ↦ ?_
  have hid_η : ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus η =
      ∑ j : Fin 2, ⟪slTwoLCBasisPlus hv j, η⟫_ℂ • slTwoLCBasisPlus hv j := hparseval η
  simp only [Fin.sum_univ_two, _root_.sub_apply, _root_.neg_apply,
    _root_.add_apply, _root_.smul_apply, hid_η, slDeficiencyRankOne_apply,
    ← Submodule.coe_inner, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, zero_add]
  module

/-! ### 3. Master Krein Resolvent-to-Donoghue Bridge and Dirichlet Boundary Derivatives -/

private lemma bcVal2_resolvent_slSepExt_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) (y : SLHilbert a b r) :
    let r₀ : (slMaxOp h).domain :=
      ⟨(slSepExt h v₁ v₂ 0 0).resolvent z y,
        slSepExt_domain_le h v₁ v₂ 0 0 ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz y)⟩
    bcVal1Left h v₂ r₀ = 0 ∧ bcVal1Right h v₂ r₀ = 0 ∧
      bcVal2Right h v₁ r₀ = ⟪(slTwoLCU1 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ ∧
      bcVal2Left h v₁ r₀ = -⟪(slTwoLCU2 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ := by
  intro r₀
  let T₀ := slSepExt h v₁ v₂ 0 0
  have hcz : conj z ∈ T₀.resolventSet :=
    conj_mem_resolventSet_twoLC (isSelfAdjoint_slSepExt hv.1 0 0) hz
  let r₀_dom : T₀.domain := ⟨T₀.resolvent z y, T₀.resolvent_mem_domain hz y⟩
  obtain ⟨hrL, hrR⟩ := (mem_slSepExt_zero_domain_of_mem h v₁ v₂ r₀).mp r₀_dom.2
  have hr_op : slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y := by
    have h1 := T₀.smul_sub_apply_resolvent hz y
    rw [slSepExt_apply_eq h v₁ v₂ 0 0 r₀_dom] at h1
    exact sub_eq_zero.mp (by rw [← h1]; abel)
  obtain ⟨h1L_cz, h1R_cz⟩ := bcVal_slTwoLCU1 hv.1 hcz
  obtain ⟨h2L_cz, h2R_cz⟩ := bcVal_slTwoLCU2 hv.1 hcz
  have hgr1 := slMaxOp_green_formula h (slTwoLCU1 h v₁ v₂ (conj z)) r₀
  rw [slMaxOp_slTwoLCU1 hv.1 hcz, hr_op, inner_smul_left, Complex.conj_conj,
    inner_sub_right, inner_smul_right, wronskianConjRight_eq_bcVal hv.1,
    wronskianConjLeft_eq_bcVal hv.1, h1L_cz, h1R_cz, hrL, hrR] at hgr1
  simp only [map_zero, map_one, zero_mul, mul_zero, one_mul, sub_zero, sub_self] at hgr1
  have hgr2 := slMaxOp_green_formula h (slTwoLCU2 h v₁ v₂ (conj z)) r₀
  rw [slMaxOp_slTwoLCU2 hv.1 hcz, hr_op, inner_smul_left, Complex.conj_conj,
    inner_sub_right, inner_smul_right, wronskianConjRight_eq_bcVal hv.1,
    wronskianConjLeft_eq_bcVal hv.1, h2L_cz, h2R_cz, hrL, hrR] at hgr2
  simp only [map_zero, map_one, zero_mul, mul_zero, one_mul, sub_zero, sub_self, zero_sub] at hgr2
  exact ⟨hrL, hrR, by linear_combination -hgr1, by linear_combination hgr2⟩

private lemma donoghueMDeficiency_eq_of_resolvent_sub {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂)
    {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r} {z : ℂ}
    (hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) {α : Fin 2 → SLHilbert a b r → ℂ}
    (hres : ∀ y : SLHilbert a b r, T.resolvent z y =
      (slSepExt h v₁ v₂ 0 0).resolvent z y -
        ∑ k : Fin 2, α k y • (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r))
    (ξ η : (slMinOp h).deficiencyPlus) :
    let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
      completeSpace_deficiencyPlus (dense_slMinOp_domain h)
    ⟪ξ, donoghueMDeficiency T (slMinOp h) (dense_slMinOp_domain h) z η⟫_ℂ =
      ⟪ξ, donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z η⟫_ℂ +
        (I - z) * ∑ k : Fin 2, ∑ ℓ : Fin 2,
          α k (η : SLHilbert a b r) * slTwoLCWKrMat h v₁ v₂ z ℓ k *
            ⟪ξ, slTwoLCBasisPlus hv ℓ⟫_ℂ := by
  intro _
  obtain ⟨_, hparseval, _, _⟩ := orthonormal_and_parseval_slTwoLCBasis hv
  have hz_fac : z ^ 2 + 1 = (z - I) * (z + I) := by linear_combination Complex.I_sq
  rw [donoghueMDeficiency_def, donoghueMDeficiency_def, inner_donoghueM_apply,
    inner_donoghueM_apply, hres (η : SLHilbert a b r), inner_sub_right]
  have hproj (k : Fin 2) : (z + I) *
      ⟪(ξ : SLHilbert a b r), (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r)⟫_ℂ =
      -∑ ℓ : Fin 2, slTwoLCWKrMat h v₁ v₂ z ℓ k * ⟪ξ, slTwoLCBasisPlus hv ℓ⟫_ℂ := by
    have hξ := hparseval ξ
    have hw0 := mul_inner_basisPlus_UVec_eq_neg_WKrMat hv hz₀ 0 k
    have hw1 := mul_inner_basisPlus_UVec_eq_neg_WKrMat hv hz₀ 1 k
    have hcoe_ξ : (ξ : SLHilbert a b r) =
        ⟪slTwoLCBasisPlus hv 0, ξ⟫_ℂ • (slTwoLCBasisPlus hv 0 : SLHilbert a b r) +
          ⟪slTwoLCBasisPlus hv 1, ξ⟫_ℂ • (slTwoLCBasisPlus hv 1 : SLHilbert a b r) := by
      nth_rw 1 [hξ]; rw [Fin.sum_univ_two]; rfl
    have hc0 : conj ⟪slTwoLCBasisPlus hv 0, ξ⟫_ℂ = ⟪ξ, slTwoLCBasisPlus hv 0⟫_ℂ :=
      inner_conj_symm _ _
    have hc1 : conj ⟪slTwoLCBasisPlus hv 1, ξ⟫_ℂ = ⟪ξ, slTwoLCBasisPlus hv 1⟫_ℂ :=
      inner_conj_symm _ _
    rw [hcoe_ξ, inner_add_left, inner_smul_left, inner_smul_left, hc0, hc1, Fin.sum_univ_two]
    linear_combination ⟪ξ, slTwoLCBasisPlus hv 0⟫_ℂ * hw0 + ⟪ξ, slTwoLCBasisPlus hv 1⟫_ℂ * hw1
  have hp0 := hproj 0
  have hp1 := hproj 1
  simp only [Fin.sum_univ_two, inner_add_right, inner_smul_right] at hp0 hp1 ⊢
  linear_combination
    (α 0 (η : SLHilbert a b r) *
        ⟪(ξ : SLHilbert a b r), (slTwoLCUVec h v₁ v₂ z 0 : SLHilbert a b r)⟫_ℂ +
      α 1 (η : SLHilbert a b r) *
        ⟪(ξ : SLHilbert a b r), (slTwoLCUVec h v₁ v₂ z 1 : SLHilbert a b r)⟫_ℂ) * hz_fac +
    (z - I) * (α 0 (η : SLHilbert a b r) * hp0 + α 1 (η : SLHilbert a b r) * hp1)

/-! ### 4. Theorem 3.2 Items `(i)`–`(v)` -/

private lemma sepExt_bc_iff_mulVec_KSepMat_transpose {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) {γ δ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 Real.pi) (hδ : δ ∈ Set.Ioo 0 Real.pi) {z : ℂ}
    (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) (r₀ : (slMaxOp h).domain)
    (hrL : bcVal1Left h v₂ r₀ = 0) (hrR : bcVal1Right h v₂ r₀ = 0) (β₀ β₁ : ℂ) :
    ((r₀ + β₀ • slTwoLCU1 h v₁ v₂ z + β₁ • slTwoLCU2 h v₁ v₂ z : (slMaxOp h).domain) :
        SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ δ).domain ↔
      (slTwoLCKSepMat h v₁ v₂ γ δ z)ᵀ.mulVec ![β₀, β₁] =
        ![-bcVal2Right h v₁ r₀, bcVal2Left h v₁ r₀] := by
  have hsinγ : (Real.sin γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).ne'
  have hsinδ : (Real.sin δ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'
  have hcosγ : (Real.cos γ : ℂ) = (Real.sin γ : ℂ) * (Real.cot γ : ℂ) := by
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, mul_div_cancel₀ _ hsinγ]
  have hcosδ : (Real.cos δ : ℂ) = (Real.sin δ : ℂ) * (Real.cot δ : ℂ) := by
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, mul_div_cancel₀ _ hsinδ]
  obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv hz
  obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv hz
  rw [mem_slSepExt_domain_of_mem]
  simp only [bcVal1Left_add, bcVal1Left_smul, bcVal2Left_add, bcVal2Left_smul,
    bcVal1Right_add, bcVal1Right_smul, bcVal2Right_add, bcVal2Right_smul,
    hrL, hrR, h1L, h1R, h2L, h2R, ← slTwoLCU1PrimeA_def, ← slTwoLCU1PrimeB_def,
    ← slTwoLCU2PrimeA_def, ← slTwoLCU2PrimeB_def, hcosγ, hcosδ,
    funext_iff, Fin.forall_fin_two, slTwoLCKSepMat, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : (Real.sin γ : ℂ) *
        (bcVal2Left h v₁ r₀ - (-slTwoLCU1PrimeA h v₁ v₂ z * β₀ +
          (-(Real.cot γ : ℂ) - slTwoLCU2PrimeA h v₁ v₂ z) * β₁)) = 0 := by
      linear_combination ha
    have hb' : (Real.sin δ : ℂ) *
        (((Real.cot δ : ℂ) + slTwoLCU1PrimeB h v₁ v₂ z) * β₀ +
          slTwoLCU2PrimeB h v₁ v₂ z * β₁ + bcVal2Right h v₁ r₀) = 0 := by
      linear_combination hb
    exact ⟨eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hb').resolve_left hsinδ),
      (sub_eq_zero.mp ((mul_eq_zero.mp ha').resolve_left hsinγ)).symm⟩
  · rintro ⟨hb, ha⟩
    exact ⟨by linear_combination -(Real.sin γ : ℂ) * ha,
      by linear_combination (Real.sin δ : ℂ) * hb⟩

/-- Invertibility of `K_{γ,δ}(z)` (`slTwoLCKSepMat`) for `γ, δ ∈ (0, π)` and
`z ∈ ρ(T_{0,0}) ∩ ρ(T_{γ,δ})` (in particular for all `z ∈ ℂ \ ℝ`). -/
theorem isUnit_slTwoLCKSepMat {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {γ δ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi)
    (hδ : δ ∈ Set.Ioo 0 Real.pi) {z : ℂ} (hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (hz : z ∈ (slSepExt h v₁ v₂ γ δ).resolventSet) :
    IsUnit (slTwoLCKSepMat h v₁ v₂ γ δ z) ∧ (slTwoLCKSepMat h v₁ v₂ γ δ z).det ≠ 0 := by
  have hdet_ne : (slTwoLCKSepMat h v₁ v₂ γ δ z).det ≠ 0 := by
    intro hdet0
    have hdetT : (slTwoLCKSepMat h v₁ v₂ γ δ z)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨α, hα_ne, hmul0⟩ := exists_ne_zero_mulVec_eq_zero_of_det_eq_zero _ hdetT
    let w : (slMaxOp h).domain := (0 : (slMaxOp h).domain) +
      α 0 • slTwoLCU1 h v₁ v₂ z + α 1 • slTwoLCU2 h v₁ v₂ z
    have hw_dom : (w : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ δ).domain := by
      refine (sepExt_bc_iff_mulVec_KSepMat_transpose hv hγ hδ hz₀ 0
        (bcVal1Left_zero h v₂) (bcVal1Right_zero h v₂) (α 0) (α 1)).mpr ?_
      have hα_eta : ![α 0, α 1] = α := by ext i; fin_cases i <;> rfl
      rw [hα_eta, hmul0, bcVal2Right_zero, bcVal2Left_zero, neg_zero]
      ext i; fin_cases i <;> rfl
    have hw_op : slSepExt h v₁ v₂ γ δ ⟨w.1, hw_dom⟩ = z • (w : SLHilbert a b r) := by
      rw [slSepExt_apply_eq h v₁ v₂ γ δ ⟨w.1, hw_dom⟩]
      change slMaxOp h ((0 : (slMaxOp h).domain) + α 0 • slTwoLCU1 h v₁ v₂ z +
        α 1 • slTwoLCU2 h v₁ v₂ z) =
        z • ((0 : SLHilbert a b r) + α 0 • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
          α 1 • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r))
      rw [zero_add, zero_add, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul,
        slMaxOp_slTwoLCU1 hv hz₀, slMaxOp_slTwoLCU2 hv hz₀, smul_add,
        smul_comm z (α 0), smul_comm z (α 1)]
    have hw0_val : (w : SLHilbert a b r) = 0 :=
      congrArg Subtype.val ((slSepExt h v₁ v₂ γ δ).eq_zero_of_apply_eq_smul hz ⟨w.1, hw_dom⟩ hw_op)
    have hw0 : w = 0 := Subtype.ext hw0_val
    obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv hz₀
    obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv hz₀
    have hα0 : α 0 = 0 := by
      have hR := congrArg (bcVal1Right h v₂) hw0
      simpa [w, h1R, h2R] using hR
    have hα1 : α 1 = 0 := by
      have hL := congrArg (bcVal1Left h v₂) hw0
      simpa [w, h1L, h2L] using hL
    exact hα_ne (by ext i; fin_cases i <;> simp [hα0, hα1])
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne), hdet_ne⟩

private lemma slMaxOp_resolvent_slSepExt_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} {z : ℂ} (hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (y : SLHilbert a b r) :
    let r₀ : (slMaxOp h).domain :=
      ⟨(slSepExt h v₁ v₂ 0 0).resolvent z y,
        slSepExt_domain_le h v₁ v₂ 0 0 ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz₀ y)⟩
    slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y := by
  intro r₀
  have h1 := (slSepExt h v₁ v₂ 0 0).smul_sub_apply_resolvent hz₀ y
  rw [slSepExt_apply_eq h v₁ v₂ 0 0
    ⟨_, (slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz₀ y⟩] at h1
  exact sub_eq_zero.mp (by rw [← h1]; abel)

/-- **Theorem 3.2 `(i)` (`(868)`–`(880)`)**: Donoghue $m$-function formula for `T_{γ,δ}` with
`γ, δ ∈ (0, π)` and `z ∈ ℂ \ ℝ`. -/
theorem donoghueMDeficiency_slSepExt {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) {γ δ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 Real.pi) (hδ : δ ∈ Set.Ioo 0 Real.pi) {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slSepExt h v₁ v₂ γ δ) (slMinOp h) (dense_slMinOp_domain h) z =
      donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z +
        (I - z) • ∑ j : Fin 2, ∑ k : Fin 2, ∑ ℓ : Fin 2,
          ((slTwoLCKSepMat h v₁ v₂ γ δ z)⁻¹ j k * slTwoLCWKrMat h v₁ v₂ z ℓ k) •
            slDeficiencyRankOne h (slTwoLCUVec h v₁ v₂ (conj z) j : SLHilbert a b r)
              (slTwoLCBasisPlus hv ℓ) := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  have hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero hz
  have hz_gd : z ∈ (slSepExt h v₁ v₂ γ δ).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 γ δ).mem_resolventSet_of_im_ne_zero hz
  have hdet_ne := (isUnit_slTwoLCKSepMat hv.1 hγ hδ hz₀ hz_gd).2
  let K := slTwoLCKSepMat h v₁ v₂ γ δ z
  let α (k : Fin 2) (y : SLHilbert a b r) : ℂ :=
    ∑ j : Fin 2, K⁻¹ j k * ⟪(slTwoLCUVec h v₁ v₂ (conj z) j : SLHilbert a b r), y⟫_ℂ
  have hres (y : SLHilbert a b r) : (slSepExt h v₁ v₂ γ δ).resolvent z y =
      (slSepExt h v₁ v₂ 0 0).resolvent z y -
        ∑ k : Fin 2, α k y • (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r) := by
    obtain ⟨hrL, hrR, hr2R, hr2L⟩ := bcVal2_resolvent_slSepExt_zero hv hz₀ y
    let r₀ : (slMaxOp h).domain :=
      ⟨(slSepExt h v₁ v₂ 0 0).resolvent z y,
        slSepExt_domain_le h v₁ v₂ 0 0 ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz₀ y)⟩
    let w : (slMaxOp h).domain := r₀ + (-α 0 y) • slTwoLCU1 h v₁ v₂ z +
      (-α 1 y) • slTwoLCU2 h v₁ v₂ z
    have hmul : Kᵀ.mulVec ![-α 0 y, -α 1 y] = ![-bcVal2Right h v₁ r₀, bcVal2Left h v₁ r₀] := by
      have hv_eq : ![-α 0 y, -α 1 y] = (K⁻¹)ᵀ.mulVec
          ![-⟪(slTwoLCU1 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ,
            -⟪(slTwoLCU2 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ] := by
        ext k; fin_cases k <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, α, slTwoLCUVec, Matrix.mulVec,
            Matrix.transpose_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> ring
      rw [hv_eq, mulVec_transpose_nonsing_inv_transpose hdet_ne, hr2R, hr2L]
    have hw_dom : (w : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ δ).domain :=
      (sepExt_bc_iff_mulVec_KSepMat_transpose hv.1 hγ hδ hz₀ r₀ hrL hrR (-α 0 y) (-α 1 y)).mpr hmul
    have hr₀_op : slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y :=
      slMaxOp_resolvent_slSepExt_zero hz₀ y
    have hval : (slSepExt h v₁ v₂ γ δ).resolvent z y = (w : SLHilbert a b r) := by
      refine resolvent_eq_of_smul_sub_eq_twoLC hz_gd ⟨w.1, hw_dom⟩ ?_
      rw [slSepExt_apply_eq h v₁ v₂ γ δ ⟨w.1, hw_dom⟩]
      change z • ((r₀ : SLHilbert a b r) + (-α 0 y) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
          (-α 1 y) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)) -
        slMaxOp h (r₀ + (-α 0 y) • slTwoLCU1 h v₁ v₂ z + (-α 1 y) • slTwoLCU2 h v₁ v₂ z) = y
      rw [LinearPMap.map_add, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul,
        hr₀_op, slMaxOp_slTwoLCU1 hv.1 hz₀, slMaxOp_slTwoLCU2 hv.1 hz₀, smul_add, smul_add,
        smul_comm z (-α 0 y), smul_comm z (-α 1 y)]
      abel
    rw [hval, Fin.sum_univ_two]
    change (r₀ : SLHilbert a b r) + (-α 0 y) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
        (-α 1 y) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) =
      (r₀ : SLHilbert a b r) - (α 0 y • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
        α 1 y • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r))
    module
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [donoghueMDeficiency_eq_of_resolvent_sub hv hz₀ hres ξ η]
  simp only [Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply, inner_add_right,
    inner_smul_right, slDeficiencyRankOne_apply, α, K]
  ring

private lemma coupledExt_bc_iff_mulVec_KCoupledMat_transpose {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) {φ : ℝ} {R : SL(2, ℝ)}
    (hR01 : R 0 1 ≠ 0) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (r₀ : (slMaxOp h).domain) (hrL : bcVal1Left h v₂ r₀ = 0) (hrR : bcVal1Right h v₂ r₀ = 0)
    (β₀ β₁ : ℂ) :
    ((r₀ + β₀ • slTwoLCU1 h v₁ v₂ z + β₁ • slTwoLCU2 h v₁ v₂ z : (slMaxOp h).domain) :
        SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ R).domain ↔
      (slTwoLCKCoupledMat h v₁ v₂ φ R z)ᵀ.mulVec ![β₀, β₁] =
        ![-bcVal2Right h v₁ r₀, bcVal2Left h v₁ r₀] := by
  have hR01_c : (R 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR01
  have hdetR : (R 0 0 : ℂ) * (R 1 1 : ℂ) - (R 0 1 : ℂ) * (R 1 0 : ℂ) = 1 := by
    have hd : (R : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := R.det_coe
    rw [Matrix.det_fin_two] at hd; exact_mod_cast hd
  have hexp_mul : Complex.exp (I * φ) * Complex.exp (-I * φ) = 1 := by
    rw [← Complex.exp_add]; simp
  obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv hz
  obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv hz
  rw [mem_slCoupledExt_domain_of_mem]
  simp only [bcVal1Left_add, bcVal1Left_smul, bcVal2Left_add, bcVal2Left_smul,
    bcVal1Right_add, bcVal1Right_smul, bcVal2Right_add, bcVal2Right_smul,
    hrL, hrR, h1L, h1R, h2L, h2R, ← slTwoLCU1PrimeA_def, ← slTwoLCU1PrimeB_def,
    ← slTwoLCU2PrimeA_def, ← slTwoLCU2PrimeB_def, zero_add, add_zero, mul_one, mul_zero,
    funext_iff, Fin.forall_fin_two, slTwoLCKCoupledMat, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
  constructor
  · rintro ⟨h1, h2⟩
    have step1 : Complex.exp (-I * φ) * β₀ = (R 0 0 : ℂ) * β₁ + (R 0 1 : ℂ) *
        (bcVal2Left h v₁ r₀ + β₀ * slTwoLCU1PrimeA h v₁ v₂ z +
          β₁ * slTwoLCU2PrimeA h v₁ v₂ z) := by
      linear_combination Complex.exp (-I * φ) * h1 +
        ((R 0 0 : ℂ) * β₁ + (R 0 1 : ℂ) * (bcVal2Left h v₁ r₀ +
          β₀ * slTwoLCU1PrimeA h v₁ v₂ z + β₁ * slTwoLCU2PrimeA h v₁ v₂ z)) * hexp_mul
    have eq2 : (Complex.exp (-I * φ) / (R 0 1 : ℂ) - slTwoLCU1PrimeA h v₁ v₂ z) * β₀ +
        (-((R 0 0 : ℂ) / (R 0 1 : ℂ)) - slTwoLCU2PrimeA h v₁ v₂ z) * β₁ = bcVal2Left h v₁ r₀ := by
      field_simp [hR01_c]
      rw [← neg_mul]
      linear_combination step1
    have eq1 : (-((R 1 1 : ℂ) / (R 0 1 : ℂ)) + slTwoLCU1PrimeB h v₁ v₂ z) * β₀ +
        (Complex.exp (I * φ) / (R 0 1 : ℂ) + slTwoLCU2PrimeB h v₁ v₂ z) * β₁ =
        -bcVal2Right h v₁ r₀ := by
      field_simp [hR01_c]
      linear_combination (R 0 1 : ℂ) * h2 - (R 1 1 : ℂ) * h1 -
        Complex.exp (I * φ) * β₁ * hdetR
    exact ⟨eq1, eq2⟩
  · rintro ⟨eq1, eq2⟩
    have h1 : β₀ = Complex.exp (I * φ) * ((R 0 0 : ℂ) * β₁ +
        (R 0 1 : ℂ) * (bcVal2Left h v₁ r₀ +
          β₀ * slTwoLCU1PrimeA h v₁ v₂ z + β₁ * slTwoLCU2PrimeA h v₁ v₂ z)) := by
      have eq2' := congrArg ((R 0 1 : ℂ) * ·) eq2
      field_simp [hR01_c] at eq2'
      rw [← neg_mul] at eq2'
      linear_combination Complex.exp (I * φ) * eq2' - β₀ * hexp_mul
    have h2 : bcVal2Right h v₁ r₀ +
          β₀ * slTwoLCU1PrimeB h v₁ v₂ z + β₁ * slTwoLCU2PrimeB h v₁ v₂ z =
        Complex.exp (I * φ) * ((R 1 0 : ℂ) * β₁ +
          (R 1 1 : ℂ) * (bcVal2Left h v₁ r₀ +
            β₀ * slTwoLCU1PrimeA h v₁ v₂ z + β₁ * slTwoLCU2PrimeA h v₁ v₂ z)) := by
      have eq1' := congrArg ((R 0 1 : ℂ) * ·) eq1
      field_simp [hR01_c] at eq1'
      have hcomb : (R 0 1 : ℂ) * (bcVal2Right h v₁ r₀ +
            β₀ * slTwoLCU1PrimeB h v₁ v₂ z + β₁ * slTwoLCU2PrimeB h v₁ v₂ z -
          Complex.exp (I * φ) * ((R 1 0 : ℂ) * β₁ +
            (R 1 1 : ℂ) * (bcVal2Left h v₁ r₀ +
              β₀ * slTwoLCU1PrimeA h v₁ v₂ z + β₁ * slTwoLCU2PrimeA h v₁ v₂ z))) = 0 := by
        linear_combination eq1' + (R 1 1 : ℂ) * h1 + Complex.exp (I * φ) * β₁ * hdetR
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hR01_c)
    exact ⟨h1, h2⟩

/-- Invertibility of `K_{φ,R}(z)` (`slTwoLCKCoupledMat`) for `R ∈ SL(2, ℝ)` with `R 0 1 ≠ 0` and
`z ∈ ρ(T_{0,0}) ∩ ρ(T_{φ,R})` (in particular for all `z ∈ ℂ \ ℝ`). -/
theorem isUnit_slTwoLCKCoupledMat {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {φ : ℝ} {R : SL(2, ℝ)} (hR01 : R 0 1 ≠ 0) {z : ℂ}
    (hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (hz : z ∈ (slCoupledExt h v₁ v₂ φ R).resolventSet) :
    IsUnit (slTwoLCKCoupledMat h v₁ v₂ φ R z) ∧ (slTwoLCKCoupledMat h v₁ v₂ φ R z).det ≠ 0 := by
  have hdet_ne : (slTwoLCKCoupledMat h v₁ v₂ φ R z).det ≠ 0 := by
    intro hdet0
    have hdetT : (slTwoLCKCoupledMat h v₁ v₂ φ R z)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨α, hα_ne, hmul0⟩ := exists_ne_zero_mulVec_eq_zero_of_det_eq_zero _ hdetT
    let w : (slMaxOp h).domain := (0 : (slMaxOp h).domain) +
      α 0 • slTwoLCU1 h v₁ v₂ z + α 1 • slTwoLCU2 h v₁ v₂ z
    have hw_dom : (w : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ R).domain := by
      refine (coupledExt_bc_iff_mulVec_KCoupledMat_transpose hv hR01 hz₀ 0
        (bcVal1Left_zero h v₂) (bcVal1Right_zero h v₂) (α 0) (α 1)).mpr ?_
      have hα_eta : ![α 0, α 1] = α := by ext i; fin_cases i <;> rfl
      rw [hα_eta, hmul0, bcVal2Right_zero, bcVal2Left_zero, neg_zero]
      ext i; fin_cases i <;> rfl
    have hw_op : slCoupledExt h v₁ v₂ φ R ⟨w.1, hw_dom⟩ = z • (w : SLHilbert a b r) := by
      rw [slCoupledExt_apply_eq h v₁ v₂ φ R ⟨w.1, hw_dom⟩]
      change slMaxOp h ((0 : (slMaxOp h).domain) + α 0 • slTwoLCU1 h v₁ v₂ z +
        α 1 • slTwoLCU2 h v₁ v₂ z) =
        z • ((0 : SLHilbert a b r) + α 0 • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
          α 1 • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r))
      rw [zero_add, zero_add, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul,
        slMaxOp_slTwoLCU1 hv hz₀, slMaxOp_slTwoLCU2 hv hz₀, smul_add,
        smul_comm z (α 0), smul_comm z (α 1)]
    have hw0_val : (w : SLHilbert a b r) = 0 :=
      congrArg Subtype.val
        ((slCoupledExt h v₁ v₂ φ R).eq_zero_of_apply_eq_smul hz ⟨w.1, hw_dom⟩ hw_op)
    have hw0 : w = 0 := Subtype.ext hw0_val
    obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv hz₀
    obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv hz₀
    have hα0 : α 0 = 0 := by simpa [w, h1R, h2R] using congrArg (bcVal1Right h v₂) hw0
    have hα1 : α 1 = 0 := by simpa [w, h1L, h2L] using congrArg (bcVal1Left h v₂) hw0
    exact hα_ne (by ext i; fin_cases i <;> simp [hα0, hα1])
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne), hdet_ne⟩

/-- **Theorem 3.2 `(ii)` (`(888)`–`(900)`)**: Donoghue $m$-function formula for `T_{φ,R}` with
`φ ∈ ℝ` (in particular `φ ∈ [0, π)`), `R ∈ SL(2, ℝ)`, `R 0 1 ≠ 0`, and `z ∈ ℂ \ ℝ`. -/
theorem donoghueMDeficiency_slCoupledExt_of_ne_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) (φ : ℝ) {R : SL(2, ℝ)}
    (hR01 : R 0 1 ≠ 0) {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h) (dense_slMinOp_domain h) z =
      donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z +
        (I - z) • ∑ j : Fin 2, ∑ k : Fin 2, ∑ ℓ : Fin 2,
          ((slTwoLCKCoupledMat h v₁ v₂ φ R z)⁻¹ j k * slTwoLCWKrMat h v₁ v₂ z ℓ k) •
            slDeficiencyRankOne h (slTwoLCUVec h v₁ v₂ (conj z) j : SLHilbert a b r)
              (slTwoLCBasisPlus hv ℓ) := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  have hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero hz
  have hz_c : z ∈ (slCoupledExt h v₁ v₂ φ R).resolventSet :=
    (isSelfAdjoint_slCoupledExt hv.1 φ R).mem_resolventSet_of_im_ne_zero hz
  have hdet_ne := (isUnit_slTwoLCKCoupledMat hv.1 hR01 hz₀ hz_c).2
  let K := slTwoLCKCoupledMat h v₁ v₂ φ R z
  let α (k : Fin 2) (y : SLHilbert a b r) : ℂ :=
    ∑ j : Fin 2, K⁻¹ j k * ⟪(slTwoLCUVec h v₁ v₂ (conj z) j : SLHilbert a b r), y⟫_ℂ
  have hres (y : SLHilbert a b r) : (slCoupledExt h v₁ v₂ φ R).resolvent z y =
      (slSepExt h v₁ v₂ 0 0).resolvent z y -
        ∑ k : Fin 2, α k y • (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r) := by
    obtain ⟨hrL, hrR, hr2R, hr2L⟩ := bcVal2_resolvent_slSepExt_zero hv hz₀ y
    let r₀ : (slMaxOp h).domain :=
      ⟨(slSepExt h v₁ v₂ 0 0).resolvent z y,
        slSepExt_domain_le h v₁ v₂ 0 0 ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz₀ y)⟩
    let w : (slMaxOp h).domain := r₀ + (-α 0 y) • slTwoLCU1 h v₁ v₂ z +
      (-α 1 y) • slTwoLCU2 h v₁ v₂ z
    have hmul : Kᵀ.mulVec ![-α 0 y, -α 1 y] = ![-bcVal2Right h v₁ r₀, bcVal2Left h v₁ r₀] := by
      have hv_eq : ![-α 0 y, -α 1 y] = (K⁻¹)ᵀ.mulVec
          ![-⟪(slTwoLCU1 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ,
            -⟪(slTwoLCU2 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ] := by
        ext k; fin_cases k <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, α, slTwoLCUVec, Matrix.mulVec,
            Matrix.transpose_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> ring
      rw [hv_eq, mulVec_transpose_nonsing_inv_transpose hdet_ne, hr2R, hr2L]
    have hw_dom : (w : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ R).domain :=
      (coupledExt_bc_iff_mulVec_KCoupledMat_transpose hv.1 hR01 hz₀ r₀ hrL hrR
        (-α 0 y) (-α 1 y)).mpr hmul
    have hr₀_op : slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y :=
      slMaxOp_resolvent_slSepExt_zero hz₀ y
    have hval : (slCoupledExt h v₁ v₂ φ R).resolvent z y = (w : SLHilbert a b r) := by
      refine resolvent_eq_of_smul_sub_eq_twoLC hz_c ⟨w.1, hw_dom⟩ ?_
      rw [slCoupledExt_apply_eq h v₁ v₂ φ R ⟨w.1, hw_dom⟩]
      change z • ((r₀ : SLHilbert a b r) + (-α 0 y) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
          (-α 1 y) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)) -
        slMaxOp h (r₀ + (-α 0 y) • slTwoLCU1 h v₁ v₂ z + (-α 1 y) • slTwoLCU2 h v₁ v₂ z) = y
      rw [LinearPMap.map_add, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul,
        hr₀_op, slMaxOp_slTwoLCU1 hv.1 hz₀, slMaxOp_slTwoLCU2 hv.1 hz₀, smul_add, smul_add,
        smul_comm z (-α 0 y), smul_comm z (-α 1 y)]
      abel
    rw [hval, Fin.sum_univ_two]
    change (r₀ : SLHilbert a b r) + (-α 0 y) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
        (-α 1 y) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) =
      (r₀ : SLHilbert a b r) - (α 0 y • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
        α 1 y • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r))
    module
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [donoghueMDeficiency_eq_of_resolvent_sub hv hz₀ hres ξ η]
  simp only [Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply, inner_add_right,
    inner_smul_right, slDeficiencyRankOne_apply, α, K]
  ring

/-- Nonvanishing of `cot(γ) + ũ_2'(z, a)` in Theorem 3.2 `(iii)` (`γ ∈ (0, π)`). -/
theorem cot_add_slTwoLCU2PrimeA_ne_zero {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi) {z : ℂ}
    (hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (hz : z ∈ (slSepExt h v₁ v₂ γ 0).resolventSet) :
    (Real.cot γ : ℂ) + slTwoLCU2PrimeA h v₁ v₂ z ≠ 0 := by
  intro hvan
  have hsin : (Real.sin γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).ne'
  have hcos : (Real.cos γ : ℂ) = (Real.sin γ : ℂ) * (Real.cot γ : ℂ) := by
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, mul_div_cancel₀ _ hsin]
  let u := slTwoLCU2 h v₁ v₂ z
  obtain ⟨huL, huR⟩ := bcVal_slTwoLCU2 hv hz₀
  have hu_dom : (u : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ 0).domain := by
    rw [mem_slSepExt_domain_of_mem, huL, huR, ← slTwoLCU2PrimeA_def, hcos, Real.sin_zero,
      Complex.ofReal_zero]
    exact ⟨by linear_combination (Real.sin γ : ℂ) * hvan, by ring⟩
  have hu_op : slSepExt h v₁ v₂ γ 0 ⟨u.1, hu_dom⟩ = z • (u : SLHilbert a b r) :=
    (slSepExt_apply_eq h v₁ v₂ γ 0 ⟨u.1, hu_dom⟩).trans (slMaxOp_slTwoLCU2 hv hz₀)
  have hu0_val : (u : SLHilbert a b r) = 0 :=
    congrArg Subtype.val ((slSepExt h v₁ v₂ γ 0).eq_zero_of_apply_eq_smul hz ⟨u.1, hu_dom⟩ hu_op)
  have hu0 : u = 0 := Subtype.ext hu0_val
  change bcVal1Left h v₂ u = 1 at huL
  rw [hu0, bcVal1Left_zero] at huL
  exact zero_ne_one huL

/-- **Theorem 3.2 `(iii)` (`(902)`–`(909)`)**: Donoghue $m$-function formula for `T_{γ,0}` with
`γ ∈ (0, π)` and `z ∈ ℂ \ ℝ`. -/
theorem donoghueMDeficiency_slSepExt_right_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 Real.pi) {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slSepExt h v₁ v₂ γ 0) (slMinOp h) (dense_slMinOp_domain h) z =
      donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z +
        ((z - I) / ((Real.cot γ : ℂ) + slTwoLCU2PrimeA h v₁ v₂ z)) •
          slDeficiencyRankOne h (slTwoLCU2 h v₁ v₂ (conj z) : SLHilbert a b r)
            (∑ ℓ : Fin 2, slTwoLCWKrMat h v₁ v₂ z ℓ 1 • slTwoLCBasisPlus hv ℓ) := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  have hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero hz
  have hz_g0 : z ∈ (slSepExt h v₁ v₂ γ 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 γ 0).mem_resolventSet_of_im_ne_zero hz
  have hden_ne := cot_add_slTwoLCU2PrimeA_ne_zero hv.1 hγ hz₀ hz_g0
  have hsin : (Real.sin γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).ne'
  have hcos : (Real.cos γ : ℂ) = (Real.sin γ : ℂ) * (Real.cot γ : ℂ) := by
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, mul_div_cancel₀ _ hsin]
  let c₂_fn (y : SLHilbert a b r) : ℂ :=
    ⟪(slTwoLCU2 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ /
      ((Real.cot γ : ℂ) + slTwoLCU2PrimeA h v₁ v₂ z)
  let α : Fin 2 → SLHilbert a b r → ℂ := fun k y ↦
    match k with
    | 0 => 0
    | 1 => -c₂_fn y
  have hres (y : SLHilbert a b r) : (slSepExt h v₁ v₂ γ 0).resolvent z y =
      (slSepExt h v₁ v₂ 0 0).resolvent z y -
        ∑ k : Fin 2, α k y • (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r) := by
    obtain ⟨hrL, hrR, _, hr2L⟩ := bcVal2_resolvent_slSepExt_zero hv hz₀ y
    let r₀ : (slMaxOp h).domain :=
      ⟨(slSepExt h v₁ v₂ 0 0).resolvent z y,
        slSepExt_domain_le h v₁ v₂ 0 0 ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz₀ y)⟩
    let c₂ : ℂ := c₂_fn y
    let w : (slMaxOp h).domain := r₀ + c₂ • slTwoLCU2 h v₁ v₂ z
    obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv.1 hz₀
    have hw_dom : (w : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ 0).domain := by
      rw [mem_slSepExt_domain_of_mem]
      simp only [w, r₀, bcVal1Left_add, bcVal1Left_smul, bcVal2Left_add, bcVal2Left_smul,
        bcVal1Right_add, bcVal1Right_smul, hrL, hrR, hr2L, h2L, h2R, ← slTwoLCU2PrimeA_def,
        hcos, Real.sin_zero, Complex.ofReal_zero]
      refine ⟨?_, by ring⟩
      dsimp only [c₂, c₂_fn]
      field_simp [hden_ne]
      ring
    have hr₀_op : slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y :=
      slMaxOp_resolvent_slSepExt_zero hz₀ y
    have hval : (slSepExt h v₁ v₂ γ 0).resolvent z y = (w : SLHilbert a b r) := by
      refine resolvent_eq_of_smul_sub_eq_twoLC hz_g0 ⟨w.1, hw_dom⟩ ?_
      rw [slSepExt_apply_eq h v₁ v₂ γ 0 ⟨w.1, hw_dom⟩]
      change z • ((r₀ : SLHilbert a b r) + c₂ • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)) -
        slMaxOp h (r₀ + c₂ • slTwoLCU2 h v₁ v₂ z) = y
      rw [LinearPMap.map_add, LinearPMap.map_smul, hr₀_op, slMaxOp_slTwoLCU2 hv.1 hz₀,
        smul_add, smul_comm z c₂]
      abel
    rw [hval, Fin.sum_univ_two]
    simp only [Fin.isValue, α, zero_smul, zero_add, slTwoLCUVec, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change (r₀ : SLHilbert a b r) + c₂ • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) =
      (r₀ : SLHilbert a b r) - (-c₂) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)
    module
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [donoghueMDeficiency_eq_of_resolvent_sub hv hz₀ hres ξ η]
  simp only [Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply, inner_add_right,
    inner_smul_right, slDeficiencyRankOne_apply, α, c₂_fn, Fin.isValue]
  ring

/-- Nonvanishing of `cot(δ) + ũ_1'(z, b)` in Theorem 3.2 `(iv)` (`δ ∈ (0, π)`). -/
theorem cot_add_slTwoLCU1PrimeB_ne_zero {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 Real.pi) {z : ℂ}
    (hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (hz : z ∈ (slSepExt h v₁ v₂ 0 δ).resolventSet) :
    (Real.cot δ : ℂ) + slTwoLCU1PrimeB h v₁ v₂ z ≠ 0 := by
  intro hvan
  have hsin : (Real.sin δ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'
  have hcos : (Real.cos δ : ℂ) = (Real.sin δ : ℂ) * (Real.cot δ : ℂ) := by
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, mul_div_cancel₀ _ hsin]
  let u := slTwoLCU1 h v₁ v₂ z
  obtain ⟨huL, huR⟩ := bcVal_slTwoLCU1 hv hz₀
  have hu_dom : (u : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ 0 δ).domain := by
    rw [mem_slSepExt_domain_of_mem, huL, huR, ← slTwoLCU1PrimeB_def, hcos, Real.sin_zero,
      Complex.ofReal_zero]
    exact ⟨by ring, by linear_combination (Real.sin δ : ℂ) * hvan⟩
  have hu_op : slSepExt h v₁ v₂ 0 δ ⟨u.1, hu_dom⟩ = z • (u : SLHilbert a b r) :=
    (slSepExt_apply_eq h v₁ v₂ 0 δ ⟨u.1, hu_dom⟩).trans (slMaxOp_slTwoLCU1 hv hz₀)
  have hu0_val : (u : SLHilbert a b r) = 0 :=
    congrArg Subtype.val ((slSepExt h v₁ v₂ 0 δ).eq_zero_of_apply_eq_smul hz ⟨u.1, hu_dom⟩ hu_op)
  have hu0 : u = 0 := Subtype.ext hu0_val
  change bcVal1Right h v₂ u = 1 at huR
  rw [hu0, bcVal1Right_zero] at huR
  exact zero_ne_one huR

/-- **Theorem 3.2 `(iv)` (`(910)`–`(917)`)**: Donoghue $m$-function formula for `T_{0,δ}` with
`δ ∈ (0, π)` and `z ∈ ℂ \ ℝ`. -/
theorem donoghueMDeficiency_slSepExt_left_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 Real.pi) {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slSepExt h v₁ v₂ 0 δ) (slMinOp h) (dense_slMinOp_domain h) z =
      donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z -
        ((z - I) / ((Real.cot δ : ℂ) + slTwoLCU1PrimeB h v₁ v₂ z)) •
          slDeficiencyRankOne h (slTwoLCU1 h v₁ v₂ (conj z) : SLHilbert a b r)
            (∑ ℓ : Fin 2, slTwoLCWKrMat h v₁ v₂ z ℓ 0 • slTwoLCBasisPlus hv ℓ) := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  have hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero hz
  have hz_0d : z ∈ (slSepExt h v₁ v₂ 0 δ).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 δ).mem_resolventSet_of_im_ne_zero hz
  have hden_ne := cot_add_slTwoLCU1PrimeB_ne_zero hv.1 hδ hz₀ hz_0d
  have hsin : (Real.sin δ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'
  have hcos : (Real.cos δ : ℂ) = (Real.sin δ : ℂ) * (Real.cot δ : ℂ) := by
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, mul_div_cancel₀ _ hsin]
  let d₁_fn (y : SLHilbert a b r) : ℂ :=
    ⟪(slTwoLCU1 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ /
      ((Real.cot δ : ℂ) + slTwoLCU1PrimeB h v₁ v₂ z)
  let α : Fin 2 → SLHilbert a b r → ℂ := fun k y ↦
    match k with
    | 0 => d₁_fn y
    | 1 => 0
  have hres (y : SLHilbert a b r) : (slSepExt h v₁ v₂ 0 δ).resolvent z y =
      (slSepExt h v₁ v₂ 0 0).resolvent z y -
        ∑ k : Fin 2, α k y • (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r) := by
    obtain ⟨hrL, hrR, hr2R, _⟩ := bcVal2_resolvent_slSepExt_zero hv hz₀ y
    let r₀ : (slMaxOp h).domain :=
      ⟨(slSepExt h v₁ v₂ 0 0).resolvent z y,
        slSepExt_domain_le h v₁ v₂ 0 0 ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz₀ y)⟩
    let c₁ : ℂ := -d₁_fn y
    let w : (slMaxOp h).domain := r₀ + c₁ • slTwoLCU1 h v₁ v₂ z
    obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv.1 hz₀
    have hw_dom : (w : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ 0 δ).domain := by
      rw [mem_slSepExt_domain_of_mem]
      simp only [w, r₀, bcVal1Left_add, bcVal1Left_smul, bcVal1Right_add, bcVal1Right_smul,
        bcVal2Right_add, bcVal2Right_smul, hrL, hrR, hr2R, h1L, h1R, ← slTwoLCU1PrimeB_def,
        hcos, Real.sin_zero, Complex.ofReal_zero]
      refine ⟨by ring, ?_⟩
      dsimp only [c₁, d₁_fn]
      field_simp [hden_ne]
      ring
    have hr₀_op : slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y :=
      slMaxOp_resolvent_slSepExt_zero hz₀ y
    have hval : (slSepExt h v₁ v₂ 0 δ).resolvent z y = (w : SLHilbert a b r) := by
      refine resolvent_eq_of_smul_sub_eq_twoLC hz_0d ⟨w.1, hw_dom⟩ ?_
      rw [slSepExt_apply_eq h v₁ v₂ 0 δ ⟨w.1, hw_dom⟩]
      change z • ((r₀ : SLHilbert a b r) + c₁ • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)) -
        slMaxOp h (r₀ + c₁ • slTwoLCU1 h v₁ v₂ z) = y
      rw [LinearPMap.map_add, LinearPMap.map_smul, hr₀_op, slMaxOp_slTwoLCU1 hv.1 hz₀,
        smul_add, smul_comm z c₁]
      abel
    rw [hval, Fin.sum_univ_two]
    simp only [Fin.isValue, α, zero_smul, add_zero, slTwoLCUVec, Matrix.cons_val_zero]
    change (r₀ : SLHilbert a b r) + (-d₁_fn y) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) =
      (r₀ : SLHilbert a b r) - d₁_fn y • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)
    module
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [donoghueMDeficiency_eq_of_resolvent_sub hv hz₀ hres ξ η]
  simp only [Fin.sum_univ_two, _root_.sub_apply, _root_.smul_apply, inner_sub_right,
    inner_add_right, inner_smul_right, slDeficiencyRankOne_apply, α, d₁_fn, Fin.isValue]
  ring

/-- Nonvanishing of `k_{φ,R}(z)` in Theorem 3.2 `(v)` (`R ∈ SL(2, ℝ)` with `R 0 1 = 0`). -/
theorem slTwoLCkPhiR_ne_zero {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) (φ : ℝ) {R : SL(2, ℝ)} (hR01 : R 0 1 = 0) {z : ℂ}
    (hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (hz : z ∈ (slCoupledExt h v₁ v₂ φ R).resolventSet) :
    slTwoLCkPhiR h v₁ v₂ φ R z ≠ 0 := by
  intro hvan
  have hdetR : (R 0 0 : ℂ) * (R 1 1 : ℂ) = 1 := by
    have hd : (R : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := R.det_coe
    rw [Matrix.det_fin_two, hR01, zero_mul, sub_zero] at hd
    exact_mod_cast hd
  have hexp_mul : Complex.exp (I * φ) * Complex.exp (-I * φ) = 1 := by
    rw [← Complex.exp_add]; simp
  let u := slTwoLCUPhiR h v₁ v₂ φ R z
  obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv hz₀
  obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv hz₀
  have huL : bcVal1Left h v₂ u = Complex.exp (-I * φ) * (R 1 1 : ℂ) := by
    simp [u, slTwoLCUPhiR, h1L, h2L]
  have huR : bcVal1Right h v₂ u = 1 := by
    simp [u, slTwoLCUPhiR, h1R, h2R]
  have hu_dom : (u : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ R).domain := by
    rw [mem_slCoupledExt_domain_of_mem, huL, huR, hR01, Complex.ofReal_zero, zero_mul, add_zero]
    refine ⟨?_, ?_⟩
    · linear_combination -hdetR - (R 0 0 : ℂ) * (R 1 1 : ℂ) * hexp_mul
    · dsimp only [slTwoLCkPhiR, u] at hvan ⊢
      linear_combination hvan - (R 1 0 : ℂ) * (R 1 1 : ℂ) * hexp_mul
  have hu_op : slCoupledExt h v₁ v₂ φ R ⟨u.1, hu_dom⟩ = z • (u : SLHilbert a b r) := by
    rw [slCoupledExt_apply_eq h v₁ v₂ φ R ⟨u.1, hu_dom⟩]
    change slMaxOp h ((Complex.exp (-I * φ) * (R 1 1 : ℂ)) • slTwoLCU2 h v₁ v₂ z +
      slTwoLCU1 h v₁ v₂ z) =
      z • ((Complex.exp (-I * φ) * (R 1 1 : ℂ)) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) +
        (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r))
    rw [LinearPMap.map_add, LinearPMap.map_smul, slMaxOp_slTwoLCU2 hv hz₀,
      slMaxOp_slTwoLCU1 hv hz₀, smul_add, smul_comm z]
  have hu0_val : (u : SLHilbert a b r) = 0 :=
    congrArg Subtype.val
      ((slCoupledExt h v₁ v₂ φ R).eq_zero_of_apply_eq_smul hz ⟨u.1, hu_dom⟩ hu_op)
  have hu0 : u = 0 := Subtype.ext hu0_val
  rw [hu0, bcVal1Right_zero] at huR
  exact zero_ne_one huR

/-- **Theorem 3.2 `(v)` (`(918)`–`(932)`)**: Donoghue $m$-function formula for `T_{φ,R}` with
`φ ∈ ℝ` (in particular `φ ∈ [0, π)`), `R ∈ SL(2, ℝ)`, `R 0 1 = 0`, and `z ∈ ℂ \ ℝ`. -/
theorem donoghueMDeficiency_slCoupledExt_of_eq_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) (φ : ℝ) {R : SL(2, ℝ)}
    (hR01 : R 0 1 = 0) {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slCoupledExt h v₁ v₂ φ R) (slMinOp h) (dense_slMinOp_domain h) z =
      donoghueMDeficiency (slSepExt h v₁ v₂ 0 0) (slMinOp h) (dense_slMinOp_domain h) z -
        ((z - I) / slTwoLCkPhiR h v₁ v₂ φ R z) •
          slDeficiencyRankOne h (slTwoLCUPhiR h v₁ v₂ φ R (conj z) : SLHilbert a b r)
            (∑ ℓ : Fin 2,
              (Complex.exp (-I * φ) * (R 1 1 : ℂ) * slTwoLCWKrMat h v₁ v₂ z ℓ 1 +
                slTwoLCWKrMat h v₁ v₂ z ℓ 0) • slTwoLCBasisPlus hv ℓ) := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  have hz₀ : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero hz
  have hz_c : z ∈ (slCoupledExt h v₁ v₂ φ R).resolventSet :=
    (isSelfAdjoint_slCoupledExt hv.1 φ R).mem_resolventSet_of_im_ne_zero hz
  have hk_ne := slTwoLCkPhiR_ne_zero hv.1 φ hR01 hz₀ hz_c
  have hdetR : (R 0 0 : ℂ) * (R 1 1 : ℂ) = 1 := by
    have hd : (R : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := R.det_coe
    rw [Matrix.det_fin_two, hR01, zero_mul, sub_zero] at hd
    exact_mod_cast hd
  have hexp_mul : Complex.exp (I * φ) * Complex.exp (-I * φ) = 1 := by
    rw [← Complex.exp_add]; simp
  have hconj_exp : conj (Complex.exp (-I * φ) * (R 1 1 : ℂ)) =
      Complex.exp (I * φ) * (R 1 1 : ℂ) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, neg_neg]
  let c_fn (y : SLHilbert a b r) : ℂ :=
    ⟪(slTwoLCUPhiR h v₁ v₂ φ R (conj z) : SLHilbert a b r), y⟫_ℂ / slTwoLCkPhiR h v₁ v₂ φ R z
  let α : Fin 2 → SLHilbert a b r → ℂ := fun k y ↦
    match k with
    | 0 => c_fn y
    | 1 => Complex.exp (-I * φ) * (R 1 1 : ℂ) * c_fn y
  have hres (y : SLHilbert a b r) : (slCoupledExt h v₁ v₂ φ R).resolvent z y =
      (slSepExt h v₁ v₂ 0 0).resolvent z y -
        ∑ k : Fin 2, α k y • (slTwoLCUVec h v₁ v₂ z k : SLHilbert a b r) := by
    let r₀ : (slMaxOp h).domain :=
      ⟨(slSepExt h v₁ v₂ 0 0).resolvent z y,
        slSepExt_domain_le h v₁ v₂ 0 0 ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz₀ y)⟩
    have hbc_r₀ : bcVal1Left h v₂ r₀ = 0 ∧ bcVal1Right h v₂ r₀ = 0 ∧
        bcVal2Right h v₁ r₀ = ⟪(slTwoLCU1 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ ∧
        bcVal2Left h v₁ r₀ = -⟪(slTwoLCU2 h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ :=
      bcVal2_resolvent_slSepExt_zero hv hz₀ y
    obtain ⟨hrL, hrR, hr2R, hr2L⟩ := hbc_r₀
    let u_z := slTwoLCUPhiR h v₁ v₂ φ R z
    let w : (slMaxOp h).domain := r₀ - c_fn y • u_z
    obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv.1 hz₀
    obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv.1 hz₀
    have huL : bcVal1Left h v₂ u_z = Complex.exp (-I * φ) * (R 1 1 : ℂ) := by
      simp [u_z, slTwoLCUPhiR, h1L, h2L]
    have huR : bcVal1Right h v₂ u_z = 1 := by simp [u_z, slTwoLCUPhiR, h1R, h2R]
    have hin_phi : ⟪(slTwoLCUPhiR h v₁ v₂ φ R (conj z) : SLHilbert a b r), y⟫_ℂ =
        bcVal2Right h v₁ r₀ - Complex.exp (I * φ) * (R 1 1 : ℂ) * bcVal2Left h v₁ r₀ := by
      change ⟪((Complex.exp (-I * φ) * (R 1 1 : ℂ)) •
        (slTwoLCU2 h v₁ v₂ (conj z) : SLHilbert a b r) +
          (slTwoLCU1 h v₁ v₂ (conj z) : SLHilbert a b r)), y⟫_ℂ = _
      rw [inner_add_left, inner_smul_left, hconj_exp, hr2R, hr2L]
      ring
    have hw_dom : (w : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ R).domain := by
      rw [mem_slCoupledExt_domain_of_mem]
      simp only [w, bcVal1Left_sub, bcVal1Left_smul, bcVal2Left_sub, bcVal2Left_smul,
        bcVal1Right_sub, bcVal1Right_smul, bcVal2Right_sub, bcVal2Right_smul,
        hrL, hrR, huL, huR, hR01, Complex.ofReal_zero, zero_mul, add_zero, zero_sub]
      refine ⟨?_, ?_⟩
      · linear_combination c_fn y * (hdetR + (R 0 0 : ℂ) * (R 1 1 : ℂ) * hexp_mul)
      · have hc_mul : c_fn y * (-(R 1 0 : ℂ) * (R 1 1 : ℂ) -
            Complex.exp (I * φ) * (R 1 1 : ℂ) * bcVal2Left h v₁ u_z +
            bcVal2Right h v₁ u_z) =
            bcVal2Right h v₁ r₀ - Complex.exp (I * φ) * (R 1 1 : ℂ) * bcVal2Left h v₁ r₀ :=
          (div_mul_cancel₀ _ hk_ne).trans hin_phi
        linear_combination -hc_mul + c_fn y * (R 1 0 : ℂ) * (R 1 1 : ℂ) * hexp_mul
    have hr₀_op : slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y :=
      slMaxOp_resolvent_slSepExt_zero hz₀ y
    have hu_op : slMaxOp h u_z = z • (u_z : SLHilbert a b r) := by
      change slMaxOp h ((Complex.exp (-I * φ) * (R 1 1 : ℂ)) • slTwoLCU2 h v₁ v₂ z +
        slTwoLCU1 h v₁ v₂ z) =
        z • ((Complex.exp (-I * φ) * (R 1 1 : ℂ)) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) +
          (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r))
      rw [LinearPMap.map_add, LinearPMap.map_smul, slMaxOp_slTwoLCU2 hv.1 hz₀,
        slMaxOp_slTwoLCU1 hv.1 hz₀, smul_add, smul_comm z]
    have hval : (slCoupledExt h v₁ v₂ φ R).resolvent z y = (w : SLHilbert a b r) := by
      refine resolvent_eq_of_smul_sub_eq_twoLC hz_c ⟨w.1, hw_dom⟩ ?_
      rw [slCoupledExt_apply_eq h v₁ v₂ φ R ⟨w.1, hw_dom⟩]
      change z • ((r₀ : SLHilbert a b r) - c_fn y • (u_z : SLHilbert a b r)) -
        slMaxOp h (r₀ - c_fn y • u_z) = y
      rw [LinearPMap.map_sub, LinearPMap.map_smul, hr₀_op, hu_op, smul_sub, smul_comm z (c_fn y)]
      abel
    rw [hval, Fin.sum_univ_two]
    simp only [Fin.isValue, α, slTwoLCUVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change (r₀ : SLHilbert a b r) - c_fn y •
        ((Complex.exp (-I * φ) * (R 1 1 : ℂ)) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) +
          (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)) =
      (r₀ : SLHilbert a b r) - (c_fn y • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
        (Complex.exp (-I * φ) * (R 1 1 : ℂ) * c_fn y) • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r))
    module
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [donoghueMDeficiency_eq_of_resolvent_sub hv hz₀ hres ξ η]
  simp only [Fin.sum_univ_two, _root_.sub_apply, _root_.smul_apply, inner_sub_right,
    inner_add_right, inner_smul_right, slDeficiencyRankOne_apply, α, c_fn, Fin.isValue]
  ring

/-! ### 5. Remark 3.3 (`(3.25)`): Krein–von Neumann Extension `T_{0, R_K}` -/

/-- For any self-adjoint operator `A` with strictly positive lower bound `A ≥ ε I` (`0 < ε`),
`0` belongs to `A.resolventSet`. -/
theorem zero_mem_resolventSet_of_hasLowerBound_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hlb : A.HasLowerBound ε) : (0 : ℂ) ∈ A.resolventSet := by
  refine hA.mem_resolventSet_of_norm_le hε fun x ↦ ?_
  rw [norm_sub_rev]
  simpa using hlb.mul_norm_le_norm_sub_smul 0 x

/-- **Remark 3.3 (`(3.25)`)**: suppose `T_min ≥ 0` (in particular `T_min ≥ ε I` with `ε > 0`, which
gives `0 ∈ ρ(T_{0,0})` whenever `T_{0,0} = T_F`), `0 ∈ ρ(T_{0,0})`, and `ũ_1'(0, a) ≠ 0`. Then:
1. There exists a unique `R_K ∈ SL(2, ℝ)` whose coupled extension `T_{0, R_K}` contains `ker(T_max)`
   in its domain, given explicitly by
   `R_K = !![ -ũ_2'(0,a)/ũ_1'(0,a), 1/ũ_1'(0,a); ũ_2'(0,b) - ũ_2'(0,a)*ũ_1'(0,b)/ũ_1'(0,a),
              ũ_1'(0,b)/ũ_1'(0,a) ]` (real-part entries), with `R_K 0 1 ≠ 0`.
2. `T_{0, R_K}` is the Krein–von Neumann extension of `T_min`
   (`(slMinOp h).IsKreinVonNeumannExtension (slCoupledExt h v₁ v₂ 0 R_K)`) and
   `0 ∈ σ(T_{0, R_K})`.
3. For every `z ∈ ρ(T_{0,0}) ∩ ρ(T_{0, R_K})`, `K_{0, R_K}(z)` is invertible and satisfies `(3.25)`:
   `K_{0, R_K}(z) = !![ ũ_1'(z,b) - ũ_1'(0,b), ũ_1'(0,a) - ũ_1'(z,a);
                        ũ_2'(z,b) - ũ_2'(0,b), ũ_2'(0,a) - ũ_2'(z,a) ]`. -/
theorem kreinExtension_slCoupledExt_and_KMat {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂)
    (hmin_pos : (slMinOp h).IsNonnegative)
    (h0_res : (0 : ℂ) ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (hu1a0_ne : slTwoLCU1PrimeA h v₁ v₂ 0 ≠ 0) :
    ∃ R_K : SL(2, ℝ),
      R_K 0 1 ≠ 0 ∧
      (R_K : Matrix (Fin 2) (Fin 2) ℝ) =
        !![-(slTwoLCU2PrimeA h v₁ v₂ 0).re / (slTwoLCU1PrimeA h v₁ v₂ 0).re,
            1 / (slTwoLCU1PrimeA h v₁ v₂ 0).re;
           (slTwoLCU2PrimeB h v₁ v₂ 0).re -
              (slTwoLCU2PrimeA h v₁ v₂ 0).re * (slTwoLCU1PrimeB h v₁ v₂ 0).re /
                (slTwoLCU1PrimeA h v₁ v₂ 0).re,
            (slTwoLCU1PrimeB h v₁ v₂ 0).re / (slTwoLCU1PrimeA h v₁ v₂ 0).re] ∧
      (slMinOp h).IsKreinVonNeumannExtension (slCoupledExt h v₁ v₂ 0 R_K) ∧
      (0 : ℂ) ∈ (slCoupledExt h v₁ v₂ 0 R_K).spectrum ∧
      (∀ z : ℂ, slTwoLCKCoupledMat h v₁ v₂ 0 R_K z =
        !![slTwoLCU1PrimeB h v₁ v₂ z - slTwoLCU1PrimeB h v₁ v₂ 0,
            slTwoLCU1PrimeA h v₁ v₂ 0 - slTwoLCU1PrimeA h v₁ v₂ z;
           slTwoLCU2PrimeB h v₁ v₂ z - slTwoLCU2PrimeB h v₁ v₂ 0,
            slTwoLCU2PrimeA h v₁ v₂ 0 - slTwoLCU2PrimeA h v₁ v₂ z]) ∧
      (∀ z : ℂ, z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet →
        z ∈ (slCoupledExt h v₁ v₂ 0 R_K).resolventSet →
        IsUnit (slTwoLCKCoupledMat h v₁ v₂ 0 R_K z)) := by
  obtain ⟨hc1A, hc1B, hc2A, hc2B⟩ := slTwoLCUPrime_conj hv h0_res
  simp only [map_zero] at hc1A hc1B hc2A hc2B
  have hre_eq (w : ℂ) (hw : w = conj w) : ((w.re : ℝ) : ℂ) = w :=
    Complex.ext rfl (by simpa using (Complex.conj_eq_iff_im.mp hw.symm).symm)
  have hu1a_c : ((slTwoLCU1PrimeA h v₁ v₂ 0).re : ℂ) = slTwoLCU1PrimeA h v₁ v₂ 0 := hre_eq _ hc1A
  have hu1b_c : ((slTwoLCU1PrimeB h v₁ v₂ 0).re : ℂ) = slTwoLCU1PrimeB h v₁ v₂ 0 := hre_eq _ hc1B
  have hu2a_c : ((slTwoLCU2PrimeA h v₁ v₂ 0).re : ℂ) = slTwoLCU2PrimeA h v₁ v₂ 0 := hre_eq _ hc2A
  have hu2b_c : ((slTwoLCU2PrimeB h v₁ v₂ 0).re : ℂ) = slTwoLCU2PrimeB h v₁ v₂ 0 := hre_eq _ hc2B
  have ha_ne : (slTwoLCU1PrimeA h v₁ v₂ 0).re ≠ 0 := fun h0 ↦
    hu1a0_ne (by rw [← hu1a_c, h0, Complex.ofReal_zero])
  have hrel0_c := (wronskian_and_prime_rel_slTwoLC hv h0_res).2.2
  have hrel0 : (slTwoLCU2PrimeB h v₁ v₂ 0).re = -(slTwoLCU1PrimeA h v₁ v₂ 0).re :=
    Complex.ofReal_injective (by rw [Complex.ofReal_neg, hu2b_c, hu1a_c, hrel0_c])
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![-(slTwoLCU2PrimeA h v₁ v₂ 0).re / (slTwoLCU1PrimeA h v₁ v₂ 0).re,
        1 / (slTwoLCU1PrimeA h v₁ v₂ 0).re;
       (slTwoLCU2PrimeB h v₁ v₂ 0).re -
          (slTwoLCU2PrimeA h v₁ v₂ 0).re * (slTwoLCU1PrimeB h v₁ v₂ 0).re /
            (slTwoLCU1PrimeA h v₁ v₂ 0).re,
        (slTwoLCU1PrimeB h v₁ v₂ 0).re / (slTwoLCU1PrimeA h v₁ v₂ 0).re]
  have hdetM : M.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hrel0]
    field_simp [ha_ne]
    ring
  let R_K : SL(2, ℝ) := ⟨M, hdetM⟩
  have hRK01 : R_K 0 1 ≠ 0 := one_div_ne_zero ha_ne
  obtain ⟨h1L0, h1R0⟩ := bcVal_slTwoLCU1 hv.1 h0_res
  obtain ⟨h2L0, h2R0⟩ := bcVal_slTwoLCU2 hv.1 h0_res
  have hu1_mem : (slTwoLCU1 h v₁ v₂ 0 : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ 0 R_K).domain := by
    rw [mem_slCoupledExt_domain_of_mem, h1L0, h1R0, ← slTwoLCU1PrimeA_def, ← slTwoLCU1PrimeB_def]
    change (1 : ℂ) = Complex.exp (I * (0 : ℝ)) *
        (((M 0 0 : ℝ) : ℂ) * 0 + ((M 0 1 : ℝ) : ℂ) * slTwoLCU1PrimeA h v₁ v₂ 0) ∧
      slTwoLCU1PrimeB h v₁ v₂ 0 = Complex.exp (I * (0 : ℝ)) *
        (((M 1 0 : ℝ) : ℂ) * 0 + ((M 1 1 : ℝ) : ℂ) * slTwoLCU1PrimeA h v₁ v₂ 0)
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_add,
      Complex.ofReal_div, Complex.ofReal_one, hu1a_c, hu1b_c]
    exact ⟨by field_simp [hu1a0_ne], by field_simp [hu1a0_ne]⟩
  have hu2_mem : (slTwoLCU2 h v₁ v₂ 0 : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ 0 R_K).domain := by
    rw [mem_slCoupledExt_domain_of_mem, h2L0, h2R0, ← slTwoLCU2PrimeA_def, ← slTwoLCU2PrimeB_def]
    change (0 : ℂ) = Complex.exp (I * (0 : ℝ)) *
        (((M 0 0 : ℝ) : ℂ) * 1 + ((M 0 1 : ℝ) : ℂ) * slTwoLCU2PrimeA h v₁ v₂ 0) ∧
      slTwoLCU2PrimeB h v₁ v₂ 0 = Complex.exp (I * (0 : ℝ)) *
        (((M 1 0 : ℝ) : ℂ) * 1 + ((M 1 1 : ℝ) : ℂ) * slTwoLCU2PrimeA h v₁ v₂ 0)
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_one, hu1a_c, hu1b_c, hu2a_c, hu2b_c]
    exact ⟨by field_simp [hu1a0_ne]; ring, by field_simp [hu1a0_ne]; ring⟩
  have hdom_eq : (slCoupledExt h v₁ v₂ 0 R_K).domain =
      (slMinOp h).domain ⊔ (slMinOp h).deficiencySubspace 0 := by
    obtain ⟨hu1_k, hu2_k, hdecomp0⟩ := mem_and_decomp_deficiencySubspace_slTwoLC hv.1 h0_res
    refine le_antisymm (fun g hg ↦ ?_) (sup_le (slMinOp_le_slCoupledExt hv.1 0 R_K).1 ?_)
    · have hg_max : g ∈ (slMaxOp h).domain := slCoupledExt_domain_le h v₁ v₂ 0 R_K hg
      let g_m : (slMaxOp h).domain := ⟨g, hg_max⟩
      let k_m : (slMaxOp h).domain :=
        bcVal1Left h v₂ g_m • slTwoLCU2 h v₁ v₂ 0 +
          ((bcVal2Left h v₁ g_m - bcVal1Left h v₂ g_m * slTwoLCU2PrimeA h v₁ v₂ 0) /
            slTwoLCU1PrimeA h v₁ v₂ 0) • slTwoLCU1 h v₁ v₂ 0
      have hk_def : (k_m : SLHilbert a b r) ∈ (slMinOp h).deficiencySubspace 0 :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hu2_k) (Submodule.smul_mem _ _ hu1_k)
      have hk_dom : (k_m : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ 0 R_K).domain :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hu2_mem) (Submodule.smul_mem _ _ hu1_mem)
      obtain ⟨hgR1, hgR2⟩ := (mem_slCoupledExt_domain_of_mem h v₁ v₂ 0 R_K g_m).mp hg
      obtain ⟨hkR1, hkR2⟩ := (mem_slCoupledExt_domain_of_mem h v₁ v₂ 0 R_K k_m).mp hk_dom
      have hkL1 : bcVal1Left h v₂ k_m = bcVal1Left h v₂ g_m := by
        simp [k_m, h1L0, h2L0]
      have hkL2 : bcVal2Left h v₁ k_m = bcVal2Left h v₁ g_m := by
        simp only [k_m, bcVal2Left_add, bcVal2Left_smul, ← slTwoLCU1PrimeA_def,
          ← slTwoLCU2PrimeA_def]
        field_simp [hu1a0_ne]
        ring
      have hf_min : ((g_m - k_m : (slMaxOp h).domain) : SLHilbert a b r) ∈
          (slMinOp h).domain := by
        rw [mem_slMinOp_domain_iff_bcVal_eq_zero_of_mem hv.1]
        rw [bcVal1Left_sub, bcVal2Left_sub, bcVal1Right_sub, bcVal2Right_sub,
          hkL1, hkL2, sub_self, sub_self, hgR1, hgR2, hkR1, hkR2, hkL1, hkL2, sub_self, sub_self]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hg_split : g = ((g_m - k_m : (slMaxOp h).domain) : SLHilbert a b r) +
          (k_m : SLHilbert a b r) := by change g = (g - (k_m : SLHilbert a b r)) + _; abel
      rw [hg_split]
      exact Submodule.add_mem_sup hf_min hk_def
    · intro k hk
      obtain ⟨c₁, c₂, rfl⟩ := hdecomp0 hk
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu1_mem) (Submodule.smul_mem _ _ hu2_mem)
  have hu1_0_ne : (slTwoLCU1 h v₁ v₂ 0 : SLHilbert a b r) ≠ 0 := by
    intro h0
    have h0' : slTwoLCU1 h v₁ v₂ 0 = 0 := Subtype.ext h0
    rw [h0', bcVal1Right_zero] at h1R0
    exact zero_ne_one h1R0
  obtain ⟨hKrein, hspec_imp⟩ := isKreinVonNeumannExtension_of_domain_eq_sup_ker
    (dense_slMinOp_domain h) (slMinOp_isFormalAdjoint h) hmin_pos
    (slMinOp_le_slCoupledExt hv.1 0 R_K) (isSelfAdjoint_slCoupledExt hv.1 0 R_K) hdom_eq
  have h0_spec : (0 : ℂ) ∈ (slCoupledExt h v₁ v₂ 0 R_K).spectrum :=
    hspec_imp ⟨(slTwoLCU1 h v₁ v₂ 0 : SLHilbert a b r),
      (mem_and_decomp_deficiencySubspace_slTwoLC hv.1 h0_res).1, hu1_0_ne⟩
  have hK_formula (z : ℂ) : slTwoLCKCoupledMat h v₁ v₂ 0 R_K z =
      !![slTwoLCU1PrimeB h v₁ v₂ z - slTwoLCU1PrimeB h v₁ v₂ 0,
          slTwoLCU1PrimeA h v₁ v₂ 0 - slTwoLCU1PrimeA h v₁ v₂ z;
         slTwoLCU2PrimeB h v₁ v₂ z - slTwoLCU2PrimeB h v₁ v₂ 0,
          slTwoLCU2PrimeA h v₁ v₂ 0 - slTwoLCU2PrimeA h v₁ v₂ z] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, slTwoLCKCoupledMat, R_K, M, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_one, hu1a_c, hu1b_c, hu2a_c]
    · field_simp [hu1a0_ne]; ring
    · field_simp [hu1a0_ne]
    · rw [hrel0_c]; field_simp [hu1a0_ne]; ring
    · field_simp [hu1a0_ne]
  exact ⟨R_K, hRK01, rfl, hKrein, h0_spec, hK_formula,
    fun z hz₀ hz_rk ↦ (isUnit_slTwoLCKCoupledMat hv.1 hRK01 hz₀ hz_rk).1⟩

end TwoLimitCircleDonoghue

end Papers.arxiv_2110_15913
