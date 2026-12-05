module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.AlmostSureConvergence

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Schur-Complement Projected Inverse, Martingale Concentration, and Preconditioner Convergence

Auxiliary deterministic and probabilistic infrastructure for the almost sure rates of convergence
(`theo:asrates`) in *A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal
transport* (`arXiv:2107.05291`):

1. **Schur-complement projected inverse and resolvent identity**: for any positive definite matrix
   `A`, `P_J A⁻¹ P_J` is the exact Moore–Penrose inverse of the Schur complement
   `schurProjMat A = P_J A P_J - a⁻¹ b bᵀ`, yielding the algebraic resolvent identity
   `P_J A⁻¹ P_J - G_*⁻ = G_*⁻ (G_* - schurProjMat A) (P_J A⁻¹ P_J)` whenever
   `0 < orthLambdaMin G_*`.
2. **Spectral square-root identities and subspace contraction**:
   `CFC.sqrt G * CFC.sqrt G⁻ = P_J`, `CFC.sqrt G * G⁻ = CFC.sqrt G⁻`, and the one-step linear
   contraction `‖w - n⁻¹ Γ_* w‖ ≤ (1 - ρ' / n) ‖w‖` on `vJOrth J`.
3. **Scalar and Euclidean Freedman `O(√(n log n))` tail bounds**: anytime pathwise concentration
   without assuming `[StandardBorelSpace Ω]`, via stopped martingales,
   `Martingale.measureReal_exists_abs_ge_and_predictableQuadVariation_le`, and Borel–Cantelli.
4. **Almost sure convergence `P_J S̄_n⁻¹ P_J → G_*⁻`**: obtained directly from `S̄_n → G_*`,
   deterministic regularization bounds on `(1 + R_n) *ᵥ v_J`, and the Schur resolvent identity.

## Source correspondence

* Section 3.2 (`theo:asrates`) and Section 6.2 of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Subspace Dimension, Schur-Complement Projected Inverse, and Spectral Roots -/

section MatrixAlgebra

theorem two_le_of_orthLambdaMin_pos {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : 0 < orthLambdaMin A) : 2 ≤ J := by
  by_contra hlt
  have hempty : {v : EuclideanSpace ℝ (Fin J) | v ∈ vJOrth J ∧ v ≠ 0} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hv
    have hJ : J = 0 ∨ J = 1 := by omega
    rcases hJ with rfl | rfl
    · exact Subsingleton.elim v 0
    · have hsum := (mem_vJOrth_iff zero_lt_one v).mp hv
      ext i
      fin_cases i
      simpa using hsum
  have h0 : orthLambdaMin A = 0 := by
    rw [orthLambdaMin_def, hempty, Set.image_empty, Real.sInf_empty]
  linarith

/-- Schur-complement projection `P_J A P_J - a⁻¹ b bᵀ` where `a = v_Jᵀ A v_J` and
`b = P_J A v_J`, whose Moore–Penrose inverse is `P_J A⁻¹ P_J`. -/
noncomputable def schurProjMat {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  let a := (vJ J).ofLp ⬝ᵥ A.mulVec (vJ J).ofLp
  let b := (projJ J).mulVec (A.mulVec (vJ J).ofLp)
  projJ J * A * projJ J - a⁻¹ • Matrix.vecMulVec b b

theorem schurProjMat_def {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    schurProjMat A =
      projJ J * A * projJ J -
        ((vJ J).ofLp ⬝ᵥ A.mulVec (vJ J).ofLp)⁻¹ •
          Matrix.vecMulVec ((projJ J).mulVec (A.mulVec (vJ J).ofLp))
            ((projJ J).mulVec (A.mulVec (vJ J).ofLp)) := rfl

private lemma dotProduct_vJ_ofLp_self {J : ℕ} (hJ : 0 < J) :
    (vJ J).ofLp ⬝ᵥ (vJ J).ofLp = 1 := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
    inner_vJ_self hJ

private lemma vecMulVec_mul_mat {J : ℕ} (x y : Fin J → ℝ) (M : Matrix (Fin J) (Fin J) ℝ) :
    Matrix.vecMulVec x y * M = Matrix.vecMulVec x (Mᵀ.mulVec y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mat_mul_vecMulVec {J : ℕ} (M : Matrix (Fin J) (Fin J) ℝ) (x y : Fin J → ℝ) :
    M * Matrix.vecMulVec x y = Matrix.vecMulVec (M.mulVec x) y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact Schur-complement inverse identity: `(schurProjMat A) * (P_J A⁻¹ P_J) = P_J` for any
positive definite matrix `A` when `0 < J`. -/
theorem schurProjMat_mul_proj_inv {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosDef) :
    schurProjMat A * (projJ J * A⁻¹ * projJ J) = projJ J := by
  set u := (vJ J).ofLp
  set Q := projJ J
  set a := u ⬝ᵥ A.mulVec u
  set b := Q.mulVec (A.mulVec u)
  set C := Q * A⁻¹ * Q
  have hu1 : u ⬝ᵥ u = 1 := dotProduct_vJ_ofLp_self hJ
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu1
  have ha_pos : 0 < a := hA.re_dotProduct_pos hu0
  have hQ_idem : Q * Q = Q := projJ_mul_projJ hJ
  have hQ_tr : Qᵀ = Q := projJ_transpose
  have hA_tr : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hQ_sub : Q = 1 - Matrix.vecMulVec u u := projJ_def J
  have hQu : Q.mulVec u = 0 := projJ_mulVec_vJ hJ
  have hQA_C : (Q * A * Q) * C = Q - Matrix.vecMulVec b u * (A⁻¹ * Q) := by
    calc (Q * A * Q) * C
        = Q * A * (Q * (Q * (A⁻¹ * Q))) := by simp only [C, Matrix.mul_assoc]
      _ = Q * A * Q * (A⁻¹ * Q) := by
          rw [← Matrix.mul_assoc Q Q _, hQ_idem]
          simp only [Matrix.mul_assoc]
      _ = Q * A * (1 - Matrix.vecMulVec u u) * (A⁻¹ * Q) := by rw [← hQ_sub]
      _ = (Q * (A * A⁻¹) * Q) - (Q * A * Matrix.vecMulVec u u) * (A⁻¹ * Q) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Q - Matrix.vecMulVec b u * (A⁻¹ * Q) := by
          rw [hAAinv, Matrix.mul_one, hQ_idem, Matrix.mul_assoc Q A (Matrix.vecMulVec u u),
            mat_mul_vecMulVec A u u, mat_mul_vecMulVec Q (A.mulVec u) u]
  have huAC_left : Matrix.vecMulVec u b * C =
      Matrix.vecMulVec u (A.mulVec u) * C := by
    have hQC : Q * C = C := by simp only [C, ← Matrix.mul_assoc, hQ_idem]
    calc Matrix.vecMulVec u b * C
        = Matrix.vecMulVec u (Qᵀ.mulVec (A.mulVec u)) * C := by rw [hQ_tr]
      _ = (Matrix.vecMulVec u (A.mulVec u) * Q) * C := by rw [← vecMulVec_mul_mat]
      _ = Matrix.vecMulVec u (A.mulVec u) * C := by rw [Matrix.mul_assoc, hQC]
  have huAC_right : Matrix.vecMulVec u (A.mulVec u) * C =
      -(a • Matrix.vecMulVec u u) * (A⁻¹ * Q) := by
    calc Matrix.vecMulVec u (A.mulVec u) * C
        = (Matrix.vecMulVec u u * A) * (Q * (A⁻¹ * Q)) := by
          rw [vecMulVec_mul_mat u u A, hA_tr]
          simp only [C, Matrix.mul_assoc]
      _ = Matrix.vecMulVec u u * A * (1 - Matrix.vecMulVec u u) * (A⁻¹ * Q) := by
          rw [← hQ_sub]; simp only [Matrix.mul_assoc]
      _ = (Matrix.vecMulVec u u * (A * A⁻¹) * Q) -
            (Matrix.vecMulVec u u * (A * Matrix.vecMulVec u u)) * (A⁻¹ * Q) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Matrix.vecMulVec u (Qᵀ.mulVec u) -
            (Matrix.vecMulVec u u * Matrix.vecMulVec (A.mulVec u) u) * (A⁻¹ * Q) := by
          rw [hAAinv, Matrix.mul_one, vecMulVec_mul_mat, mat_mul_vecMulVec]
      _ = -(a • Matrix.vecMulVec u u) * (A⁻¹ * Q) := by
          rw [hQ_tr, hQu, Matrix.vecMulVec_mul_vecMulVec]
          simp [a]
  have hrel : Matrix.vecMulVec b b * C = -(a • (Matrix.vecMulVec b u * (A⁻¹ * Q))) := by
    have hbb : Matrix.vecMulVec b b = Matrix.vecMulVec b u * Matrix.vecMulVec u b := by
      rw [Matrix.vecMulVec_mul_vecMulVec, hu1, one_smul]
    calc Matrix.vecMulVec b b * C
        = (Matrix.vecMulVec b u * Matrix.vecMulVec u b) * C := by rw [hbb]
      _ = Matrix.vecMulVec b u * (Matrix.vecMulVec u b * C) := Matrix.mul_assoc _ _ _
      _ = Matrix.vecMulVec b u * (-(a • Matrix.vecMulVec u u) * (A⁻¹ * Q)) := by
          rw [huAC_left, huAC_right]
      _ = -(a • ((Matrix.vecMulVec b u * Matrix.vecMulVec u u) * (A⁻¹ * Q))) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = -(a • (Matrix.vecMulVec b u * (A⁻¹ * Q))) := by
          rw [Matrix.vecMulVec_mul_vecMulVec, hu1, one_smul]
  have hbu_eq : Matrix.vecMulVec b u * (A⁻¹ * Q) = -(a⁻¹ • (Matrix.vecMulVec b b * C)) := by
    have h1 := congrArg (fun M : Matrix (Fin J) (Fin J) ℝ ↦ a⁻¹ • M) hrel
    rw [smul_neg, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul] at h1
    have h2 := congrArg Neg.neg h1
    rw [neg_neg] at h2
    exact h2.symm
  rw [schurProjMat_def]
  change (Q * A * Q - a⁻¹ • Matrix.vecMulVec b b) * C = Q
  rw [Matrix.sub_mul, hQA_C, Matrix.smul_mul, hbu_eq]
  abel

/-- **Schur resolvent identity**: for `A` positive definite and `G` positive semidefinite with
`G *ᵥ v_J = 0` and `0 < orthLambdaMin G`,
`P_J A⁻¹ P_J - G⁻ = G⁻ (G - schurProjMat A) (P_J A⁻¹ P_J)`. -/
theorem proj_inv_sub_pinv_eq {J : ℕ} {A G : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosDef) (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G) :
    projJ J * A⁻¹ * projJ J - G.covariancePseudoInverse =
      G.covariancePseudoInverse * (G - schurProjMat A) * (projJ J * A⁻¹ * projJ J) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  set C := projJ J * A⁻¹ * projJ J
  have hMC : schurProjMat A * C = projJ J := schurProjMat_mul_proj_inv hJ hA
  have hGGinv : G.covariancePseudoInverse * G = projJ J := by
    rw [← (commute_covariancePseudoInverse G).eq]
    exact mul_covariancePseudoInverse_eq_projJ_of_pos hJ2 hG hGv hGpos
  have hGinvP : G.covariancePseudoInverse * projJ J = G.covariancePseudoInverse :=
    covariancePseudoInverse_mul_projJ hG.isHermitian hGv
  have hPC : projJ J * C = C := by
    simp only [C, ← Matrix.mul_assoc, projJ_mul_projJ hJ]
  refine Eq.symm ?_
  calc G.covariancePseudoInverse * (G - schurProjMat A) * C
      = G.covariancePseudoInverse * (G * C - schurProjMat A * C) := by
        rw [Matrix.mul_assoc, Matrix.sub_mul]
    _ = (G.covariancePseudoInverse * G) * C -
          G.covariancePseudoInverse * (schurProjMat A * C) := by
        rw [Matrix.mul_sub, Matrix.mul_assoc]
    _ = projJ J * C - G.covariancePseudoInverse * projJ J := by rw [hGGinv, hMC]
    _ = C - G.covariancePseudoInverse := by rw [hPC, hGinvP]

private lemma cfc_sqrt_commute {J : ℕ} {A B : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) (hAB : A * B = B * A) :
    CFC.sqrt A * B = B * CFC.sqrt A := by
  classical
  have hsqrt : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt (a := A) (ha := hA.nonneg), cfcₙ_eq_cfc]
  rw [hsqrt]
  exact hA.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian hAB Real.sqrt

/-- `(CFC.sqrt G) *ᵥ v_J = 0` for any PSD matrix `G` with `G *ᵥ v_J = 0`. -/
theorem cfc_sqrt_mulVec_vJ {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) :
    (CFC.sqrt G).mulVec (vJ J).ofLp = 0 := by
  rw [mulVec_vJ_eq_zero_iff_toEuclideanLin]
  have hsqrt_psd : (CFC.sqrt G).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hmul : (CFC.sqrt G)ᴴ * 1 * CFC.sqrt G = G := by
    rw [Matrix.mul_one, hsqrt_psd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hnorm : ‖(CFC.sqrt G).toEuclideanLin (vJ J)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, show ⟪(CFC.sqrt G).toEuclideanLin (vJ J),
        (CFC.sqrt G).toEuclideanLin (vJ J)⟫_ℝ = ⟪(CFC.sqrt G).toEuclideanLin (vJ J),
        (1 : Matrix (Fin J) (Fin J) ℝ).toEuclideanLin ((CFC.sqrt G).toEuclideanLin (vJ J))⟫_ℝ
      by simp, Matrix.inner_toEuclideanLin_toEuclideanLin, hmul,
      (mulVec_vJ_eq_zero_iff_toEuclideanLin G).mp hGv, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

theorem projJ_mul_cfc_sqrt {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) :
    projJ J * CFC.sqrt G = CFC.sqrt G :=
  projJ_mul_eq_self_of_isHermitian (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
    (cfc_sqrt_mulVec_vJ hG hGv)

theorem cfc_sqrt_mul_projJ {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) :
    CFC.sqrt G * projJ J = CFC.sqrt G :=
  mul_projJ_eq_self_of_mulVec_vJ (cfc_sqrt_mulVec_vJ hG hGv)

/-- `CFC.sqrt G * CFC.sqrt G⁻ = P_J` for PSD `G` with `G *ᵥ v_J = 0` and `0 < orthLambdaMin G`. -/
theorem cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGpos : 0 < orthLambdaMin G) :
    CFC.sqrt G * CFC.sqrt G.covariancePseudoInverse = projJ J := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  set S₁ := CFC.sqrt G
  set S₂ := CFC.sqrt G.covariancePseudoInverse
  have hS1_psd : S₁.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hS2_psd : S₂.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hS1_Ginv : S₁ * G.covariancePseudoInverse = G.covariancePseudoInverse * S₁ :=
    cfc_sqrt_commute hG (commute_covariancePseudoInverse G).eq
  have hS1_S2 : S₁ * S₂ = S₂ * S₁ :=
    (cfc_sqrt_commute (posSemidef_covariancePseudoInverse G) hS1_Ginv.symm).symm
  have hB_psd : (S₁ * S₂).PosSemidef := by
    set R := CFC.sqrt S₁
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
    have hR_S2 : R * S₂ = S₂ * R := cfc_sqrt_commute hS1_psd (by rw [hS1_S2])
    have heq : Rᴴ * S₂ * R = S₁ * S₂ := by
      rw [hR_psd.isHermitian.eq, Matrix.mul_assoc, ← hR_S2, ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self S₁ hS1_psd.nonneg]
    rw [← heq]
    exact hS2_psd.conjTranspose_mul_mul_same R
  have hsq : (S₁ * S₂) * (S₁ * S₂) = projJ J := by
    calc (S₁ * S₂) * (S₁ * S₂) = S₁ * (S₂ * S₁) * S₂ := by simp only [Matrix.mul_assoc]
      _ = S₁ * (S₁ * S₂) * S₂ := by rw [hS1_S2]
      _ = (S₁ * S₁) * (S₂ * S₂) := by simp only [Matrix.mul_assoc]
      _ = G * G.covariancePseudoInverse := by
          rw [CFC.sqrt_mul_sqrt_self G hG.nonneg,
            CFC.sqrt_mul_sqrt_self G.covariancePseudoInverse
              (posSemidef_covariancePseudoInverse G).nonneg]
      _ = projJ J := mul_covariancePseudoInverse_eq_projJ_of_pos hJ2 hG hGv hGpos
  have hB_nonneg : 0 ≤ S₁ * S₂ := Matrix.nonneg_iff_posSemidef.mpr hB_psd
  have hQ_nonneg : 0 ≤ projJ J := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_projJ hJ)
  rw [← CFC.sqrt_unique hsq hB_nonneg,
    CFC.sqrt_unique (projJ_mul_projJ hJ) hQ_nonneg]

/-- `CFC.sqrt G⁻ * CFC.sqrt G = P_J` for PSD `G` with `G *ᵥ v_J = 0` and `0 < orthLambdaMin G`. -/
theorem cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGpos : 0 < orthLambdaMin G) :
    CFC.sqrt G.covariancePseudoInverse * CFC.sqrt G = projJ J := by
  have hS1_Ginv : CFC.sqrt G * G.covariancePseudoInverse = G.covariancePseudoInverse * CFC.sqrt G :=
    cfc_sqrt_commute hG (commute_covariancePseudoInverse G).eq
  have hcomm : CFC.sqrt G.covariancePseudoInverse * CFC.sqrt G =
      CFC.sqrt G * CFC.sqrt G.covariancePseudoInverse :=
    cfc_sqrt_commute (posSemidef_covariancePseudoInverse G) hS1_Ginv.symm
  rw [hcomm]
  exact cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse hG hGv hGpos

/-- `CFC.sqrt G * G⁻ = CFC.sqrt G⁻` for PSD `G` with `G *ᵥ v_J = 0` and `0 < orthLambdaMin G`. -/
theorem cfc_sqrt_mul_covariancePseudoInverse {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGpos : 0 < orthLambdaMin G) :
    CFC.sqrt G * G.covariancePseudoInverse = CFC.sqrt G.covariancePseudoInverse := by
  calc CFC.sqrt G * G.covariancePseudoInverse
      = CFC.sqrt G * (CFC.sqrt G.covariancePseudoInverse * CFC.sqrt G.covariancePseudoInverse) := by
        rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_covariancePseudoInverse G).nonneg]
    _ = (CFC.sqrt G * CFC.sqrt G.covariancePseudoInverse) * CFC.sqrt G.covariancePseudoInverse := by
        rw [Matrix.mul_assoc]
    _ = projJ J * CFC.sqrt G.covariancePseudoInverse := by
        rw [cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse hG hGv hGpos]
    _ = CFC.sqrt G.covariancePseudoInverse :=
        projJ_mul_cfc_sqrt_covariancePseudoInverse hG.isHermitian hGv

/-- `CFC.sqrt G * G⁻ * H * CFC.sqrt G⁻ = gammaMatrix G H`. -/
theorem cfc_sqrt_mul_pinv_mul_mul_cfc_sqrt_pinv {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ}
    (H : Matrix (Fin J) (Fin J) ℝ) (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G) :
    CFC.sqrt G * G.covariancePseudoInverse * H * CFC.sqrt G.covariancePseudoInverse =
      gammaMatrix G H := by
  rw [cfc_sqrt_mul_covariancePseudoInverse hG hGv hGpos, gammaMatrix_def]

/-- Orthogonal-subspace contraction `‖w - n⁻¹ Γ w‖ ≤ (1 - ρ' / n) ‖w‖` for PSD `Γ`,
`w ∈ vJOrth J`, `0 ≤ ρ' ≤ orthLambdaMin Γ`, and sufficiently large `n`. -/
theorem norm_sub_inv_smul_toEuclideanLin_le {J : ℕ} (hJ : 0 < J) {Γ : Matrix (Fin J) (Fin J) ℝ}
    (hΓ : Γ.PosSemidef) {ρ' : ℝ} (_hρ'_nn : 0 ≤ ρ') (hρ'_lt : ρ' < orthLambdaMin Γ)
    {n : ℕ} (hn1 : (eigMax Γ) ^ 2 ≤ 2 * (orthLambdaMin Γ - ρ') * (n : ℝ))
    (hn2 : ρ' ≤ (n : ℝ)) (hn_pos : 0 < n)
    {w : EuclideanSpace ℝ (Fin J)} (hw : w ∈ vJOrth J) :
    ‖w - (n : ℝ)⁻¹ • Γ.toEuclideanLin w‖ ≤ (1 - ρ' / (n : ℝ)) * ‖w‖ := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h1m_nn : 0 ≤ 1 - ρ' / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_r).mpr hn2)
  have hsq : ‖w - (n : ℝ)⁻¹ • Γ.toEuclideanLin w‖ ^ 2 ≤ ((1 - ρ' / (n : ℝ)) * ‖w‖) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn_r.le), mul_pow]
    have hray : orthLambdaMin Γ * ‖w‖ ^ 2 ≤ ⟪w, Γ.toEuclideanLin w⟫_ℝ :=
      orthLambdaMin_mul_norm_sq_le Γ hw
    have hnorm : ‖Γ.toEuclideanLin w‖ ^ 2 ≤ (eigMax Γ) ^ 2 * ‖w‖ ^ 2 := by
      have h1 := norm_mulVec_le_eigMax_mul hJ hΓ w
      have heig_nn : 0 ≤ eigMax Γ := eigMax_nonneg_of_posSemidef hJ hΓ
      calc ‖Γ.toEuclideanLin w‖ ^ 2 ≤ (eigMax Γ * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (eigMax Γ) ^ 2 * ‖w‖ ^ 2 := by ring
    have hquad_le : -(2 * ((n : ℝ)⁻¹ * ⟪w, Γ.toEuclideanLin w⟫_ℝ)) ≤
        -2 * (n : ℝ)⁻¹ * orthLambdaMin Γ * ‖w‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hray (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)
      linarith
    have h2 : ((n : ℝ)⁻¹) ^ 2 * (eigMax Γ) ^ 2 ≤
        ((n : ℝ)⁻¹) ^ 2 * (2 * (orthLambdaMin Γ - ρ') * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hn1 (sq_nonneg _)
    have hcoeff : 1 - 2 * (n : ℝ)⁻¹ * orthLambdaMin Γ + ((n : ℝ)⁻¹) ^ 2 * (eigMax Γ) ^ 2 ≤
        (1 - ρ' / (n : ℝ)) ^ 2 := by
      have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ * (2 * (orthLambdaMin Γ - ρ') * (n : ℝ)) := by
        have := hρ'_lt.le
        positivity
      have hid1 : ((n : ℝ)⁻¹) ^ 2 * (2 * (orthLambdaMin Γ - ρ') * (n : ℝ)) =
          2 * (n : ℝ)⁻¹ * (orthLambdaMin Γ - ρ') := by field_simp [hn_r.ne']
      have hid2 : (1 - ρ' / (n : ℝ)) ^ 2 =
          1 - 2 * (n : ℝ)⁻¹ * ρ' + (ρ' / (n : ℝ)) ^ 2 := by ring
      have hrp : 0 ≤ (ρ' / (n : ℝ)) ^ 2 := sq_nonneg _
      linarith
    calc ‖w‖ ^ 2 - 2 * ((n : ℝ)⁻¹ * ⟪w, Γ.toEuclideanLin w⟫_ℝ) +
          ((n : ℝ)⁻¹) ^ 2 * ‖Γ.toEuclideanLin w‖ ^ 2
        ≤ ‖w‖ ^ 2 - 2 * (n : ℝ)⁻¹ * orthLambdaMin Γ * ‖w‖ ^ 2 +
            ((n : ℝ)⁻¹) ^ 2 * ((eigMax Γ) ^ 2 * ‖w‖ ^ 2) := by
          linarith [hquad_le, mul_le_mul_of_nonneg_left hnorm (sq_nonneg ((n : ℝ)⁻¹))]
      _ = (1 - 2 * (n : ℝ)⁻¹ * orthLambdaMin Γ + ((n : ℝ)⁻¹) ^ 2 * (eigMax Γ) ^ 2) *
            ‖w‖ ^ 2 := by ring
      _ ≤ (1 - ρ' / (n : ℝ)) ^ 2 * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = ((1 - ρ' / (n : ℝ)) * ‖w‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1m_nn (norm_nonneg _))).mp hsq

end MatrixAlgebra

/-! ### 2. Frobenius & `ℓ²` Operator Norm Bridge Helpers -/

section L2Helpers

open scoped Matrix.Norms.L2Operator

theorem l2_opNorm_eq_eigMax_of_posSemidef {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) : ‖A‖ = eigMax A := by
  have heig_nn : 0 ≤ eigMax A := eigMax_nonneg_of_posSemidef hJ hA
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_le_of_isHermitian_inner_le hA.isHermitian heig_nn fun u ↦ ?_
    rw [abs_of_nonneg (by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA.re_dotProduct_nonneg u.ofLp)]
    exact rayleigh_le_eigMax A u
  · obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ A
    rw [← hveq]
    calc ⟪v, A.toEuclideanLin v⟫_ℝ ≤ |⟪v, A.toEuclideanLin v⟫_ℝ| := le_abs_self _
      _ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := by
          gcongr
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.l2_opNorm_toEuclideanCLM] using
            A.l2_opNorm_mulVec v
      _ = ‖A‖ := by simp [hv1]

theorem l2_opNorm_le_sqrt_sum_sq {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanCLM (n := Fin J) (𝕜 := ℝ) A) x‖ ^ 2 ≤
      (∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2) * ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) x.ofLp
  have hnonneg : 0 ≤ ∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq' : ‖(Matrix.toEuclideanCLM (n := Fin J) (𝕜 := ℝ) A) x‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq'

theorem sqrt_sum_sq_le_sqrt_mul_l2_opNorm {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2) ≤ Real.sqrt J * ‖A‖ := by
  have htr_eq : (Aᴴ * A).trace = ∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, ← sq]
    exact Finset.sum_comm
  have htr_le : (Aᴴ * A).trace ≤ (J : ℝ) * ‖Aᴴ * A‖ := by
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (Aᴴ * A)
    simp only [Fintype.card_fin, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hnorm_sq : ‖Aᴴ * A‖ ≤ ‖A‖ ^ 2 := by
    calc ‖Aᴴ * A‖ ≤ ‖Aᴴ‖ * ‖A‖ := norm_mul_le _ _
      _ = ‖A‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
  have hsum_sq : ∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2 ≤ (J : ℝ) * ‖A‖ ^ 2 := by
    rw [← htr_eq]
    exact htr_le.trans (mul_le_mul_of_nonneg_left hnorm_sq (Nat.cast_nonneg J))
  calc Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2)
      ≤ Real.sqrt ((J : ℝ) * ‖A‖ ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt J * ‖A‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg J), Real.sqrt_sq (norm_nonneg _)]

theorem l2_toEuclideanLin_le_sqrt_sum_sq {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    ‖A.toEuclideanLin v‖ ≤ Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2) * ‖v‖ := by
  have hop : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.l2_opNorm_toEuclideanCLM] using
      A.l2_opNorm_mulVec v
  exact hop.trans (mul_le_mul_of_nonneg_right (l2_opNorm_le_sqrt_sum_sq A) (norm_nonneg v))

theorem l2_opNorm_schur_resolvent_le {J : ℕ} (hJ : 0 < J) {A G : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosDef) (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G)
    (hsmall : Real.sqrt (∑ i : Fin J, ∑ j : Fin J, ((G - schurProjMat A) i j) ^ 2) ≤
      (2 * (eigMax G.covariancePseudoInverse + 1))⁻¹) :
    eigMax (projJ J * A⁻¹ * projJ J) ≤ 2 * eigMax G.covariancePseudoInverse := by
  set C := projJ J * A⁻¹ * projJ J
  have hC_psd : C.PosSemidef := by
    have heq : C = (projJ J)ᴴ * A⁻¹ * projJ J := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
    rw [heq]; exact hA.inv.posSemidef.conjTranspose_mul_mul_same (projJ J)
  have hGinv_psd : G.covariancePseudoInverse.PosSemidef := posSemidef_covariancePseudoInverse G
  have hres := proj_inv_sub_pinv_eq hA hG hGv hGpos
  have hM_le : ‖G - schurProjMat A‖ ≤ (2 * (eigMax G.covariancePseudoInverse + 1))⁻¹ :=
    (l2_opNorm_le_sqrt_sum_sq _).trans hsmall
  have hGinv_norm : ‖G.covariancePseudoInverse‖ = eigMax G.covariancePseudoInverse :=
    l2_opNorm_eq_eigMax_of_posSemidef hJ hGinv_psd
  have hC_norm : ‖C‖ = eigMax C := l2_opNorm_eq_eigMax_of_posSemidef hJ hC_psd
  have heig_nn : 0 ≤ eigMax G.covariancePseudoInverse := eigMax_nonneg_of_posSemidef hJ hGinv_psd
  have hhalf : ‖G.covariancePseudoInverse‖ * ‖G - schurProjMat A‖ ≤ 1 / 2 := by
    rw [hGinv_norm]
    calc eigMax G.covariancePseudoInverse * ‖G - schurProjMat A‖
        ≤ eigMax G.covariancePseudoInverse * (2 * (eigMax G.covariancePseudoInverse + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hM_le heig_nn
      _ ≤ (eigMax G.covariancePseudoInverse + 1) *
            (2 * (eigMax G.covariancePseudoInverse + 1))⁻¹ := by
          gcongr; linarith
      _ = 1 / 2 := by
          have hpos : 0 < eigMax G.covariancePseudoInverse + 1 := by linarith
          field_simp [hpos.ne']
  have htri : ‖C‖ ≤ ‖G.covariancePseudoInverse‖ +
      ‖G.covariancePseudoInverse‖ * ‖G - schurProjMat A‖ * ‖C‖ := by
    calc ‖C‖ = ‖G.covariancePseudoInverse + (C - G.covariancePseudoInverse)‖ := by abel_nf
      _ ≤ ‖G.covariancePseudoInverse‖ + ‖C - G.covariancePseudoInverse‖ := norm_add_le _ _
      _ = ‖G.covariancePseudoInverse‖ +
            ‖G.covariancePseudoInverse * (G - schurProjMat A) * C‖ := by rw [hres]
      _ ≤ ‖G.covariancePseudoInverse‖ +
            ‖G.covariancePseudoInverse * (G - schurProjMat A)‖ * ‖C‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ ‖G.covariancePseudoInverse‖ +
            (‖G.covariancePseudoInverse‖ * ‖G - schurProjMat A‖) * ‖C‖ := by
          gcongr; exact norm_mul_le _ _
  have hmul : ‖G.covariancePseudoInverse‖ * ‖G - schurProjMat A‖ * ‖C‖ ≤ (1 / 2) * ‖C‖ :=
    mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
  rw [hC_norm, hGinv_norm] at htri hmul
  linarith

end L2Helpers

section FrobeniusHelpers

open scoped Matrix.Norms.Frobenius

theorem frobenius_norm_eq_sqrt_sum_sq {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    ‖A‖ = Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs]

theorem frobenius_norm_vecMulVec_self {J : ℕ} (b : EuclideanSpace ℝ (Fin J)) :
    ‖Matrix.vecMulVec b.ofLp b.ofLp‖ = ‖b‖ ^ 2 := by
  rw [frobenius_norm_eq_sqrt_sum_sq, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin J, ∑ j : Fin J, (Matrix.vecMulVec b.ofLp b.ofLp i j) ^ 2 =
      (∑ i : Fin J, ‖b.ofLp i‖ ^ 2) ^ 2 := by
    calc ∑ i : Fin J, ∑ j : Fin J, (Matrix.vecMulVec b.ofLp b.ofLp i j) ^ 2
        = ∑ i : Fin J, (b.ofLp i ^ 2 * ∑ j : Fin J, b.ofLp j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc ∑ j : Fin J, (Matrix.vecMulVec b.ofLp b.ofLp i j) ^ 2
              = ∑ j : Fin J, b.ofLp i ^ 2 * b.ofLp j ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.vecMulVec_apply, mul_pow]
            _ = b.ofLp i ^ 2 * ∑ j : Fin J, b.ofLp j ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (∑ i : Fin J, b.ofLp i ^ 2) * ∑ j : Fin J, b.ofLp j ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin J, ‖b.ofLp i‖ ^ 2) ^ 2 := by simp [Real.norm_eq_abs, sq]
  rw [hsum]
  exact Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem frobenius_norm_one_le {J : ℕ} : ‖(1 : Matrix (Fin J) (Fin J) ℝ)‖ = Real.sqrt J := by
  have h := congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := Fin J) (α := ℝ))
  simpa [Fintype.card_fin] using h

theorem frobenius_norm_toEuclideanLin_le {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [frobenius_norm_eq_sqrt_sum_sq]
  exact l2_toEuclideanLin_le_sqrt_sum_sq A v

theorem frobenius_norm_le_sqrt_mul_eigMax_of_posSemidef {J : ℕ} (hJ : 0 < J)
    {A : Matrix (Fin J) (Fin J) ℝ} (hA : A.PosSemidef) :
    ‖A‖ ≤ Real.sqrt J * eigMax A := by
  rw [frobenius_norm_eq_sqrt_sum_sq]
  open scoped Matrix.Norms.L2Operator in
  simpa only [l2_opNorm_eq_eigMax_of_posSemidef hJ hA] using sqrt_sum_sq_le_sqrt_mul_l2_opNorm A

theorem eigMax_proj_inv_le_of_frobenius_small {J : ℕ} (hJ : 0 < J) {A G : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosDef) (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G)
    (hsmall : ‖G - schurProjMat A‖ ≤ (2 * (eigMax G.covariancePseudoInverse + 1))⁻¹) :
    eigMax (projJ J * A⁻¹ * projJ J) ≤ 2 * eigMax G.covariancePseudoInverse := by
  rw [frobenius_norm_eq_sqrt_sum_sq] at hsmall
  exact l2_opNorm_schur_resolvent_le hJ hA hG hGv hGpos hsmall

end FrobeniusHelpers

/-! ### 3. Scalar & Euclidean Freedman Concentration (`O(√(n log n))`) -/

section FreedmanRates

private lemma freedman_quantile_le_scalar {R v Λ : ℝ} (hR : 0 ≤ R) (hv : 0 < v) (hΛ : 0 ≤ Λ) :
    Λ ≤ ((Real.sqrt (2 * v * Λ) + (2 / 3) * R * Λ) ^ 2 / 2) /
      (v + R * (Real.sqrt (2 * v * Λ) + (2 / 3) * R * Λ) / 3) := by
  set s := Real.sqrt (2 * v * Λ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * v * Λ := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < v + R * (s + (2 / 3) * R * Λ) / 3)]
  have hdiff : (s + (2 / 3) * R * Λ) ^ 2 / 2 - Λ * (v + R * (s + (2 / 3) * R * Λ) / 3) =
      (1 / 3) * R * Λ * s := by
    linear_combination (1 / 2 : ℝ) * hs2
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 3) * R) hΛ) hs]

/-- Almost-sure `O(√((n+1) log(n+2)))` growth bound for partial sums of any uniformly bounded
scalar martingale difference sequence, without requiring `[StandardBorelSpace Ω]`. -/
theorem ae_abs_sum_range_le_sqrt_mul_log {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {ℱ : Filtration ℕ m0}
    {d : ℕ → Ω → ℝ} {R : ℝ} (_hR : 0 ≤ R)
    (hd_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_bdd : ∀ k ω, |d k ω| ≤ R)
    (hd_mean : ∀ k, μProb[d k | ℱ k] =ᵐ[μProb] 0) :
    ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ,
      |∑ k ∈ Finset.range n, d k ω| ≤ C * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hd_bdd0 : ∀ k ω, |d k ω| ≤ R₀ := fun k ω ↦ (hd_bdd k ω).trans (le_max_left R 1)
  let epsN : ℕ → ℝ := fun N ↦
    let v := (N : ℝ) * R₀ ^ 2
    let lam := 2 * Real.log (N : ℝ)
    Real.sqrt (2 * v * lam) + (2 / 3) * R₀ * lam
  let E : ℕ → Set Ω := fun N ↦
    if N < 2 then ∅ else {ω | epsN N ≤ |∑ k ∈ Finset.range N, d k ω|}
  have hE_meas : ∀ N, MeasurableSet (E N) := fun N ↦ by
    dsimp only [E]
    split_ifs with hN
    · exact MeasurableSet.empty
    · have hm : Measurable (fun ω ↦ |∑ k ∈ Finset.range N, d k ω|) :=
        (continuous_abs.comp_stronglyMeasurable (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
          (hd_meas k).mono (ℱ.le (k + 1)))).measurable
      exact measurableSet_le measurable_const hm
  have hE_prob : ∀ N : ℕ, μProb (E N) ≤ ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) := fun N ↦ by
    by_cases hN : N < 2
    · simp only [E, hN, ↓reduceIte, measure_empty, zero_le]
    have hN2 : 2 ≤ N := Nat.le_of_not_lt hN
    have hNpos : (0 : ℝ) < N := by positivity
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    let dN : ℕ → Ω → ℝ := fun k ω ↦ if k < N then d k ω else 0
    let MN : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, dN k ω
    have hMN_adp : StronglyAdapted ℱ MN := fun n ↦ by
      dsimp only [MN]
      refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      dsimp only [dN]
      split_ifs
      · exact (hd_meas k).mono (ℱ.mono hk1)
      · exact stronglyMeasurable_zero
    have hMN_bdd : ∀ k ω, |MN (k + 1) ω - MN k ω| ≤ R₀ := fun k ω ↦ by
      simp only [MN, Finset.sum_range_succ, add_sub_cancel_left]
      dsimp only [dN]
      split_ifs with hk
      · exact hd_bdd0 k ω
      · simpa using hR₀.le
    have hMN_int : ∀ n, Integrable (MN n) μProb := fun n ↦ by
      refine Integrable.of_bound ((hMN_adp n).mono (ℱ.le n)).aestronglyMeasurable
        ((n : ℝ) * R₀) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |∑ k ∈ Finset.range n, dN k ω| ≤ ∑ k ∈ Finset.range n, |dN k ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range n, R₀ := Finset.sum_le_sum fun k _ ↦ by
            dsimp only [dN]; split_ifs <;> [exact hd_bdd0 k ω; simpa using hR₀.le]
        _ = (n : ℝ) * R₀ := by simp
    have hMN_cond : ∀ k, μProb[MN (k + 1) - MN k | ℱ k] =ᵐ[μProb] 0 := fun k ↦ by
      have heq : MN (k + 1) - MN k = dN k := by
        ext ω; simp [MN, Finset.sum_range_succ]
      rw [heq]
      dsimp only [dN]
      split_ifs
      · exact hd_mean k
      · change μProb[(0 : Ω → ℝ) | ℱ k] =ᵐ[μProb] 0; simp
    have hMN_mart : Martingale MN ℱ μProb :=
      martingale_of_condExp_sub_eq_zero_nat hMN_adp hMN_int hMN_cond
    have hMN0 : MN 0 =ᵐ[μProb] 0 := ae_of_all _ fun _ ↦ by simp [MN]
    let v : ℝ := (N : ℝ) * R₀ ^ 2
    have hv : 0 < v := by positivity
    let lam : ℝ := 2 * Real.log (N : ℝ)
    have hlam : 0 ≤ lam := by positivity
    have hQV_le : ∀ᵐ ω ∂μProb, predictableQuadVariation MN ℱ μProb N ω ≤ v := by
      have hterm : ∀ k ∈ Finset.range N,
          μProb[fun ω' ↦ ‖MN (k + 1) ω' - MN k ω'‖ ^ 2 | ℱ k] =ᵐ[μProb]
            μProb[fun ω' ↦ (d k ω') ^ 2 | ℱ k] := fun k hk ↦ by
        refine condExp_congr_ae (ae_of_all _ fun ω' ↦ ?_)
        have hkN : k < N := Finset.mem_range.mp hk
        simp [MN, Finset.sum_range_succ, dN, hkN, Real.norm_eq_abs]
      have hle_R0 : ∀ k ∈ Finset.range N,
          ∀ᵐ ω ∂μProb, μProb[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω ≤ R₀ ^ 2 := fun k _ ↦ by
        have hd_int : Integrable (fun ω' ↦ (d k ω') ^ 2) μProb :=
          Integrable.of_bound (((hd_meas k).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable
            (R₀ ^ 2) (ae_of_all _ fun ω' ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd_bdd0 k ω') 2)
        have hcm := condExp_mono (m := ℱ k) hd_int (integrable_const (R₀ ^ 2))
          (ae_of_all _ fun ω' ↦ by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd_bdd0 k ω') 2)
        rwa [condExp_const (ℱ.le k)] at hcm
      filter_upwards [(ae_ball_iff (Finset.range N).countable_toSet).mpr hterm,
        (ae_ball_iff (Finset.range N).countable_toSet).mpr hle_R0] with ω h1 h2
      rw [predictableQuadVariation_def]
      calc ∑ k ∈ Finset.range N, μProb[fun ω' ↦ ‖MN (k + 1) ω' - MN k ω'‖ ^ 2 | ℱ k] ω
          = ∑ k ∈ Finset.range N, μProb[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω :=
            Finset.sum_congr rfl fun k hk ↦ h1 k hk
        _ ≤ ∑ _k ∈ Finset.range N, R₀ ^ 2 := Finset.sum_le_sum fun k hk ↦ h2 k hk
        _ = v := by simp [v]
    have hMN_eq : ∀ ω, MN N ω = ∑ k ∈ Finset.range N, d k ω := fun ω ↦
      Finset.sum_congr rfl fun k hk ↦ by simp [dN, Finset.mem_range.mp hk]
    have hsub : E N ≤ᵐ[μProb]
        {ω | ∃ n : ℕ, epsN N ≤ |MN n ω| ∧ predictableQuadVariation MN ℱ μProb n ω ≤ v} := by
      filter_upwards [hQV_le] with ω hq hmem
      simp only [E, hN, ↓reduceIte, Set.mem_ofPred_eq] at hmem
      exact ⟨N, by rwa [hMN_eq], hq⟩
    have heps_nn : 0 ≤ epsN N := by dsimp only [epsN]; positivity
    have hfreed := hMN_mart.measureReal_exists_abs_ge_and_predictableQuadVariation_le
      hMN0 hR₀.le (fun k ↦ ae_of_all _ (hMN_bdd k)) heps_nn hv
    have htail : μProb.real (E N) ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
      refine hfreed.trans ?_
      have hq := freedman_quantile_le_scalar hR₀.le hv hlam
      have hexp_le : Real.exp (-epsN N ^ 2 / (2 * (v + R₀ * epsN N / 3))) ≤
          Real.exp (-lam) := by
        rw [Real.exp_le_exp]
        have hdiv : -epsN N ^ 2 / (2 * (v + R₀ * epsN N / 3)) =
            -((epsN N ^ 2 / 2) / (v + R₀ * epsN N / 3)) := by field_simp
        rw [hdiv]
        exact neg_le_neg (by simpa [epsN, v, lam] using hq)
      have hexp_eq : Real.exp (-lam) = ((N : ℝ) ^ 2)⁻¹ := by
        dsimp only [lam]
        rw [show -(2 * Real.log (N : ℝ)) = Real.log ((N : ℝ) ^ (-2 : ℝ)) by
          rw [Real.log_rpow hNpos]; ring, Real.exp_log (Real.rpow_pos_of_pos hNpos _),
          Real.rpow_neg hNpos.le, Real.rpow_two]
      linarith [hexp_le]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μProb (E N))]
    exact ENNReal.ofReal_le_ofReal htail
  have hsum : Summable (fun N : ℕ ↦ 2 * ((N : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
  have hsum_top : (∑' N : ℕ, μProb (E N)) ≠ ∞ := by
    have hle : ∑' N : ℕ, μProb (E N) ≤ ∑' N : ℕ, ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) :=
      tsum_le_tsum hE_prob
    exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top hle
  filter_upwards [ae_eventually_notMem hsum_top] with ω hω_ev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω_ev
  let N₁ := max N₀ 2
  have heps_bound : ∀ n ≥ N₁, |∑ k ∈ Finset.range n, d k ω| ≤
      (4 * R₀) * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := fun n hn ↦ by
    have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
    have hnot : ω ∉ E n := hN₀ n ((le_max_left N₀ 2).trans hn)
    simp only [E, show ¬ (n < 2) by omega, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnot
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlog_le_n hlog_pos.le
    have hlog_sqrt : Real.log (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      (Real.le_sqrt_of_sq_le hlog_sq)
    have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hprod_mono : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2) :=
      mul_le_mul (by linarith) hlog_mono hlog_pos.le (by positivity)
    have hsqrt_mono : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) :=
      Real.sqrt_le_sqrt hprod_mono
    have h1 : Real.sqrt (2 * ((n : ℝ) * R₀ ^ 2) * (2 * Real.log (n : ℝ))) =
        (2 * R₀) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [show 2 * ((n : ℝ) * R₀ ^ 2) * (2 * Real.log (n : ℝ)) =
          (2 * R₀) ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h2 : epsN n ≤ (4 * R₀) * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
      dsimp only [epsN]
      rw [h1]
      calc (2 * R₀) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
              (2 / 3) * R₀ * (2 * Real.log (n : ℝ))
          ≤ (2 * R₀) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
              (4 / 3) * R₀ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
            have : (2 / 3) * R₀ * (2 * Real.log (n : ℝ)) ≤
                (4 / 3) * R₀ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
              nlinarith [hR₀.le, hlog_sqrt]
            linarith
        _ = ((10 / 3 : ℝ) * R₀) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ (4 * R₀) * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) :=
            mul_le_mul (by linarith) hsqrt_mono (Real.sqrt_nonneg _) (by positivity)
    exact hnot.le.trans h2
  let ratios : Finset ℝ := (Finset.range N₁).image fun n ↦
    |∑ k ∈ Finset.range n, d k ω| / Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))
  let C : ℝ := max (4 * R₀) (if h : ratios.Nonempty then ratios.max' h else 0)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N₁
  · have hmem : |∑ k ∈ Finset.range n, d k ω| /
        Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) ∈ ratios :=
      Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩
    have hne : ratios.Nonempty := ⟨_, hmem⟩
    have hrat_le : |∑ k ∈ Finset.range n, d k ω| /
        Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) ≤ C := by
      have hmax : ratios.max' hne ≤ if h : ratios.Nonempty then ratios.max' h else 0 := by
        split_ifs
        exact le_rfl
      exact (Finset.le_max' ratios _ hmem).trans (hmax.trans (le_max_right _ _))
    have hden_pos : 0 < Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
      have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
      exact Real.sqrt_pos.mpr (by positivity)
    exact (div_le_iff₀ hden_pos).mp hrat_le
  · exact (heps_bound n (Nat.le_of_not_lt hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- Euclidean vector Freedman `O(√((n+1) log(n+2)))` pathwise concentration without requiring
`[StandardBorelSpace Ω]`. -/
theorem ae_norm_sum_range_euclidean_le_sqrt_mul_log {Ω : Type*} [m0 : MeasurableSpace Ω]
    {J : ℕ} {μProb : Measure Ω} [IsProbabilityMeasure μProb] {ℱ : Filtration ℕ m0}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin J)} {R : ℝ} (hR : 0 ≤ R)
    (hη_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hη_bdd : ∀ k ω, ‖η k ω‖ ≤ R)
    (hη_mean : ∀ k, μProb[η k | ℱ k] =ᵐ[μProb] 0) :
    ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range n, η k ω‖ ≤ C * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
  by_cases hJ0 : J = 0
  · subst hJ0
    refine ae_of_all _ fun ω ↦ ⟨1, one_pos, fun n ↦ ?_⟩
    rw [Subsingleton.elim (∑ k ∈ Finset.range n, η k ω) 0, norm_zero]
    positivity
  have hJ : 0 < J := Nat.pos_of_ne_zero hJ0
  have hcoord : ∀ j : Fin J, ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ,
      |∑ k ∈ Finset.range n, (η k ω).ofLp j| ≤
        C * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := fun j ↦ by
    refine ae_abs_sum_range_le_sqrt_mul_log hR
      (fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_stronglyMeasurable (hη_meas k))
      (fun k ω ↦ (PiLp.norm_apply_le (η k ω) j).trans (hη_bdd k ω))
      (fun k ↦ ?_)
    have hη_int : Integrable (η k) μProb :=
      Integrable.of_bound (((hη_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable) R
        (ae_of_all _ (hη_bdd k))
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_condExp_comm hη_int (m := ℱ k)
    filter_upwards [hcomm, hη_mean k] with ω hc hz
    have hc' : (EuclideanSpace.proj (𝕜 := ℝ) j) (μProb[η k | ℱ k] ω) =
        μProb[fun ω' ↦ (η k ω').ofLp j | ℱ k] ω := hc
    have hz0 : μProb[η k | ℱ k] ω = 0 := hz
    change μProb[fun ω' ↦ (η k ω').ofLp j | ℱ k] ω = 0
    rw [← hc', hz0, map_zero]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  choose C hC_pos hC_bd using hω
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ C
  have hM_pos : 0 < M := lt_of_lt_of_le (hC_pos ⟨0, hJ⟩) (Finset.le_sup' C (Finset.mem_univ _))
  refine ⟨Real.sqrt J * M, mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hJ)) hM_pos, fun n ↦ ?_⟩
  set L : ℝ := Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hsq : ‖∑ k ∈ Finset.range n, η k ω‖ ^ 2 ≤ (Real.sqrt J * M * L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin J, ‖(∑ k ∈ Finset.range n, η k ω).ofLp j‖ ^ 2
        = ∑ j : Fin J, |∑ k ∈ Finset.range n, (η k ω).ofLp j| ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.norm_eq_abs, WithLp.ofLp_sum, Finset.sum_apply]
      _ ≤ ∑ j : Fin J, (M * L) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          exact (hC_bd j n).trans (mul_le_mul_of_nonneg_right
            (Finset.le_sup' C (Finset.mem_univ j)) hL_nn)
      _ = (Real.sqrt J * M * L) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
            mul_pow (Real.sqrt J * M) L 2, mul_pow (Real.sqrt J) M 2,
            Real.sq_sqrt (Nat.cast_nonneg J)]
          ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq |>.trans_eq (by ring)

theorem tendsto_rpow_neg_mul_sqrt_log_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ) * Real.sqrt (Real.log ((n : ℝ) + 2))) atTop (𝓝 0) := by
  have ht_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) ^ (2 * δ))
      atTop (𝓝 0) := by
    have ht_x : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (2 * δ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by linarith : 0 < 2 * δ)).tendsto_div_nhds_zero
    exact ht_x.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log ((n : ℝ) + 2)) / ((n : ℝ) + 2) ^ δ)
      atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp ht_div
    rw [Real.sqrt_zero] at h0
    refine h0.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    have hnp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [Function.comp_def]
    rw [Real.sqrt_div (Real.log_nonneg (by linarith)), show (2 : ℝ) * δ = δ + δ by ring,
      Real.rpow_add hnp, ← sq, Real.sqrt_sq (Real.rpow_pos_of_pos hnp _).le]
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ δ / (n : ℝ) ^ δ) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    have hpow : Tendsto (fun n : ℕ ↦ (1 + 2 / (n : ℝ)) ^ δ) atTop (𝓝 ((1 : ℝ) ^ δ)) :=
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)).tendsto.comp
        hbase
    rw [Real.one_rpow] at hpow
    refine hpow.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show (1 : ℝ) + 2 / (n : ℝ) = ((n : ℝ) + 2) / (n : ℝ) by field_simp [hn_pos.ne'],
      Real.div_rpow (by positivity) hn_pos.le]
  have hprod := hratio.mul ht_sqrt
  rw [one_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnp2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  dsimp only
  rw [Real.rpow_neg hn_pos.le]
  field_simp [(Real.rpow_pos_of_pos hn_pos δ).ne', (Real.rpow_pos_of_pos hnp2 δ).ne']

end FreedmanRates

/-! ### 4. Schur-Complement Bounds and Convergence of `P_J S̄_n⁻¹ P_J` -/

section ProjectedInverseConvergence

theorem sgnSBar_mulVec_vJ {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ) {n : ℕ} (_hn : 1 ≤ n) (ω : Ω) :
    (sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp =
      (n : ℝ)⁻¹ • (vJ J).ofLp + ((n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n).mulVec (vJ J).ofLp := by
  have hg_zero : ∀ k : ℕ,
      (Matrix.vecMulVec
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp).mulVec
          (vJ J).ofLp = 0 := fun k ↦ by
    have hmem := gradhEps_mem_vJOrth c ε hJ hν hν_sum (Xseq k ω)
      (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)
    have hdot : (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp ⬝ᵥ
        (vJ J).ofLp = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
        (mem_vJOrth_iff_inner _).mp hmem
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
    calc ∑ j : Fin J,
          (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp i *
            (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp j *
            (vJ J).ofLp j
        = (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp i *
            ((gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp ⬝ᵥ
              (vJ J).ofLp) := by
          simp only [mul_assoc, ← Finset.mul_sum]; rfl
      _ = 0 := by rw [hdot, mul_zero]
  rw [sgnSBar_def, sgnS_eq_one_add_sum, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  simp only [hg_zero, Finset.sum_const_zero, add_zero, smul_add, Matrix.smul_mulVec]

theorem sgnSBar_vJ_quad_ge {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (c_a : ℝ) (N_a : ℕ), 0 < c_a ∧ 1 ≤ N_a ∧ ∀ (n : ℕ) (ω : Ω), N_a ≤ n →
      c_a * (n : ℝ) ^ (-β) ≤
        (vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp := by
  set mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hmν : 0 < mν := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hν j
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have htop : Tendsto (fun n : ℕ ↦ ((n : ℝ) / J) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop h1mβ).comp (tendsto_natCast_atTop_atTop.atTop_div_const hJ_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (2 * (2 : ℝ) ^ (1 - β)))
  let N_a : ℕ := max N₀ 1
  let c_a : ℝ := γ * mν / (2 * (1 - β) * J ^ (1 - β))
  have hc_a : 0 < c_a := by positivity
  refine ⟨c_a, N_a, hc_a, le_max_right _ _, fun n ω hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1 : (n : ℝ) / J ≤ ((n / J + 2 : ℕ) : ℝ) := by
    have hq : n < (n / J + 1) * J := by
      have := Nat.div_add_mod n J; have := Nat.mod_lt n hJ; rw [add_mul, one_mul]; nlinarith
    have hlt : (n : ℝ) / J < (n / J : ℕ) + 1 := (div_lt_iff₀ hJ_pos).mpr (by exact_mod_cast hq)
    push_cast; linarith
  have hpow_ge : ((n / J + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β) ≥
      (1 / 2) * ((n : ℝ) / J) ^ (1 - β) := by
    have ha : (2 : ℝ) ^ (1 - β) ≤ (1 / 2) * ((n : ℝ) / J) ^ (1 - β) := by
      linarith [hN₀ n ((le_max_left N₀ 1).trans hn)]
    have hb : ((n : ℝ) / J) ^ (1 - β) ≤ ((n / J + 2 : ℕ) : ℝ) ^ (1 - β) :=
      Real.rpow_le_rpow (by positivity) h1 h1mβ.le
    linarith
  have heig_ge := eigMin_sgnRegMatrix_ge hJ (fun j ↦ (hν j).le) hγ.le hβ0 hβ1 n
  have hmul_c : γ * mν * ((1 / 2 * ((n : ℝ) / J) ^ (1 - β)) / (1 - β)) =
      c_a * (n : ℝ) ^ (1 - β) := by
    rw [Real.div_rpow hn_pos.le hJ_pos.le]; dsimp only [c_a]
    field_simp [h1mβ.ne', (Real.rpow_pos_of_pos hJ_pos _).ne']
  have heig_R : c_a * (n : ℝ) ^ (1 - β) ≤ eigMin (sgnRegMatrix J ν γ β n) := by
    have hdiv_ge : (1 / 2 * ((n : ℝ) / J) ^ (1 - β)) / (1 - β) ≤
        (((n / J + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β) :=
      div_le_div_of_nonneg_right hpow_ge h1mβ.le
    linarith [mul_le_mul_of_nonneg_left hdiv_ge (mul_nonneg hγ.le hmν.le)]
  have hray_R : eigMin (sgnRegMatrix J ν γ β n) ≤
      (vJ J).ofLp ⬝ᵥ (sgnRegMatrix J ν γ β n).mulVec (vJ J).ofLp := by
    have h1 := eigMin_mul_norm_sq_le (sgnRegMatrix J ν γ β n) (vJ J)
    rw [norm_sq_vJ hJ, mul_one] at h1
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h1
  rw [sgnSBar_mulVec_vJ hJ c ε hν hν_sum Xseq V₀ α γ β hn1 ω, dotProduct_add, dotProduct_smul,
    dotProduct_vJ_ofLp_self hJ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_one]
  calc c_a * (n : ℝ) ^ (-β)
      = (n : ℝ)⁻¹ * (c_a * (n : ℝ) ^ (1 - β)) := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_sub hn_pos, Real.rpow_one]
        field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ((vJ J).ofLp ⬝ᵥ (sgnRegMatrix J ν γ β n).mulVec (vJ J).ofLp) :=
        mul_le_mul_of_nonneg_left (heig_R.trans hray_R) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * ((vJ J).ofLp ⬝ᵥ (sgnRegMatrix J ν γ β n).mulVec (vJ J).ofLp) :=
        le_add_of_nonneg_left (inv_nonneg.mpr hn_pos.le)

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_schurProjMat_sub_gradCov_le {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (vStar : EuclideanSpace ℝ (Fin J)) :
    ∃ (C_S : ℝ) (N_S : ℕ), 0 ≤ C_S ∧ 1 ≤ N_S ∧ ∀ (n : ℕ) (ω : Ω), N_S ≤ n →
      ‖gradCov c ε μ ν vStar - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)‖ ≤
        ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ + C_S / (n : ℝ) ^ β := by
  obtain ⟨c_a, N_a, hc_a, hNa1, ha_ge⟩ :=
    sgnSBar_vJ_quad_ge hJ c ε hν hν_sum Xseq V₀ α hγ hβ0 hβ1
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  let C_R : ℝ := Real.sqrt J * γ * Mν / (1 - β)
  let C_S : ℝ := c_a⁻¹ * C_R ^ 2
  have hCR_nn : 0 ≤ C_R := by
    have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
    have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
    positivity
  have hCS_nn : 0 ≤ C_S := by positivity
  refine ⟨C_S, N_a, hCS_nn, hNa1, fun n ω hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hNa1.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hPGQ : projJ J * gradCov c ε μ ν vStar * projJ J = gradCov c ε μ ν vStar := by
    rw [projJ_mul_gradCov c ε μ hν hν_sum hc_meas vStar,
      gradCov_mul_projJ c ε μ hν hν_sum hc_meas vStar]
  have hP_sub : ‖gradCov c ε μ ν vStar -
      projJ J * sgnSBar c ε ν Xseq V₀ α γ β n ω * projJ J‖ ≤
      ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ := by
    have heq : gradCov c ε μ ν vStar -
        projJ J * sgnSBar c ε ν Xseq V₀ α γ β n ω * projJ J =
        projJ J * (gradCov c ε μ ν vStar - sgnSBar c ε ν Xseq V₀ α γ β n ω) * projJ J := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; nth_rw 1 [hPGQ]
    have hP_left : ∀ M : Matrix (Fin J) (Fin J) ℝ, ‖projJ J * M‖ ≤ ‖M‖ := fun M ↦ by
      rw [frobenius_norm_eq_sqrt_sum_sq, frobenius_norm_eq_sqrt_sum_sq]
      refine Real.sqrt_le_sqrt ?_
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let col : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 fun i ↦ M i j
      have hcol : ‖(projJ J).toEuclideanLin col‖ ^ 2 ≤ ‖col‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_projJ_toEuclideanLin_le J col) 2
      simpa only [col, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcol
    have hP_tr : ∀ M : Matrix (Fin J) (Fin J) ℝ, ‖Mᵀ‖ = ‖M‖ := fun M ↦ by
      rw [frobenius_norm_eq_sqrt_sum_sq, frobenius_norm_eq_sqrt_sum_sq]
      congr 1
      exact Finset.sum_comm
    have hP_right : ∀ M : Matrix (Fin J) (Fin J) ℝ, ‖M * projJ J‖ ≤ ‖M‖ := fun M ↦ by
      calc ‖M * projJ J‖ = ‖(M * projJ J)ᵀ‖ := (hP_tr _).symm
        _ = ‖projJ J * Mᵀ‖ := by rw [Matrix.transpose_mul, projJ_transpose]
        _ ≤ ‖Mᵀ‖ := hP_left Mᵀ
        _ = ‖M‖ := hP_tr M
    rw [heq]
    exact (hP_right _).trans ((hP_left _).trans_eq (norm_sub_rev _ _))
  set a := (vJ J).ofLp ⬝ᵥ (sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp
  set b := (projJ J).mulVec ((sgnSBar c ε ν Xseq V₀ α γ β n ω).mulVec (vJ J).ofLp)
  have ha_ge' : c_a * (n : ℝ) ^ (-β) ≤ a := ha_ge n ω hn
  have ha_pos : 0 < a := (mul_pos hc_a (Real.rpow_pos_of_pos hn_pos (-β))).trans_le ha_ge'
  have hb_eq : b = (projJ J).mulVec (((n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n).mulVec (vJ J).ofLp) := by
    dsimp only [b]
    rw [sgnSBar_mulVec_vJ hJ c ε hν hν_sum Xseq V₀ α γ β hn1 ω, Matrix.mulVec_add,
      Matrix.mulVec_smul, projJ_mulVec_vJ hJ, smul_zero, zero_add]
  let bVec : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 b
  have hb_norm : ‖bVec‖ ≤ C_R / (n : ℝ) ^ β := by
    let Rvec : EuclideanSpace ℝ (Fin J) :=
      ((n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n).toEuclideanLin (vJ J)
    have h1 : ‖bVec‖ = ‖(projJ J).toEuclideanLin Rvec‖ := by
      congr 1; ext i
      simp [bVec, hb_eq, Rvec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    calc ‖bVec‖ = ‖(projJ J).toEuclideanLin Rvec‖ := h1
      _ ≤ ‖Rvec‖ := norm_projJ_toEuclideanLin_le J Rvec
      _ ≤ ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ * ‖vJ J‖ :=
          frobenius_norm_toEuclideanLin_le _ _
      _ = ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ := by rw [norm_vJ hJ, mul_one]
      _ ≤ C_R / (n : ℝ) ^ β :=
          frobenius_norm_inv_smul_sgnRegMatrix_le hJ (fun j ↦ (hν j).le) hγ.le hβ0 hβ1 hn1
  have hrank1 : ‖a⁻¹ • Matrix.vecMulVec b b‖ ≤ C_S / (n : ℝ) ^ β := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha_pos.le),
      show Matrix.vecMulVec b b = Matrix.vecMulVec bVec.ofLp bVec.ofLp from rfl,
      frobenius_norm_vecMulVec_self bVec]
    have ha_inv : a⁻¹ ≤ c_a⁻¹ * (n : ℝ) ^ β := by
      refine (inv_anti₀ (mul_pos hc_a (Real.rpow_pos_of_pos hn_pos (-β))) ha_ge').trans_eq ?_
      rw [mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
    have hb_sq : ‖bVec‖ ^ 2 ≤ C_R ^ 2 / ((n : ℝ) ^ β) ^ 2 := by
      simpa only [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hb_norm 2
    calc a⁻¹ * ‖bVec‖ ^ 2
        ≤ (c_a⁻¹ * (n : ℝ) ^ β) * (C_R ^ 2 / ((n : ℝ) ^ β) ^ 2) :=
          mul_le_mul ha_inv hb_sq (sq_nonneg _) (by positivity)
      _ = C_S / (n : ℝ) ^ β := by
          have hnb : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn_pos β).ne'
          dsimp only [C_S]
          field_simp [hnb]
  have hsplit : gradCov c ε μ ν vStar - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω) =
      (gradCov c ε μ ν vStar - projJ J * sgnSBar c ε ν Xseq V₀ α γ β n ω * projJ J) +
        a⁻¹ • Matrix.vecMulVec b b := by
    rw [schurProjMat_def]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hP_sub hrank1)

open scoped Matrix.Norms.Frobenius in
private lemma tendsto_proj_sgnSBar_inv_of_tendsto {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ β : ℝ} (hγ : 0 < γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {vStar : EuclideanSpace ℝ (Fin J)}
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) {ω : Ω}
    (hS_lim : Tendsto (fun n ↦ sgnSBar c ε ν Xseq V₀ α γ β n ω) atTop
      (𝓝 (gradCov c ε μ ν vStar))) :
    Tendsto (fun n ↦ projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)
      atTop (𝓝 (gradCov c ε μ ν vStar).covariancePseudoInverse) := by
  set G := gradCov c ε μ ν vStar
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_meas vStar
  have hGv : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas vStar
  obtain ⟨C_S, N_S, hCS_nn, hNS1, hschur⟩ :=
    frobenius_norm_schurProjMat_sub_gradCov_le hJ c ε μ hν hν_sum hc_meas Xseq V₀ α hγ
      hβ0.le hβ1 vStar
  have hS_frob : Tendsto (fun n ↦ ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ i : Fin J, ∑ j : Fin J,
        (sgnSBar c ε ν Xseq V₀ α γ β n ω i j - G i j) ^ 2) atTop (𝓝 0) := by
      have h0 : (∑ _i : Fin J, ∑ _j : Fin J, (0 : ℝ)) = 0 := by simp
      rw [← h0]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hij := ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS_lim i) j).sub_const (G i j)).pow 2
      simpa using hij
    have hsq0 := (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at hsq0
    exact hsq0.congr fun n ↦ (frobenius_norm_eq_sqrt_sum_sq _).symm
  have hcs_lim : Tendsto (fun n : ℕ ↦ C_S / (n : ℝ) ^ β) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ β)⁻¹) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop).congr
        fun n ↦ Real.rpow_neg (Nat.cast_nonneg n) β
    simpa only [div_eq_mul_inv, mul_zero] using hr.const_mul C_S
  have hschur_lim :
      Tendsto (fun n ↦ ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hS_frob.add hcs_lim)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨N_S, fun n hn ↦ hschur n ω hn⟩)
  set δ : ℝ := (2 * (eigMax G.covariancePseudoInverse + 1))⁻¹
  have heig_nn : 0 ≤ eigMax G.covariancePseudoInverse :=
    eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
  have hδ : 0 < δ := by positivity
  have hev_small := (hschur_lim.eventually (ge_mem_nhds hδ)).and (eventually_ge_atTop (max N_S 1))
  have hdiff_lim : Tendsto
      (fun n ↦ ‖projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J -
        G.covariancePseudoInverse‖) atTop (𝓝 0) := by
    set B : ℝ :=
      ‖G.covariancePseudoInverse‖ * (Real.sqrt J * (2 * eigMax G.covariancePseudoInverse))
    have hB_lim : Tendsto (fun n ↦ B * ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)‖)
        atTop (𝓝 0) := by simpa using hschur_lim.const_mul B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev_small] with n ⟨hsmall, hn⟩
    have hn1 : 1 ≤ n := (le_max_right N_S 1).trans hn
    have hSn_pd : (sgnSBar c ε ν Xseq V₀ α γ β n ω).PosDef := by
      rw [sgnSBar_def]
      exact (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).smul
        (inv_pos.mpr (Nat.cast_pos.mpr hn1))
    have hres := proj_inv_sub_pinv_eq hSn_pd hG_psd hGv hGpos
    have heig_C : eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤
        2 * eigMax G.covariancePseudoInverse :=
      eigMax_proj_inv_le_of_frobenius_small hJ hSn_pd hG_psd hGv hGpos hsmall
    have hC_psd : (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J).PosSemidef := by
      have heq : projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J =
          (projJ J)ᴴ * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
      rw [heq]; exact hSn_pd.inv.posSemidef.conjTranspose_mul_mul_same (projJ J)
    have hC_frob : ‖projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J‖ ≤
        Real.sqrt J * (2 * eigMax G.covariancePseudoInverse) :=
      (frobenius_norm_le_sqrt_mul_eigMax_of_posSemidef hJ hC_psd).trans
        (mul_le_mul_of_nonneg_left heig_C (Real.sqrt_nonneg J))
    rw [hres]
    calc ‖G.covariancePseudoInverse * (G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)) *
            (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)‖
        ≤ ‖G.covariancePseudoInverse * (G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω))‖ *
            ‖projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J‖ :=
          Matrix.frobenius_norm_mul _ _
      _ ≤ (‖G.covariancePseudoInverse‖ *
            ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)‖) *
            ‖projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ (‖G.covariancePseudoInverse‖ *
            ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)‖) *
            (Real.sqrt J * (2 * eigMax G.covariancePseudoInverse)) :=
          mul_le_mul_of_nonneg_left hC_frob (by positivity)
      _ = B * ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)‖ := by dsimp only [B]; ring
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_lim
  simpa only [Matrix.sub_apply] using
    Matrix.norm_apply_le_frobenius_norm
      (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J - G.covariancePseudoInverse) i j

/-- Almost-sure convergence `P_J S̄_n⁻¹ P_J → G_*⁻` under `0 < β < 1/2` (`α = 0`), `0 < γ`,
`0 < orthLambdaMin G_*`, and `V₀ ∈ L¹(μProb)`. -/
theorem ae_tendsto_proj_sgnSBar_inv {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    ∀ᵐ ω ∂μProb, Tendsto (fun n ↦ projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J)
      atTop (𝓝 (gradCov c ε μ ν vStar).covariancePseudoInverse) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hS_ae := ae_tendsto_sgnSBar c hε μProb μ hν hν_sum Xseq V₀ le_rfl hβ0
    (by linarith : 0 + β < 1 / 2) hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int
    hV0_orth hvStar_orth hvStar_min
  filter_upwards [hS_ae] with ω hS_lim
  exact tendsto_proj_sgnSBar_inv_of_tendsto hJ c ε μ hν hν_sum hc_aem Xseq V₀ 0 hγ hβ0
    (by linarith) hGpos hS_lim

end ProjectedInverseConvergence

end Papers.arxiv_2107_05291
