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

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2107_05291.ObjectiveCalculus

import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix Recursions, Pseudoinverses, and Keystone Loewner Bounds for SGN and SN

Subspace and recursive matrix-inversion infrastructure for *A stochastic Gauss-Newton algorithm for
regularized semi-discrete optimal transport* (`arXiv:2107.05291`):

1. **Subspace invariance and `gammaMatrix` spectral bounds**: invariance of `projJ J` and `vJ J`
   across `G`, `G.covariancePseudoInverse`, `CFC.sqrt G.covariancePseudoInverse`, and
   `gammaMatrix G H`, Rayleigh Loewner bound `orthLambdaMin A • projJ J ≤ A`, and the keystone
   Loewner implication `G ≤ H → 1 ≤ orthLambdaMin (gammaMatrix G H)`.
2. **Sherman–Morrison–Woodbury lemma (`lem:SMW`)**: invertibility equivalence and inverse update
   formula via `PaperLib.LinearAlgebra.Matrix.Woodbury`.
3. **SGN inverse recursion (`sgnSHalf`, `\eqref{eq:rec_inv_Rn1}`–`\eqref{eq:rec_inv_Rn2}`)**:
   two-step rank-one Sherman–Morrison inverse updates for the regularized SGN preconditioning
   matrix `sgnS`.
4. **SN recursive pseudoinverse (`prop:rec_inv_Sn`)**: Hermitian/PSD/kernel properties of `snH`,
   `snS = snH + v_J v_Jᵀ`, `snS⁻¹ = snH⁻ + v_J v_Jᵀ`, exact `(A.10)` recursion, and repaired
   `(A.11)` recursion with `+ ε P_J diag(π_n⁻¹) P_J + v_J v_Jᵀ`.

## Main declarations

* `Papers.arxiv_2107_05291.gammaMatrix_isHermitian`, `gammaMatrix_posSemidef`,
  `gammaMatrix_mulVec_vJ`, `orthLambdaMin_smul_projJ_le`, `one_le_orthLambdaMin_gammaMatrix`.
* `Papers.arxiv_2107_05291.smw_isUnit_iff`, `smw_inv`, `smw_formula`.
* `Papers.arxiv_2107_05291.sgnSHalf`, `sgnSHalf_posDef`, `sgnSHalf_inv_eq`, `sgnS_succ_inv_eq`.
* `Papers.arxiv_2107_05291.snH_isHermitian`, `snH_posSemidef`, `snH_mulVec_vJ`,
  `snS_eq_snH_add_vJ`, `snS_inv_eq_snH_pseudoinv_add_vJ`,
  `snH_succ_covariancePseudoInverse_eq`, `snH_succ_covariancePseudoInverse_eq_sub`.

## Source correspondence

* Section 3 (``): `one_le_orthLambdaMin_gammaMatrix`.
* Section 4.1 (``, ``):
  `sgnSHalf_inv_eq`, `sgnS_succ_inv_eq`.
* Appendix A.2 (``, ``, ``,
  ``, ``): `smw_formula`,
  `snH_succ_covariancePseudoInverse_eq`, `snH_succ_covariancePseudoInverse_eq_sub`.

## Formalization Notes

* Formula `\eqref{eq:rec_inv_Sn2}` in Proposition `\ref{prop:rec_inv_Sn}` omits the outer `P_J`
  projections on `diag(π_n⁻¹)` and the `+ v_J v_Jᵀ` invertibility rank-one shift;
  `snH_succ_covariancePseudoInverse_eq_sub` proves the repaired identity.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix Set
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2107_05291

/-! ### 1. Subspace Invariance, Pseudoinverses, and `gammaMatrix` -/

section SubspaceAndGamma

variable {J : ℕ}

private lemma dot_mulVec_eq_inner (A : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    v.ofLp ⬝ᵥ A.mulVec v.ofLp = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma mulVec_vecMulVec_self (u w x : Fin J → ℝ) :
    (Matrix.vecMulVec u w).mulVec x = (w ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_vecMulVec_eq (A : Matrix (Fin J) (Fin J) ℝ) (u w : Fin J → ℝ) :
    A * Matrix.vecMulVec u w = Matrix.vecMulVec (A.mulVec u) w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_vJ_self (hJ : 0 < J) : (vJ J).ofLp ⬝ᵥ (vJ J).ofLp = 1 := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
    inner_vJ_self hJ

private lemma starProjection_eq_projJ_of_range_eq_vJOrth (hJ : 0 < J)
    {M : Matrix (Fin J) (Fin J) ℝ} (hrange : LinearMap.range M.toEuclideanLin = vJOrth J) :
    (LinearMap.range M.toEuclideanLin).starProjection = (projJ J).toEuclideanLin := by
  have hp : (projJ J).toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr isHermitian_projJ⟩
    refine LinearMap.ext fun x ↦ ?_
    rw [mul_apply_eq_comp, show (projJ J).toEuclideanLin ((projJ J).toEuclideanLin x) =
        (projJ J * projJ J).toEuclideanLin x from by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], projJ_mul_projJ hJ]
  have hr : LinearMap.range (projJ J).toEuclideanLin = LinearMap.range M.toEuclideanLin := by
    rw [hrange]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact projJ_mem_vJOrth hJ x
    · intro y hy; exact ⟨y, (projJ_mulVec_eq_self_iff hJ y).mpr hy⟩
  exact (hp.ext (Submodule.isSymmetricProjection_starProjection _)
    (by simpa [Submodule.range_starProjection] using hr)).symm

/-- Equivalence between `A *ᵥ v_J = 0` and `A.toEuclideanLin v_J = 0`. -/
theorem mulVec_vJ_eq_zero_iff_toEuclideanLin (A : Matrix (Fin J) (Fin J) ℝ) :
    A.mulVec (vJ J).ofLp = 0 ↔ A.toEuclideanLin (vJ J) = 0 := by
  constructor <;> intro h <;> ext i
  · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun h i
  · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg (·.ofLp i) h

/-- If `A *ᵥ v_J = 0`, then `A * P_J = A`. -/
theorem mul_projJ_eq_self_of_mulVec_vJ {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.mulVec (vJ J).ofLp = 0) : A * projJ J = A := by
  rw [projJ_def, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec_eq, hA]
  ext i j; simp

/-- If `A` is Hermitian and `A *ᵥ v_J = 0`, then `P_J * A = A`. -/
theorem projJ_mul_eq_self_of_isHermitian {A : Matrix (Fin J) (Fin J) ℝ} (hA : A.IsHermitian)
    (hAv : A.mulVec (vJ J).ofLp = 0) : projJ J * A = A := by
  have htr := congrArg Matrix.transpose (mul_projJ_eq_self_of_mulVec_vJ hAv)
  rwa [Matrix.transpose_mul, projJ_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    hA.eq] at htr

/-- Characterization `P_J * A = A ↔ A *ᵥ v_J = 0` for Hermitian matrices when `0 < J`. -/
theorem projJ_mul_eq_self_iff_mulVec_vJ (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.IsHermitian) : projJ J * A = A ↔ A.mulVec (vJ J).ofLp = 0 := by
  refine ⟨fun h ↦ ?_, projJ_mul_eq_self_of_isHermitian hA⟩
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, projJ_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    hA.eq] at ht
  rw [← ht, ← Matrix.mulVec_mulVec, projJ_mulVec_vJ hJ, Matrix.mulVec_zero]

/-- The covariance pseudoinverse of a Hermitian matrix killing `v_J` also kills `v_J`. -/
theorem covariancePseudoInverse_mulVec_vJ {G : Matrix (Fin J) (Fin J) ℝ} (hG : G.IsHermitian)
    (hGv : G.mulVec (vJ J).ofLp = 0) : G.covariancePseudoInverse.mulVec (vJ J).ofLp = 0 := by
  by_cases hpsd : G.PosSemidef
  · rw [covariancePseudoInverse_of_posSemidef hpsd, mulVec_vJ_eq_zero_iff_toEuclideanLin]
    have h0 : G.toEuclideanLin (vJ J) = (0 : ℝ) • vJ J := by
      rw [zero_smul, ← mulVec_vJ_eq_zero_iff_toEuclideanLin]; exact hGv
    have h1 := hG.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x⁻¹) h0
    change (toEuclideanLin (cfc (fun x : ℝ ↦ x⁻¹) G)) (vJ J) = (0 : ℝ)⁻¹ • vJ J at h1
    simpa [_root_.inv_zero] using h1
  · simp [covariancePseudoInverse_of_not_posSemidef hpsd]

/-- `P_J * G⁻ = G⁻` for any Hermitian matrix `G` with `G *ᵥ v_J = 0`. -/
theorem projJ_mul_covariancePseudoInverse {G : Matrix (Fin J) (Fin J) ℝ} (hG : G.IsHermitian)
    (hGv : G.mulVec (vJ J).ofLp = 0) :
    projJ J * G.covariancePseudoInverse = G.covariancePseudoInverse :=
  projJ_mul_eq_self_of_isHermitian (posSemidef_covariancePseudoInverse G).isHermitian
    (covariancePseudoInverse_mulVec_vJ hG hGv)

/-- `G⁻ * P_J = G⁻` for any Hermitian matrix `G` with `G *ᵥ v_J = 0`. -/
theorem covariancePseudoInverse_mul_projJ {G : Matrix (Fin J) (Fin J) ℝ} (hG : G.IsHermitian)
    (hGv : G.mulVec (vJ J).ofLp = 0) :
    G.covariancePseudoInverse * projJ J = G.covariancePseudoInverse :=
  mul_projJ_eq_self_of_mulVec_vJ (covariancePseudoInverse_mulVec_vJ hG hGv)

/-- `(CFC.sqrt G⁻) *ᵥ v_J = 0` whenever `G` is Hermitian and `G *ᵥ v_J = 0`. -/
theorem cfc_sqrt_covariancePseudoInverse_mulVec_vJ {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) :
    (CFC.sqrt G.covariancePseudoInverse).mulVec (vJ J).ofLp = 0 := by
  rw [mulVec_vJ_eq_zero_iff_toEuclideanLin]
  set S := G.covariancePseudoInverse
  have hSpsd : S.PosSemidef := posSemidef_covariancePseudoInverse G
  have hSv : S.toEuclideanLin (vJ J) = 0 :=
    (mulVec_vJ_eq_zero_iff_toEuclideanLin S).mp (covariancePseudoInverse_mulVec_vJ hG hGv)
  have hsqrt_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hmul : (CFC.sqrt S)ᴴ * 1 * CFC.sqrt S = S := by
    rw [Matrix.mul_one, hsqrt_herm.eq]; exact CFC.sqrt_mul_sqrt_self S hSpsd.nonneg
  have hnorm : ‖(CFC.sqrt S).toEuclideanLin (vJ J)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, show ⟪(CFC.sqrt S).toEuclideanLin (vJ J),
        (CFC.sqrt S).toEuclideanLin (vJ J)⟫_ℝ = ⟪(CFC.sqrt S).toEuclideanLin (vJ J),
        (1 : Matrix (Fin J) (Fin J) ℝ).toEuclideanLin ((CFC.sqrt S).toEuclideanLin (vJ J))⟫_ℝ
      by simp, Matrix.inner_toEuclideanLin_toEuclideanLin, hmul, hSv, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- `P_J * (CFC.sqrt G⁻) = CFC.sqrt G⁻` whenever `G` is Hermitian and `G *ᵥ v_J = 0`. -/
theorem projJ_mul_cfc_sqrt_covariancePseudoInverse {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) :
    projJ J * CFC.sqrt G.covariancePseudoInverse = CFC.sqrt G.covariancePseudoInverse :=
  projJ_mul_eq_self_of_isHermitian
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    (cfc_sqrt_covariancePseudoInverse_mulVec_vJ hG hGv)

/-- `(CFC.sqrt G⁻) * P_J = CFC.sqrt G⁻` whenever `G` is Hermitian and `G *ᵥ v_J = 0`. -/
theorem cfc_sqrt_covariancePseudoInverse_mul_projJ {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) :
    CFC.sqrt G.covariancePseudoInverse * projJ J = CFC.sqrt G.covariancePseudoInverse :=
  mul_projJ_eq_self_of_mulVec_vJ (cfc_sqrt_covariancePseudoInverse_mulVec_vJ hG hGv)

/-- `gammaMatrix G H` is Hermitian whenever `H` is Hermitian. -/
theorem gammaMatrix_isHermitian (G : Matrix (Fin J) (Fin J) ℝ) {H : Matrix (Fin J) (Fin J) ℝ}
    (hH : H.IsHermitian) : (gammaMatrix G H).IsHermitian := by
  rw [gammaMatrix_def]
  exact isHermitian_sqrt_mul_mul_sqrt G.covariancePseudoInverse hH

/-- `gammaMatrix G H` is positive semidefinite whenever `H` is positive semidefinite. -/
theorem gammaMatrix_posSemidef (G : Matrix (Fin J) (Fin J) ℝ) {H : Matrix (Fin J) (Fin J) ℝ}
    (hH : H.PosSemidef) : (gammaMatrix G H).PosSemidef := by
  rw [gammaMatrix_def]
  have hS : (CFC.sqrt G.covariancePseudoInverse).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  simpa only [hS.eq] using hH.conjTranspose_mul_mul_same (CFC.sqrt G.covariancePseudoInverse)

/-- `gammaMatrix G H *ᵥ v_J = 0` whenever `G` is Hermitian and `G *ᵥ v_J = 0`. -/
theorem gammaMatrix_mulVec_vJ {G : Matrix (Fin J) (Fin J) ℝ} (H : Matrix (Fin J) (Fin J) ℝ)
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) :
    (gammaMatrix G H).mulVec (vJ J).ofLp = 0 := by
  rw [gammaMatrix_def, ← Matrix.mulVec_mulVec,
    cfc_sqrt_covariancePseudoInverse_mulVec_vJ hG hGv, Matrix.mulVec_zero]

/-- `P_J * gammaMatrix G H = gammaMatrix G H` whenever `G` is Hermitian and `G *ᵥ v_J = 0`. -/
theorem projJ_mul_gammaMatrix {G : Matrix (Fin J) (Fin J) ℝ} (H : Matrix (Fin J) (Fin J) ℝ)
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) :
    projJ J * gammaMatrix G H = gammaMatrix G H := by
  rw [gammaMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    projJ_mul_cfc_sqrt_covariancePseudoInverse hG hGv]

/-- `gammaMatrix G H * P_J = gammaMatrix G H` whenever `G` is Hermitian and `G *ᵥ v_J = 0`. -/
theorem gammaMatrix_mul_projJ {G : Matrix (Fin J) (Fin J) ℝ} (H : Matrix (Fin J) (Fin J) ℝ)
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) :
    gammaMatrix G H * projJ J = gammaMatrix G H :=
  mul_projJ_eq_self_of_mulVec_vJ (gammaMatrix_mulVec_vJ H hG hGv)

/-- Loewner lower bound `orthLambdaMin A • P_J ≤ A` for Hermitian `A` with `A *ᵥ v_J = 0`. -/
theorem orthLambdaMin_smul_projJ_le {A : Matrix (Fin J) (Fin J) ℝ} (hA : A.IsHermitian)
    (hAv : A.mulVec (vJ J).ofLp = 0) : orthLambdaMin A • projJ J ≤ A := by
  rw [Matrix.le_iff]
  by_cases hJ : J = 0
  · subst hJ; have h0 : A - orthLambdaMin A • projJ 0 = 0 := by ext i; exact i.elim0
    rw [h0]; exact Matrix.PosSemidef.zero
  have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.sub (isHermitian_projJ.smul (star_trivial (orthLambdaMin A)))) fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 x
  let u : EuclideanSpace ℝ (Fin J) := (projJ J).toEuclideanLin v
  have hPA : projJ J * A * projJ J = A := by
    rw [projJ_mul_eq_self_of_isHermitian hA hAv, mul_projJ_eq_self_of_mulVec_vJ hAv]
  have hAu : ⟪v, A.toEuclideanLin v⟫_ℝ = ⟪u, A.toEuclideanLin u⟫_ℝ := by
    have h1 : ⟪u, A.toEuclideanLin u⟫_ℝ = ⟪v, ((projJ J)ᴴ * A * projJ J).toEuclideanLin v⟫_ℝ := by
      dsimp only [u]; rw [Matrix.inner_toEuclideanLin_toEuclideanLin]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose, hPA] at h1
    exact h1.symm
  have hPu : ⟪v, (projJ J).toEuclideanLin v⟫_ℝ = ‖u‖ ^ 2 := by
    have hPP : projJ J * 1 * projJ J = projJ J := by rw [Matrix.mul_one, projJ_mul_projJ hJpos]
    have h1 : ⟪u, (1 : Matrix (Fin J) (Fin J) ℝ).toEuclideanLin u⟫_ℝ =
        ⟪v, ((projJ J)ᴴ * 1 * projJ J).toEuclideanLin v⟫_ℝ := by
      dsimp only [u]; rw [Matrix.inner_toEuclideanLin_toEuclideanLin]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose, hPP] at h1
    simpa [u, real_inner_self_eq_norm_sq] using h1.symm
  have hquad : star x ⬝ᵥ (A - orthLambdaMin A • projJ J).mulVec x =
      ⟪v, A.toEuclideanLin v⟫_ℝ - orthLambdaMin A * ⟪v, (projJ J).toEuclideanLin v⟫_ℝ := by
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dot_mulVec_eq_inner A v, dot_mulVec_eq_inner (projJ J) v]
  rw [hquad, hAu, hPu]
  exact sub_nonneg.mpr (orthLambdaMin_mul_norm_sq_le A (projJ_mem_vJOrth hJpos v))

/-- For `G.PosSemidef` with `G *ᵥ v_J = 0` and `0 < orthLambdaMin G`, `G * G⁻ = P_J`. -/
theorem mul_covariancePseudoInverse_eq_projJ_of_pos (hJ : 2 ≤ J) {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGpos : 0 < orthLambdaMin G) :
    G * G.covariancePseudoInverse = projJ J := by
  have hJpos : 0 < J := by omega
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul_covariancePseudoInverse hG]
  have hrange : LinearMap.range G.toEuclideanLin = vJOrth J := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [mem_vJOrth_iff_inner, real_inner_comm]
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
      rw [hsym x (vJ J), (mulVec_vJ_eq_zero_iff_toEuclideanLin G).mp hGv, inner_zero_right]
    · have hinj : Function.Injective (G.toEuclideanLin.domRestrict (vJOrth J)) := by
        rw [injective_iff_map_eq_zero]
        intro ⟨v, hv⟩ h0
        refine Subtype.ext (by_contra fun hne ↦ ?_)
        have hpos := (orthLambdaMin_pos_iff hJ G).mp hGpos v hv hne
        have hGv0 : G.toEuclideanLin v = 0 := h0
        rw [hGv0, inner_zero_right] at hpos
        exact lt_irrefl 0 hpos
      have hle_rank := Submodule.finrank_mono
        (s := LinearMap.range (G.toEuclideanLin.domRestrict (vJOrth J)))
        (t := LinearMap.range G.toEuclideanLin)
        (by rintro _ ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩)
      rwa [LinearMap.finrank_range_of_inj hinj] at hle_rank
  exact starProjection_eq_projJ_of_range_eq_vJOrth hJpos hrange

private lemma cfc_sqrt_commute_of_commute {A B : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) (hAB : A * B = B * A) :
    CFC.sqrt A * B = B * CFC.sqrt A := by
  classical
  have hsqrt : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt (a := A) (ha := hA.nonneg), cfcₙ_eq_cfc]
  rw [hsqrt]
  exact hA.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian hAB Real.sqrt

/-- **Keystone Loewner inequality (`\eqref{ineq:eiglower}`)**: if `2 ≤ J`, `G.PosSemidef`,
`G *ᵥ v_J = 0`, `0 < orthLambdaMin G`, and `G ≤ H`, then `1 ≤ orthLambdaMin (gammaMatrix G H)`. -/
theorem one_le_orthLambdaMin_gammaMatrix (hJ : 2 ≤ J) {G H : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGH : G ≤ H)
    (hGpos : 0 < orthLambdaMin G) : 1 ≤ orthLambdaMin (gammaMatrix G H) := by
  have hJpos : 0 < J := by omega
  set S := CFC.sqrt G.covariancePseudoInverse
  have hSpsd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hScomm : S * G = G * S :=
    cfc_sqrt_commute_of_commute (posSemidef_covariancePseudoInverse G)
      (commute_covariancePseudoInverse G).symm.eq
  have hSGS : S * G * S = projJ J := by
    calc S * G * S = G * S * S := by rw [hScomm]
      _ = G * (S * S) := Matrix.mul_assoc G S S
      _ = G * G.covariancePseudoInverse := by
          rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_covariancePseudoInverse G).nonneg]
      _ = projJ J := mul_covariancePseudoInverse_eq_projJ_of_pos hJ hG hGv hGpos
  refine le_orthLambdaMin_of_forall_vJOrth hJ _ fun v hv ↦ ?_
  rw [one_mul]
  let w : EuclideanSpace ℝ (Fin J) := S.toEuclideanLin v
  have hquad : ∀ M : Matrix (Fin J) (Fin J) ℝ,
      ⟪v, (S * M * S).toEuclideanLin v⟫_ℝ = ⟪w, M.toEuclideanLin w⟫_ℝ := fun M ↦ by
    have h1 : ⟪w, M.toEuclideanLin w⟫_ℝ = ⟪v, (Sᴴ * M * S).toEuclideanLin v⟫_ℝ := by
      dsimp only [w]
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin]
    rw [hSpsd.isHermitian.eq] at h1
    exact h1.symm
  have hle_w : ⟪w, G.toEuclideanLin w⟫_ℝ ≤ ⟪w, H.toEuclideanLin w⟫_ℝ := by
    have hnn := (Matrix.le_iff.mp hGH).re_dotProduct_nonneg w.ofLp
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      dot_mulVec_eq_inner] at hnn
    linarith
  have hv_proj : ⟪v, (projJ J).toEuclideanLin v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [(projJ_mulVec_eq_self_iff hJpos v).mpr hv, real_inner_self_eq_norm_sq]
  rw [gammaMatrix_def, hquad H]
  calc ‖v‖ ^ 2 = ⟪v, (projJ J).toEuclideanLin v⟫_ℝ := hv_proj.symm
    _ = ⟪v, (S * G * S).toEuclideanLin v⟫_ℝ := by rw [hSGS]
    _ = ⟪w, G.toEuclideanLin w⟫_ℝ := hquad G
    _ ≤ ⟪w, H.toEuclideanLin w⟫_ℝ := hle_w

end SubspaceAndGamma

/-! ### 2. Sherman–Morrison–Woodbury Lemma (`lem:SMW`, `\eqref{eq:SMW}`) -/

section ShermanMorrisonWoodbury

variable {d q R : Type*} [CommRing R] [Fintype d] [Fintype q] [DecidableEq d] [DecidableEq q]

/-- **Sherman–Morrison–Woodbury invertibility equivalence** (`lem:SMW`). -/
theorem smw_isUnit_iff {A : Matrix d d R} {C : Matrix q q R} (U : Matrix d q R) (V : Matrix q d R)
    (hA : IsUnit A) (hC : IsUnit C) :
    IsUnit (A + U * C * V) ↔ IsUnit (C⁻¹ + V * A⁻¹ * U) :=
  Matrix.isUnit_add_mul_mul_iff U V hA hC

/-- **Sherman–Morrison–Woodbury inverse formula** (`\eqref{eq:SMW}`). -/
theorem smw_inv {A : Matrix d d R} {C : Matrix q q R} {U : Matrix d q R} {V : Matrix q d R}
    (hA : IsUnit A) (hC : IsUnit C) (hM : IsUnit (A + U * C * V)) :
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ :=
  Matrix.woodbury_inv_eq_sub_of_isUnit hA hC hM

/-- Combined **Sherman–Morrison–Woodbury lemma** (`lem:SMW`, `\eqref{eq:SMW}`). -/
theorem smw_formula {A : Matrix d d R} {C : Matrix q q R} (U : Matrix d q R) (V : Matrix q d R)
    (hA : IsUnit A) (hC : IsUnit C) :
    (IsUnit (A + U * C * V) ↔ IsUnit (C⁻¹ + V * A⁻¹ * U)) ∧
      (IsUnit (A + U * C * V) →
        (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹) :=
  ⟨smw_isUnit_iff U V hA hC, fun hM ↦ smw_inv hA hC hM⟩

end ShermanMorrisonWoodbury

/-! ### 3. SGN Inverse Recursion (`sgnSHalf`, `\eqref{eq:rec_inv_Rn1}`–`\eqref{eq:rec_inv_Rn2}`) -/

section SGNInverseUpdates

/-- Intermediate SGN matrix `S_{(n+1) - 1/2} = S_n + sgnRegTerm (n + 1)`. -/
noncomputable def sgnSHalf {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  sgnS c ε ν Xseq V₀ α γ β n ω + sgnRegTerm J ν γ β (n + 1)

theorem sgnSHalf_def {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnSHalf c ε ν Xseq V₀ α γ β n ω =
      sgnS c ε ν Xseq V₀ α γ β n ω + sgnRegTerm J ν γ β (n + 1) := rfl

/-- `sgnSHalf` is positive definite whenever `0 ≤ γ`. -/
theorem sgnSHalf_posDef {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) (n : ℕ) (ω : Ω) :
    (sgnSHalf c ε ν Xseq V₀ α γ β n ω).PosDef :=
  (sgnS_posDef c ε Xseq V₀ α hγ β n ω).add_posSemidef (sgnRegTerm_posSemidef J hγ β (n + 1))

/-- Splitting `S_{n+1} = S_{(n+1)-1/2} + φ_{n+1} φ_{n+1}ᵀ`. -/
theorem sgnS_succ_eq_sgnSHalf_add {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnS c ε ν Xseq V₀ α γ β (n + 1) ω =
      sgnSHalf c ε ν Xseq V₀ α γ β n ω +
        Matrix.vecMulVec (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
          (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp := by
  rw [sgnS_succ, sgnSHalf_def]; abel

/-- **First SGN recursive inverse formula (`\eqref{eq:rec_inv_Rn1}`)**: expresses
`S_{(n+1)-1/2}⁻¹` from `S_n⁻¹` via Sherman–Morrison rank-one inversion. -/
theorem sgnSHalf_inv_eq {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (β : ℝ)
    (n : ℕ) (ω : Ω) :
    let S := sgnS c ε ν Xseq V₀ α γ β n ω
    let ℓ := sgnEll J (n + 1) hJ
    (sgnSHalf c ε ν Xseq V₀ α γ β n ω)⁻¹ =
      S⁻¹ - (ν ℓ / (ν ℓ * S⁻¹ ℓ ℓ + γ⁻¹ * (1 + (((n + 1) / J : ℕ) : ℝ)) ^ β)) •
        Matrix.vecMulVec (fun i ↦ S⁻¹ i ℓ) (fun j ↦ S⁻¹ ℓ j) := by
  dsimp only
  set S := sgnS c ε ν Xseq V₀ α γ β n ω
  set ℓ := sgnEll J (n + 1) hJ
  have hS : S.PosDef := sgnS_posDef c ε Xseq V₀ α hγ.le β n ω
  let r : ℝ := γ * (1 + (((n + 1) / J : ℕ) : ℝ)) ^ (-β)
  let u : Fin J → ℝ := Real.sqrt (r * ν ℓ) • Pi.single ℓ 1
  have h1pos : (0 : ℝ) < 1 + (((n + 1) / J : ℕ) : ℝ) := by positivity
  have hrpos : 0 < r := mul_pos hγ (Real.rpow_pos_of_pos h1pos (-β))
  have hrν : 0 ≤ r * ν ℓ := mul_nonneg hrpos.le (hν ℓ)
  have hsq_rν : Real.sqrt (r * ν ℓ) * Real.sqrt (r * ν ℓ) = r * ν ℓ := Real.mul_self_sqrt hrν
  have hreg : sgnRegTerm J ν γ β (n + 1) = Matrix.vecMulVec u u := by
    rw [sgnRegTerm_def, sgnZ_def]; simp only [hJ, ↓reduceDIte]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.ofLp_single, Pi.single_apply, smul_eq_mul, u, r, ℓ]
    by_cases hi : i = sgnEll J (n + 1) hJ <;> by_cases hj : j = sgnEll J (n + 1) hJ
    · subst hi hj; simp only [ite_true, mul_one, Real.mul_self_sqrt (hν _)]; exact hsq_rν.symm
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [sgnSHalf_def, hreg]
  have hsm := hS.inv_add_vecMulVec_self_star u
  simp only [star_trivial] at hsm
  rw [hsm]
  have hSu : S⁻¹ *ᵥ u = Real.sqrt (r * ν ℓ) • (fun i ↦ S⁻¹ i ℓ) := by
    ext i; simp [Matrix.mulVec_smul, Matrix.mulVec_single, u]
  have huS : u ᵥ* S⁻¹ = Real.sqrt (r * ν ℓ) • (fun j ↦ S⁻¹ ℓ j) := by
    ext j
    simp only [Matrix.vecMul, dotProduct, u, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ℓ]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact (hmem (Finset.mem_univ ℓ)).elim
  have hdot : u ⬝ᵥ (S⁻¹ *ᵥ u) = (r * ν ℓ) * S⁻¹ ℓ ℓ := by
    rw [hSu, dotProduct_smul, smul_eq_mul]
    simp only [u, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    rw [← mul_assoc, hsq_rν]
  have hvec : Matrix.vecMulVec (S⁻¹ *ᵥ u) (u ᵥ* S⁻¹) =
      (r * ν ℓ) • Matrix.vecMulVec (fun i ↦ S⁻¹ i ℓ) (fun j ↦ S⁻¹ ℓ j) := by
    rw [hSu, huS]; ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    calc Real.sqrt (r * ν ℓ) * S⁻¹ i ℓ * (Real.sqrt (r * ν ℓ) * S⁻¹ ℓ j)
        = (Real.sqrt (r * ν ℓ) * Real.sqrt (r * ν ℓ)) * (S⁻¹ i ℓ * S⁻¹ ℓ j) := by ring
      _ = (r * ν ℓ) * (S⁻¹ i ℓ * S⁻¹ ℓ j) := by rw [hsq_rν]
  rw [hdot, hvec, smul_smul]; congr 2
  have hden1 : 1 + r * ν ℓ * S⁻¹ ℓ ℓ ≠ 0 := by
    have := hS.inv.posSemidef.diag_nonneg (i := ℓ); positivity
  have hden2 : ν ℓ * S⁻¹ ℓ ℓ + γ⁻¹ * (1 + (((n + 1) / J : ℕ) : ℝ)) ^ β ≠ 0 := by
    have h0 := mul_nonneg (hν ℓ) (hS.inv.posSemidef.diag_nonneg (i := ℓ))
    have h1 := mul_pos (inv_pos.mpr hγ) (Real.rpow_pos_of_pos h1pos β)
    linarith
  have hrinv : r⁻¹ = γ⁻¹ * (1 + (((n + 1) / J : ℕ) : ℝ)) ^ β := by
    simp only [r, mul_inv, Real.rpow_neg h1pos.le, inv_inv]
  rw [← hrinv] at hden2 ⊢
  rw [inv_mul_eq_div, div_eq_div_iff hden1 hden2]
  field_simp [hrpos.ne']; ring

/-- **Second SGN recursive inverse formula (`\eqref{eq:rec_inv_Rn2}`)**: expresses `S_{n+1}⁻¹` from
`S_{(n+1)-1/2}⁻¹` and `φ_{n+1} = ∇_v h_ε(X_{n+1}, V̂_n)`. -/
theorem sgnS_succ_inv_eq {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) (n : ℕ) (ω : Ω) :
    let H := sgnSHalf c ε ν Xseq V₀ α γ β n ω
    let φ := (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
    (sgnS c ε ν Xseq V₀ α γ β (n + 1) ω)⁻¹ =
      H⁻¹ - (φ ⬝ᵥ (H⁻¹ *ᵥ φ) + 1)⁻¹ • (H⁻¹ * Matrix.vecMulVec φ φ * H⁻¹) := by
  dsimp only
  set H := sgnSHalf c ε ν Xseq V₀ α γ β n ω
  set φ := (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
  rw [sgnS_succ_eq_sgnSHalf_add]
  have hsm := (sgnSHalf_posDef c ε ν Xseq V₀ α hγ β n ω).inv_add_vecMulVec_self_star φ
  simp only [star_trivial] at hsm
  rw [hsm, add_comm 1 (φ ⬝ᵥ (H⁻¹ *ᵥ φ))]; congr 2; ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    dsimp only [H]; ring

end SGNInverseUpdates

/-! ### 4. Stochastic Newton (SN) Recursive Pseudoinverse (`prop:rec_inv_Sn`) -/

section StochasticNewtonPseudoinverse

section HessH

variable {X : Type*} {J : ℕ}

private lemma hesshEps_mul_pinv (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    let π := gibbsWeight c ε ν x v
    hesshEps c ε ν x v * (ε • (projJ J * Matrix.diagonal (fun j ↦ (π.ofLp j)⁻¹) * projJ J)) =
      projJ J := by
  dsimp only
  set π := gibbsWeight c ε ν x v
  set B := hesshEps c ε ν x v
  have hπ_pos : ∀ j, 0 < π.ofLp j := fun j ↦ gibbsWeight_pos c ε hJ hν x v j
  have hB_proj : B * projJ J = B :=
    mul_projJ_eq_self_of_mulVec_vJ (hesshEps_mulVec_vJ hJ c ε hν x v)
  have hB_diag : B * Matrix.diagonal (fun j ↦ (π.ofLp j)⁻¹) =
      ε⁻¹ • (1 - Matrix.vecMulVec π.ofLp (fun _ ↦ 1)) := by
    dsimp only [B]
    rw [hesshEps_def, Matrix.smul_mul, Matrix.sub_mul, Matrix.diagonal_mul_diagonal]
    congr 1; ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; field_simp [(hπ_pos i).ne']; ring
    · simp only [hij, ite_false]; field_simp [(hπ_pos j).ne']; ring
  have hones : Matrix.vecMulVec π.ofLp (fun _ : Fin J ↦ (1 : ℝ)) * projJ J = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, projJ_apply, Matrix.zero_apply,
      mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    field_simp [hJ0]; ring
  calc B * (ε • (projJ J * Matrix.diagonal (fun j ↦ (π.ofLp j)⁻¹) * projJ J))
      = ε • ((B * projJ J) * Matrix.diagonal (fun j ↦ (π.ofLp j)⁻¹) * projJ J) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = ε • (B * Matrix.diagonal (fun j ↦ (π.ofLp j)⁻¹) * projJ J) := by rw [hB_proj]
    _ = (ε * ε⁻¹) • ((1 - Matrix.vecMulVec π.ofLp (fun _ ↦ 1)) * projJ J) := by
        rw [hB_diag, Matrix.smul_mul, smul_smul]
    _ = projJ J := by rw [mul_inv_cancel₀ hε.ne', one_smul, Matrix.sub_mul, Matrix.one_mul,
        hones, sub_zero]

end HessH

section SN

variable {X Ω : Type*} {J : ℕ}

/-- `snH` is Hermitian. -/
theorem snH_isHermitian (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    (Xseq : ℕ → Ω → X) (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    (snH c ε ν Xseq V n ω).IsHermitian := by
  rw [snH_def]
  induction n with
  | zero => simpa using isHermitian_projJ
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← add_assoc]
    exact ih.add (hesshEps_isHermitian c ε ν _ _)

/-- `snH` is positive semidefinite for `0 < J`, `0 ≤ ε`, and `∀ j, 0 < ν j`. -/
theorem snH_posSemidef (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    (snH c ε ν Xseq V n ω).PosSemidef := by
  rw [snH_def]
  induction n with
  | zero => simpa using posSemidef_projJ hJ
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← add_assoc]
    exact ih.add (hesshEps_posSemidef hJ c hε hν _ _)

/-- `snH *ᵥ v_J = 0` when `0 < J` and `∀ j, 0 < ν j`. -/
theorem snH_mulVec_vJ (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ) {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X) (V : ℕ → Ω → EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) :
    (snH c ε ν Xseq V n ω).mulVec (vJ J).ofLp = 0 := by
  rw [snH_def]
  induction n with
  | zero => simpa using projJ_mulVec_vJ hJ
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← add_assoc, Matrix.add_mulVec, ih, zero_add]
    exact hesshEps_mulVec_vJ hJ c ε hν _ _

/-- `P_J ≤ ℍ_n` in the Loewner order. -/
theorem projJ_le_snH (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    projJ J ≤ snH c ε ν Xseq V n ω := by
  rw [Matrix.le_iff, snH_def, add_sub_cancel_left]
  induction n with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    exact ih.add (hesshEps_posSemidef hJ c hε hν _ _)

/-- `ℍ_n * ℍ_n⁻ = P_J`. -/
theorem snH_mul_covariancePseudoInverse (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    snH c ε ν Xseq V n ω * (snH c ε ν Xseq V n ω).covariancePseudoInverse = projJ J := by
  set H := snH c ε ν Xseq V n ω
  have hHpsd := snH_posSemidef hJ c hε hν Xseq V n ω
  have hHv := snH_mulVec_vJ hJ c ε hν Xseq V n ω
  have hle := projJ_le_snH hJ c hε hν Xseq V n ω
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul_covariancePseudoInverse hHpsd]
  have hrange : LinearMap.range H.toEuclideanLin = vJOrth J := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [mem_vJOrth_iff_inner, real_inner_comm]
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHpsd.isHermitian
      rw [hsym x (vJ J), (mulVec_vJ_eq_zero_iff_toEuclideanLin H).mp hHv, inner_zero_right]
    · have hinj : Function.Injective (H.toEuclideanLin.domRestrict (vJOrth J)) := by
        rw [injective_iff_map_eq_zero]
        intro ⟨v, hv⟩ h0
        have hHv0 : H.toEuclideanLin v = 0 := h0
        have hsub := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v.ofLp
        simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, dotProduct_sub,
          dot_mulVec_eq_inner] at hsub
        rw [hHv0, inner_zero_right, (projJ_mulVec_eq_self_iff hJ v).mpr hv,
          real_inner_self_eq_norm_sq] at hsub
        exact Subtype.ext
          (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
      have hle_rank := Submodule.finrank_mono
        (s := LinearMap.range (H.toEuclideanLin.domRestrict (vJOrth J)))
        (t := LinearMap.range H.toEuclideanLin)
        (by rintro _ ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩)
      rwa [LinearMap.finrank_range_of_inj hinj] at hle_rank
  exact starProjection_eq_projJ_of_range_eq_vJOrth hJ hrange

/-- Decomposition `𝕊_n = ℍ_n + v_J v_Jᵀ`. -/
theorem snS_eq_snH_add_vJ (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    snS c ε ν Xseq V n ω =
      snH c ε ν Xseq V n ω + Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp := by
  rw [snS_def, snH_def, projJ_def]; abel

/-- `𝕊_n` is positive definite when `0 < J`, `0 ≤ ε`, and `∀ j, 0 < ν j`. -/
theorem snS_posDef (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    (snS c ε ν Xseq V n ω).PosDef := by
  rw [snS_def]
  induction n with
  | zero => simpa using Matrix.PosDef.one
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← add_assoc]
    exact ih.add_posSemidef (hesshEps_posSemidef hJ c hε hν _ _)

/-- Inverse decomposition `𝕊_n⁻¹ = ℍ_n⁻ + v_J v_Jᵀ`. -/
theorem snS_inv_eq_snH_pseudoinv_add_vJ (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    (snS c ε ν Xseq V n ω)⁻¹ =
      (snH c ε ν Xseq V n ω).covariancePseudoInverse +
        Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp := by
  set H := snH c ε ν Xseq V n ω
  have hH_psd := snH_posSemidef hJ c hε hν Xseq V n ω
  have hHv := snH_mulVec_vJ hJ c ε hν Xseq V n ω
  have hHinv_v := covariancePseudoInverse_mulVec_vJ hH_psd.isHermitian hHv
  have hHinv_tr : H.covariancePseudoInverseᵀ = H.covariancePseudoInverse := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (posSemidef_covariancePseudoInverse H).isHermitian.eq]
  have hv_Hinv : Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp * H.covariancePseudoInverse = 0 := by
    have ht : (H.covariancePseudoInverse * Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp)ᵀ = 0 := by
      rw [mul_vecMulVec_eq, hHinv_v]; ext i j; simp
    rwa [Matrix.transpose_mul, Matrix.transpose_vecMulVec, hHinv_tr] at ht
  refine Matrix.inv_eq_right_inv ?_
  rw [snS_eq_snH_add_vJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    snH_mul_covariancePseudoInverse hJ c hε hν Xseq V n ω, mul_vecMulVec_eq, hHv,
    hv_Hinv, Matrix.vecMulVec_mul_vecMulVec, dotProduct_vJ_self hJ, one_smul]
  have hzv : Matrix.vecMulVec (0 : Fin J → ℝ) (vJ J).ofLp = 0 := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hzv, add_zero, zero_add, projJ_def]; abel

/-- **SN recursive pseudoinverse formula (`\eqref{eq:rec_inv_Sn}`, `(A.10)`)**:
`ℍ_{n+1}⁻ = P_J (ℍ_n + ε⁻¹ diag(π_{n+1}))⁻¹ P_J`. -/
theorem snH_succ_covariancePseudoInverse_eq (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    let π := gibbsWeight c ε ν (Xseq (n + 1) ω) (V n ω)
    (snH c ε ν Xseq V (n + 1) ω).covariancePseudoInverse =
      projJ J * (snH c ε ν Xseq V n ω + ε⁻¹ • Matrix.diagonal π.ofLp)⁻¹ * projJ J := by
  dsimp only
  set π := gibbsWeight c ε ν (Xseq (n + 1) ω) (V n ω)
  set H := snH c ε ν Xseq V n ω
  set H' := snH c ε ν Xseq V (n + 1) ω
  set K := H + ε⁻¹ • Matrix.diagonal π.ofLp
  set M := projJ J * K⁻¹ * projJ J
  have hH_psd := snH_posSemidef hJ c hε.le hν Xseq V n ω
  have hH'_psd := snH_posSemidef hJ c hε.le hν Xseq V (n + 1) ω
  have hH_v := snH_mulVec_vJ hJ c ε hν Xseq V n ω
  have hH'_v := snH_mulVec_vJ hJ c ε hν Xseq V (n + 1) ω
  have hπ_pos : ∀ j, 0 < π.ofLp j := fun j ↦ gibbsWeight_pos c ε hJ hν _ _ j
  have hK_pd : K.PosDef := by
    rw [show K = ε⁻¹ • Matrix.diagonal π.ofLp + H from add_comm _ _]
    exact ((Matrix.PosDef.diagonal hπ_pos).smul (inv_pos.mpr hε)).add_posSemidef hH_psd
  have hKv : K.mulVec (vJ J).ofLp = (ε * Real.sqrt J)⁻¹ • π.ofLp := by
    dsimp only [K]
    rw [Matrix.add_mulVec, hH_v, zero_add]
    ext i
    simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal, vJ_ofLp_apply, mul_comm, mul_assoc]
  have hKinv_p : K⁻¹.mulVec π.ofLp = (ε * Real.sqrt J) • (vJ J).ofLp := by
    have h1 : K.mulVec ((ε * Real.sqrt J) • (vJ J).ofLp) = π.ofLp := by
      rw [Matrix.mulVec_smul, hKv, smul_smul,
        mul_inv_cancel₀ (mul_ne_zero hε.ne' (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hJ))),
        one_smul]
    calc K⁻¹.mulVec π.ofLp = (K⁻¹ * K).mulVec ((ε * Real.sqrt J) • (vJ J).ofLp) := by
          rw [← Matrix.mulVec_mulVec, h1]
      _ = (ε * Real.sqrt J) • (vJ J).ofLp := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det K).mp hK_pd.isUnit),
            Matrix.one_mulVec]
  have hH'_split : H' = K - ε⁻¹ • Matrix.vecMulVec π.ofLp π.ofLp := by
    have hsucc : H' = H + hesshEps c ε ν (Xseq (n + 1) ω) (V n ω) := by
      simp only [H', H, snH_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.add_sub_cancel]
      abel
    rw [hsucc, hesshEps_def, smul_sub]; dsimp only [K, π]; abel
  have hp_Kinv_proj : Matrix.vecMulVec π.ofLp π.ofLp * K⁻¹ * projJ J = 0 := by
    have hKinv_tr : K⁻¹ᵀ = K⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hK_pd.inv.isHermitian.eq]
    have hrow : π.ofLp ᵥ* K⁻¹ = (ε * Real.sqrt J) • (vJ J).ofLp := by
      rw [← Matrix.mulVec_transpose, hKinv_tr, hKinv_p]
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hsum : ∑ l : Fin J, (∑ k : Fin J, π.ofLp i * π.ofLp k * K⁻¹ k l) * projJ J l j =
        π.ofLp i * ∑ l : Fin J, (π.ofLp ᵥ* K⁻¹) l * projJ J l j := by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hPmul : ((vJ J).ofLp ᵥ* projJ J) j = 0 := by
      simpa [← Matrix.mulVec_transpose, projJ_transpose] using congrFun (projJ_mulVec_vJ hJ) j
    rw [hsum, hrow]
    have hfac : ∑ l : Fin J, ((ε * Real.sqrt J) • (vJ J).ofLp) l * projJ J l j =
        (ε * Real.sqrt J) * ((vJ J).ofLp ᵥ* projJ J) j := by
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, hPmul, mul_zero, mul_zero]
  have hH'M : H' * M = projJ J := by
    calc H' * M = (H' * projJ J) * K⁻¹ * projJ J := by simp only [M, Matrix.mul_assoc]
      _ = H' * K⁻¹ * projJ J := by rw [mul_projJ_eq_self_of_mulVec_vJ hH'_v]
      _ = (K - ε⁻¹ • Matrix.vecMulVec π.ofLp π.ofLp) * K⁻¹ * projJ J := by rw [hH'_split]
      _ = K * K⁻¹ * projJ J - ε⁻¹ • (Matrix.vecMulVec π.ofLp π.ofLp * K⁻¹ * projJ J) := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
      _ = projJ J := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp hK_pd.isUnit),
            Matrix.one_mul, hp_Kinv_proj, smul_zero, sub_zero]
  have hM_herm : M.IsHermitian := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose] using
      isHermitian_conjTranspose_mul_mul (projJ J) hK_pd.inv.isHermitian
  have hMH' : M * H' = projJ J := by
    have ht := congrArg Matrix.transpose hH'M
    rwa [Matrix.transpose_mul, projJ_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hM_herm.eq, ← Matrix.conjTranspose_eq_transpose_of_trivial, hH'_psd.isHermitian.eq] at ht
  refine (eq_covariancePseudoInverse_of_penrose hH'_psd ?_ ?_ ?_ ?_).symm
  · rw [hH'M]; exact projJ_mul_eq_self_of_isHermitian hH'_psd.isHermitian hH'_v
  · rw [hMH', show projJ J * M = M from by
      simp only [M, ← Matrix.mul_assoc, projJ_mul_projJ hJ]]
  · rw [hH'M]; exact isHermitian_projJ
  · rw [hMH']; exact isHermitian_projJ

/-- **Repaired second SN recursive pseudoinverse formula (`\eqref{eq:rec_inv_Sn2}`, `(A.11)`)**:
`ℍ_{n+1}⁻ = ℍ_n⁻ - ℍ_n⁻ (ℍ_n⁻ + ε P_J diag(π_{n+1}⁻¹) P_J + v_J v_Jᵀ)⁻¹ ℍ_n⁻`. -/
theorem snH_succ_covariancePseudoInverse_eq_sub (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    let Hn := (snH c ε ν Xseq V n ω).covariancePseudoInverse
    let π := gibbsWeight c ε ν (Xseq (n + 1) ω) (V n ω)
    let πInv : Fin J → ℝ := fun j ↦ (π.ofLp j)⁻¹
    (snH c ε ν Xseq V (n + 1) ω).covariancePseudoInverse =
      Hn - Hn * (Hn + ε • (projJ J * Matrix.diagonal πInv * projJ J) +
        Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp)⁻¹ * Hn := by
  dsimp only
  set A := snH c ε ν Xseq V n ω
  set Hn := A.covariancePseudoInverse
  set π := gibbsWeight c ε ν (Xseq (n + 1) ω) (V n ω)
  set πInv : Fin J → ℝ := fun j ↦ (π.ofLp j)⁻¹
  set B := hesshEps c ε ν (Xseq (n + 1) ω) (V n ω)
  set Bpinv := ε • (projJ J * Matrix.diagonal πInv * projJ J)
  set W := Hn + Bpinv + Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp
  set N := Hn - Hn * W⁻¹ * Hn
  have hA_psd := snH_posSemidef hJ c hε.le hν Xseq V n ω
  have hB_psd := hesshEps_posSemidef hJ c hε.le hν (Xseq (n + 1) ω) (V n ω)
  have hH'_eq : snH c ε ν Xseq V (n + 1) ω = A + B := by
    simp only [snH_def, A, B, Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.add_sub_cancel]; abel
  have hH'_psd := hA_psd.add hB_psd
  have hBv := hesshEps_mulVec_vJ hJ c ε hν (Xseq (n + 1) ω) (V n ω)
  have hAv := snH_mulVec_vJ hJ c ε hν Xseq V n ω
  have hπ_pos : ∀ j, 0 < π.ofLp j := fun j ↦ gibbsWeight_pos c ε hJ hν _ _ j
  have hW_pd : W.PosDef := by
    have hD_pd := Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (hπ_pos j)
    have hBpinv_psd : Bpinv.PosSemidef := by
      have h1 := hD_pd.posSemidef.conjTranspose_mul_mul_same (projJ J)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose] at h1
      exact h1.smul hε.le
    have hS_pd : (Bpinv + Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (hBpinv_psd.isHermitian.add (Matrix.posSemidef_vecMulVec_self_star _).isHermitian)
        fun x hx ↦ ?_
      let v : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 x
      have hv0 : v ≠ 0 := fun h ↦ hx (by ext i; exact congrArg (·.ofLp i) h)
      let u : EuclideanSpace ℝ (Fin J) := (projJ J).toEuclideanLin v
      have hu_eq : u.ofLp = (projJ J).mulVec x := rfl
      have hdotB : star x ⬝ᵥ Bpinv.mulVec x =
          ε * (u.ofLp ⬝ᵥ (Matrix.diagonal πInv).mulVec u.ofLp) := by
        calc star x ⬝ᵥ Bpinv.mulVec x
            = ε * (x ⬝ᵥ (projJ J * (Matrix.diagonal πInv * projJ J)).mulVec x) := by
              simp only [Bpinv, star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
                Matrix.mul_assoc]
          _ = ε * ((x ᵥ* projJ J) ⬝ᵥ (Matrix.diagonal πInv).mulVec (projJ J *ᵥ x)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = ε * (u.ofLp ⬝ᵥ (Matrix.diagonal πInv).mulVec u.ofLp) := by
              rw [← Matrix.mulVec_transpose, projJ_transpose, ← hu_eq]
      have hdotV : star x ⬝ᵥ (Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp).mulVec x =
          ⟪vJ J, v⟫_ℝ ^ 2 := by
        have hd : x ⬝ᵥ (vJ J).ofLp = ⟪vJ J, v⟫_ℝ := by
          simp [PiLp.inner_apply, dotProduct, v]
        simp only [star_trivial, mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul,
          dotProduct_comm _ x, hd, sq]
      rw [Matrix.add_mulVec, dotProduct_add, hdotB, hdotV]
      by_cases hu0 : u = 0
      · have hv_mem : v = ⟪vJ J, v⟫_ℝ • vJ J := by
          have hlin := projJ_mulVec v
          change u = v - ⟪vJ J, v⟫_ℝ • vJ J at hlin
          rw [hu0] at hlin; exact eq_of_sub_eq_zero hlin.symm
        have hc0 : ⟪vJ J, v⟫_ℝ ≠ 0 := fun h ↦ hv0 (by rw [hv_mem, h, zero_smul])
        simp only [hu0, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add]
        exact sq_pos_of_ne_zero hc0
      · have hu_ne : u.ofLp ≠ 0 := fun h ↦ hu0 (by ext i; exact congrFun h i)
        have hposB := mul_pos hε (by simpa using hD_pd.re_dotProduct_pos hu_ne)
        linarith [sq_nonneg ⟪vJ J, v⟫_ℝ]
    rw [show W = (Bpinv + Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp) + Hn by
      dsimp only [W]; abel]
    exact hS_pd.add_posSemidef (posSemidef_covariancePseudoInverse A)
  have hBW : B * W = B * Hn + projJ J := by
    have hBvJ : B * Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp = 0 := by
      rw [mul_vecMulVec_eq, hBv]; ext i j; simp
    rw [show W = Hn + Bpinv + Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp from rfl,
      Matrix.mul_add, Matrix.mul_add, hesshEps_mul_pinv hJ c hε hν _ _, hBvJ, add_zero]
  have hAB_Hn : (A + B) * Hn = B * W := by
    rw [Matrix.add_mul, snH_mul_covariancePseudoInverse hJ c hε.le hν Xseq V n ω, hBW, add_comm]
  have hAB_N : (A + B) * N = projJ J := by
    calc (A + B) * N = (A + B) * Hn - ((A + B) * Hn) * W⁻¹ * Hn := by
          simp only [N, Matrix.mul_sub, Matrix.mul_assoc]
      _ = B * W - B * (W * W⁻¹) * Hn := by rw [hAB_Hn, Matrix.mul_assoc B W W⁻¹]
      _ = projJ J := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det W).mp hW_pd.isUnit),
            Matrix.mul_one, hBW, add_comm (B * Hn), add_sub_cancel_right]
  have hN_herm : N.IsHermitian := by
    have hHn_herm := (posSemidef_covariancePseudoInverse A).isHermitian
    have hconj : Hn * W⁻¹ * Hn = Hnᴴ * W⁻¹ * Hn := by
      rw [hHn_herm.eq]
    refine hHn_herm.sub ?_
    rw [hconj]
    exact isHermitian_conjTranspose_mul_mul Hn hW_pd.inv.isHermitian
  have hN_AB : N * (A + B) = projJ J := by
    have ht := congrArg Matrix.transpose hAB_N
    rwa [Matrix.transpose_mul, projJ_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hN_herm.eq, ← Matrix.conjTranspose_eq_transpose_of_trivial, hH'_psd.isHermitian.eq] at ht
  have hPN : projJ J * N = N :=
    projJ_mul_eq_self_of_isHermitian hN_herm (by
      have hHnv := covariancePseudoInverse_mulVec_vJ hA_psd.isHermitian hAv
      dsimp only [N]
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hHnv,
        Matrix.mulVec_zero, sub_self])
  rw [hH'_eq]
  refine (eq_covariancePseudoInverse_of_penrose hH'_psd ?_ ?_ ?_ ?_).symm
  · rw [hAB_N]; exact projJ_mul_eq_self_of_isHermitian hH'_psd.isHermitian
      (by rw [Matrix.add_mulVec, hAv, hBv, add_zero])
  · rw [hN_AB, hPN]
  · rw [hAB_N]; exact isHermitian_projJ
  · rw [hN_AB]; exact isHermitian_projJ

end SN

end StochasticNewtonPseudoinverse

end Papers.arxiv_2107_05291
