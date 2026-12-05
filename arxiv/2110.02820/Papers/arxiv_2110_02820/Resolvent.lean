module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Joel A. Tropp, Madeleine
   Udell, "Randomized Nyström Preconditioning", arXiv:2110.02820,
   https://arxiv.org/abs/2110.02820, DOI: https://doi.org/10.1137/21m1466244. Original paper
   copyright (c) 2021 Zachary Frangella, Joel A. Tropp, Madeleine Udell, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02820.Defs
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Resolvent Dominance, Regularized-Inverse Error, Spectral Truncation, and Woodbury Inversion

Deterministic resolvent and regularized-inverse approximation theory for real symmetric positive
semidefinite matrices `A : Matrix (Fin n) (Fin n) ℝ`, including Bhatia's resolvent inequality for
every unitarily invariant norm, the regularized-inverse operator-norm error bound with sharpness
attainment by the best rank-`l` spectral truncation `bestRankApprox`, and the
Sherman–Morrison–Woodbury regularized inversion identity.

## Main declarations

- **Resolvent eigenvalue dominance, unitarily invariant norm inequality, regularized-inverse error,
  and spectral truncation**:
  `Papers.arxiv_2110_02820.posSemidef_inv_add_one_sub`,
  `Papers.arxiv_2110_02820.posSemidef_mul_add_one_inv`,
  `Papers.arxiv_2110_02820.nthEig_inv_add_one_sub_le`,
  `Papers.arxiv_2110_02820.unitarilyInvariantSeminorm_inv_add_one_sub_le`,
  `Papers.arxiv_2110_02820.opNorm_inv_add_one_sub_le`,
  `Papers.arxiv_2110_02820.opNorm_regInv_sub_le`,
  `Papers.arxiv_2110_02820.bestRankApprox`,
  `Papers.arxiv_2110_02820.bestRankApprox_def`,
  `Papers.arxiv_2110_02820.posSemidef_bestRankApprox`,
  `Papers.arxiv_2110_02820.posSemidef_sub_bestRankApprox`,
  `Papers.arxiv_2110_02820.bestRankApprox_le`,
  `Papers.arxiv_2110_02820.rank_bestRankApprox_le`,
  `Papers.arxiv_2110_02820.opNorm_sub_bestRankApprox_eq`,
  `Papers.arxiv_2110_02820.opNorm_regInv_sub_bestRankApprox_eq`.
- **Woodbury regularized inversion**: `Papers.arxiv_2110_02820.regInv_eq_woodbury`.

## Source correspondence

- `RegularizedInverse.tex`, `NystromSketchSolve.tex`, and
  `arxiv_supplement.tex` (`arXiv:2110.02820`):
  - ``: `nthEig_inv_add_one_sub_le`,
    `unitarilyInvariantSeminorm_inv_add_one_sub_le`, `opNorm_inv_add_one_sub_le`.
  - ``: `opNorm_regInv_sub_le`, `bestRankApprox`,
    `opNorm_regInv_sub_bestRankApprox_eq`.
  - ``: `regInv_eq_woodbury`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02820

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Resolvent dominance, regularized-inverse error, and spectral truncation -/

section RegularizedInverse

private lemma cfcSqrt_transpose_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

/-- For positive semidefinite `X` and `Y`, `(X + 1)⁻¹ - (X + Y + 1)⁻¹` is positive semidefinite.
-/
theorem posSemidef_inv_add_one_sub {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ((X + 1)⁻¹ - (X + Y + 1)⁻¹).PosSemidef := by
  have hX1 : (X + 1).PosDef := by rw [add_comm]; exact Matrix.PosDef.one.add_posSemidef hX
  have hle : X + 1 ≤ X + Y + 1 := by
    rw [Matrix.le_iff]
    simpa only [add_sub_add_right_eq_sub, add_sub_cancel_left] using hY
  exact Matrix.le_iff.mp (hX1.inv_le_inv hle)

/-- For positive semidefinite `Y`, `Y * (Y + 1)⁻¹` is positive semidefinite (and equals
`1 - (Y + 1)⁻¹`). -/
theorem posSemidef_mul_add_one_inv {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosSemidef) :
    (Y * (Y + 1)⁻¹).PosSemidef := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Y + 1 := by
    rw [Matrix.le_iff, add_sub_cancel_right]; exact hY
  have hinv : (Y + 1)⁻¹ ≤ 1 := by simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv h1
  have hY1 : (Y + 1).PosDef := by rw [add_comm]; exact Matrix.PosDef.one.add_posSemidef hY
  have hdet : IsUnit (Y + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hY1.isUnit
  have heq : 1 - (Y + 1)⁻¹ = Y * (Y + 1)⁻¹ := by
    calc 1 - (Y + 1)⁻¹ = (Y + 1) * (Y + 1)⁻¹ - 1 * (Y + 1)⁻¹ := by
          rw [Matrix.mul_nonsing_inv (Y + 1) hdet, Matrix.one_mul]
      _ = Y * (Y + 1)⁻¹ := by rw [← Matrix.sub_mul, add_sub_cancel_right]
  rw [← heq]
  exact Matrix.le_iff.mp hinv

/-- Eigenvalue dominance for regularized resolvents (Bhatia): for positive semidefinite `X` and
`Y`, every sorted eigenvalue of `(X + 1)⁻¹ - (X + Y + 1)⁻¹` is bounded above by the corresponding
sorted eigenvalue of `Y * (Y + 1)⁻¹`. -/
theorem nthEig_inv_add_one_sub_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (j : ℕ) :
    nthEig (posSemidef_inv_add_one_sub hX hY).isHermitian j ≤
      nthEig (posSemidef_mul_add_one_inv hY).isHermitian j := by
  let A : Matrix (Fin n) (Fin n) ℝ := X + 1
  have hA : A.PosDef := by dsimp [A]; rw [add_comm]; exact Matrix.PosDef.one.add_posSemidef hX
  have hA_symm : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Y
  have hS_symm : Sᵀ = S := cfcSqrt_transpose_real Y
  have hSS : S * S = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  let P : Matrix (Fin n) (Fin n) ℝ := S * A⁻¹ * S
  have hP : P.PosSemidef := by
    have hP' : P = S * A⁻¹ * Sᴴ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm]
    rw [hP']; exact hA.inv.posSemidef.mul_mul_conjTranspose_same S
  have h1P : (1 + P).PosDef := Matrix.PosDef.one.add_posSemidef hP
  let Q : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (1 + P)
  have hQ_unit : IsUnit Q := h1P.isStrictlyPositive.isUnit_cfcSqrt (1 + P)
  have hQ_symm : Qᵀ = Q := cfcSqrt_transpose_real (1 + P)
  have hQQ : Q * Q = 1 + P := CFC.sqrt_mul_sqrt_self (1 + P) h1P.posSemidef.nonneg
  let R : Matrix (Fin n) (Fin n) ℝ := Q⁻¹
  have hR_symm : Rᵀ = R := by rw [Matrix.transpose_nonsing_inv, hQ_symm]
  have hRR : R * R = (1 + P)⁻¹ := by rw [← Matrix.mul_inv_rev, hQQ]
  let L : Matrix (Fin n) (Fin n) ℝ := A⁻¹ * S * R
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have h1P_det : IsUnit (1 + P).det := (Matrix.isUnit_iff_isUnit_det _).mp h1P.isUnit
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ_unit
  have hAY_inv : (A + Y)⁻¹ = A⁻¹ - A⁻¹ * S * (1 + P)⁻¹ * S * A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : (A + Y) * A⁻¹ = 1 + S * S * A⁻¹ := by
      rw [Matrix.add_mul, Matrix.mul_nonsing_inv A hA_det, hSS]
    have h2 : (A + Y) * (A⁻¹ * S * (1 + P)⁻¹ * S * A⁻¹) = S * S * A⁻¹ := by
      calc (A + Y) * (A⁻¹ * S * (1 + P)⁻¹ * S * A⁻¹)
          = A * (A⁻¹ * S * (1 + P)⁻¹ * S * A⁻¹) +
              (S * S) * (A⁻¹ * S * (1 + P)⁻¹ * S * A⁻¹) := by
              rw [hSS, Matrix.add_mul]
        _ = (A * A⁻¹) * S * (1 + P)⁻¹ * S * A⁻¹ +
              S * (S * A⁻¹ * S) * (1 + P)⁻¹ * S * A⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (S * (1 : Matrix (Fin n) (Fin n) ℝ) + S * P) * (1 + P)⁻¹ * S * A⁻¹ := by
              rw [Matrix.mul_nonsing_inv A hA_det, Matrix.one_mul, Matrix.mul_one]
              simp only [P, Matrix.add_mul]
        _ = S * ((1 + P) * (1 + P)⁻¹) * S * A⁻¹ := by
              rw [← Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = S * S * A⁻¹ := by
              rw [Matrix.mul_nonsing_inv (1 + P) h1P_det, Matrix.mul_one]
    rw [Matrix.mul_sub, h1, h2, add_sub_cancel_right]
  have hLt : Lᵀ = R * S * A⁻¹ := by
    dsimp [L]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hR_symm, hS_symm,
      Matrix.transpose_nonsing_inv, hA_symm]
    simp only [Matrix.mul_assoc]
  have hLLt : L * Lᵀ = (X + 1)⁻¹ - (X + Y + 1)⁻¹ := by
    have hXY1 : X + Y + 1 = A + Y := by dsimp [A]; abel
    calc L * Lᵀ = A⁻¹ * S * (R * R) * S * A⁻¹ := by
          dsimp [L]; rw [hLt]; simp only [Matrix.mul_assoc]
      _ = A⁻¹ - (A + Y)⁻¹ := by rw [hRR, hAY_inv, sub_sub_cancel]
      _ = (X + 1)⁻¹ - (X + Y + 1)⁻¹ := by rw [← hXY1]
  have hAinv_le : A⁻¹ ≤ 1 := by
    have h1_le : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ A := by
      rw [Matrix.le_iff]; simpa only [A, add_sub_cancel_right] using hX
    simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv h1_le
  have hAinv_sq_le : A⁻¹ * A⁻¹ ≤ A⁻¹ := by
    let T : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A⁻¹
    have hTT : T * T = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
    have hdiff : A⁻¹ - A⁻¹ * A⁻¹ = T * (1 - A⁻¹) * Tᴴ := by
      calc A⁻¹ - A⁻¹ * A⁻¹ = T * T - (T * T) * (T * T) := by rw [hTT]
        _ = T * (1 - A⁻¹) * T := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hTT]
              simp only [Matrix.mul_assoc]
        _ = T * (1 - A⁻¹) * Tᴴ := by
              rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_real]
    rw [Matrix.le_iff, hdiff]
    exact (Matrix.le_iff.mp hAinv_le).mul_mul_conjTranspose_same T
  have hLtL_le_RPR : Lᵀ * L ≤ R * P * R := by
    have hLtL : Lᵀ * L = R * S * (A⁻¹ * A⁻¹) * S * R := by
      dsimp [L]; rw [hLt]; simp only [Matrix.mul_assoc]
    have hdiff : R * P * R - Lᵀ * L = (R * S) * (A⁻¹ - A⁻¹ * A⁻¹) * (R * S)ᴴ := by
      rw [hLtL, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hS_symm,
        hR_symm]
      dsimp [P]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [Matrix.le_iff, hdiff]
    exact (Matrix.le_iff.mp hAinv_sq_le).mul_mul_conjTranspose_same (R * S)
  have hRPR_eq : R * P * R = 1 - (1 + P)⁻¹ := by
    have hRQ : R * (1 + P) = (1 + P) * R := by
      calc R * (1 + P) = Q⁻¹ * (Q * Q) := by dsimp [R]; rw [← hQQ]
        _ = (Q⁻¹ * Q) * Q := by simp only [Matrix.mul_assoc]
        _ = Q := by rw [Matrix.nonsing_inv_mul Q hQ_det, Matrix.one_mul]
        _ = Q * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_one]
        _ = (1 + P) * R := by dsimp [R]; rw [← hQQ]; simp only [Matrix.mul_assoc]
    have hRP : R * P = P * R := by
      have hsum : R + R * P = R + P * R := by
        calc R + R * P = R * (1 + P) := by rw [Matrix.mul_add, Matrix.mul_one]
          _ = (1 + P) * R := hRQ
          _ = R + P * R := by rw [Matrix.add_mul, Matrix.one_mul]
      exact add_left_cancel hsum
    calc R * P * R = P * (R * R) := by rw [hRP, Matrix.mul_assoc]
      _ = ((1 + P) - 1) * (1 + P)⁻¹ := by rw [hRR, add_sub_cancel_left]
      _ = 1 - (1 + P)⁻¹ := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_nonsing_inv (1 + P) h1P_det]
  have hP_le_Y : P ≤ Y := by
    have hdiff : Y - P = S * (1 - A⁻¹) * Sᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hSS]
    rw [Matrix.le_iff, hdiff]
    exact (Matrix.le_iff.mp hAinv_le).mul_mul_conjTranspose_same S
  have hRPR_le_Y : R * P * R ≤ Y * (Y + 1)⁻¹ := by
    have hinv_le : (1 + Y)⁻¹ ≤ (1 + P)⁻¹ := h1P.inv_le_inv (add_le_add le_rfl hP_le_Y)
    have hY1 : (Y + 1).PosDef := by rw [add_comm]; exact Matrix.PosDef.one.add_posSemidef hY
    have hY1_det : IsUnit (Y + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hY1.isUnit
    have heq : 1 - (1 + Y)⁻¹ = Y * (Y + 1)⁻¹ := by
      rw [add_comm (1 : Matrix (Fin n) (Fin n) ℝ) Y]
      calc 1 - (Y + 1)⁻¹ = (Y + 1) * (Y + 1)⁻¹ - 1 * (Y + 1)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (Y + 1) hY1_det, Matrix.one_mul]
        _ = Y * (Y + 1)⁻¹ := by rw [← Matrix.sub_mul, add_sub_cancel_right]
    rw [hRPR_eq, ← heq]; exact sub_le_sub_left hinv_le 1
  have hLtL_psd : (Lᵀ * L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hLtL_le_Y := nthEig_le_of_le hLtL_psd.isHermitian
    (posSemidef_mul_add_one_inv hY).isHermitian (hLtL_le_RPR.trans hRPR_le_Y) j
  have hLLt_eq_LtL : nthEig (posSemidef_inv_add_one_sub hX hY).isHermitian j =
      nthEig hLtL_psd.isHermitian j := by
    by_cases hj : j < n
    · rw [nthEig_of_lt _ hj, nthEig_of_lt _ hj]
      have hsing := L.toEuclideanLin.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint
        _root_.finrank_euclideanSpace _root_.finrank_euclideanSpace
        (by simpa using hj) (by simpa using hj)
      have hlin1 : LinearMap.adjoint L.toEuclideanLin ∘ₗ L.toEuclideanLin =
          (Lᵀ * L).toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
          ← Matrix.toLpLin_mul_same]
      have hlin2 : L.toEuclideanLin ∘ₗ LinearMap.adjoint L.toEuclideanLin =
          ((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
          ← Matrix.toLpLin_mul_same, hLLt]
      have h1 : L.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues
          _root_.finrank_euclideanSpace ⟨j, by simpa using hj⟩ =
          hLtL_psd.isHermitian.eigenvalues₀ ⟨j, by simpa using hj⟩ :=
        LinearMap.IsSymmetric.eigenvalues_congr hlin1 _ _ _ ▸ rfl
      have h2 : L.toEuclideanLin.isSymmetric_self_comp_adjoint.eigenvalues
          _root_.finrank_euclideanSpace ⟨j, by simpa using hj⟩ =
          (posSemidef_inv_add_one_sub hX hY).isHermitian.eigenvalues₀
            ⟨j, by simpa using hj⟩ :=
        LinearMap.IsSymmetric.eigenvalues_congr hlin2 _ _ _ ▸ rfl
      rw [← h1, ← h2, hsing]
    · rw [nthEig_of_ge _ (not_lt.mp hj), nthEig_of_ge _ (not_lt.mp hj)]
  exact hLLt_eq_LtL.symm ▸ hLtL_le_Y

private lemma singularValues_toEuclideanLin_eq_nthEig {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (i : Fin n) :
    M.toEuclideanLin.singularValues i = nthEig hM.isHermitian i := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let σ : Fin n ≃ Fin n := c.trans e
  let U0 : Matrix (Fin n) (Fin n) ℝ := hM.isHermitian.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := U0.submatrix id σ
  have hU0tU0 : U0ᵀ * U0 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    ext r s
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    have hUij := congrFun (congrFun hU0tU0 (σ r)) (σ s)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, σ.apply_eq_iff_eq]
      using hUij
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hVtV
  let U : Matrix.unitaryGroup (Fin n) ℝ := ⟨V, hV_unit⟩
  let d : Fin n → ℝ := fun j ↦ nthEig hM.isHermitian j
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ nthEig_nonneg hM j
  have hd_anti : Antitone d := fun j k hjk ↦ nthEig_antitone hM hjk
  have hspec0 : M = U0 * Matrix.diagonal hM.isHermitian.eigenvalues * U0ᵀ := by
    simpa only [U0, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hM.isHermitian.spectral_theorem
  have hspec : M = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
      ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    have hVstar : ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Vᵀ := by
      simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hVstar]
    refine hspec0.trans ?_
    ext r s
    simp only [U, V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    refine (Equiv.sum_comp σ fun j ↦ U0 r j * hM.isHermitian.eigenvalues j * U0 s j).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heig : hM.isHermitian.eigenvalues (σ j) = d j := by
      dsimp only [d]
      rw [nthEig_of_lt _ j.isLt]
      exact hM.isHermitian.eigenvalues_apply_equivOfCardEq (c j)
    rw [heig]
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    M d hd_nn hd_anti U (star U) hspec i

/-- **Bhatia's resolvent inequality for every unitarily invariant norm (``,
`arxiv_supplement.tex:58-62`)**: for positive semidefinite `X, Y : Matrix (Fin n) (Fin n) ℝ`
and every unitarily invariant seminorm
`N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))`,
`N ((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin ≤ N (Y * (Y + 1)⁻¹).toEuclideanLin`. -/
theorem unitarilyInvariantSeminorm_inv_add_one_sub_le {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    N ((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin ≤
      N (Y * (Y + 1)⁻¹).toEuclideanLin := by
  have hL : ((X + 1)⁻¹ - (X + Y + 1)⁻¹).PosSemidef := posSemidef_inv_add_one_sub hX hY
  have hR : (Y * (Y + 1)⁻¹).PosSemidef := posSemidef_mul_add_one_inv hY
  rw [N.map_eq_gauge_singularValues, N.map_eq_gauge_singularValues]
  refine N.isSymmetricGauge_gauge.apply_le_of_abs_le fun i ↦ ?_
  have hi : (i : ℕ) < n := by
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hlt := i.2
    simpa [hfr] using hlt
  let j : Fin n := ⟨i, hi⟩
  have h1 : ((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin.singularValues i =
      nthEig hL.isHermitian j := singularValues_toEuclideanLin_eq_nthEig hL j
  have h2 : (Y * (Y + 1)⁻¹).toEuclideanLin.singularValues i =
      nthEig hR.isHermitian j := singularValues_toEuclideanLin_eq_nthEig hR j
  simp only [Pi.abs_apply, h1, h2,
    abs_of_nonneg (nthEig_nonneg hL j), abs_of_nonneg (nthEig_nonneg hR j)]
  exact nthEig_inv_add_one_sub_le hX hY j

/-- Operator-norm form of Bhatia's resolvent inequality: for positive semidefinite `X` and `Y`,
`‖((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤`
`‖(Y * (Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖`. -/
theorem opNorm_inv_add_one_sub_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖(Y * (Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← nthEig_zero_eq_l2_opNorm (posSemidef_inv_add_one_sub hX hY),
    ← nthEig_zero_eq_l2_opNorm (posSemidef_mul_add_one_inv hY)]
  exact nthEig_inv_add_one_sub_le hX hY 0

private lemma inv_smul_real_eq {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · let _ : Invertible c := invertibleOfNonzero hc
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
    · have hcdet : ¬ IsUnit (c • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

/-- Regularized-inverse approximation error bound: for positive semidefinite `Ahat` with
`E = A - Ahat` positive semidefinite and `μ > 0`,
`‖((regMatrix Ahat μ)⁻¹ - (regMatrix A μ)⁻¹).toEuclideanLin.toContinuousLinearMap‖` is at most
`(1 / μ) * (‖E‖ / (‖E‖ + μ))` in the Euclidean operator norm `‖·‖`. -/
theorem opNorm_regInv_sub_le {n : ℕ} {A Ahat : Matrix (Fin n) (Fin n) ℝ}
    (hAhat : Ahat.PosSemidef) (hE : (A - Ahat).PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    ‖((regMatrix Ahat μ)⁻¹ - (regMatrix A μ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
      (1 / μ) *
        (‖(A - Ahat).toEuclideanLin.toContinuousLinearMap‖ /
          (‖(A - Ahat).toEuclideanLin.toContinuousLinearMap‖ + μ)) := by
  set E : Matrix (Fin n) (Fin n) ℝ := A - Ahat
  set X : Matrix (Fin n) (Fin n) ℝ := μ⁻¹ • Ahat
  set Y : Matrix (Fin n) (Fin n) ℝ := μ⁻¹ • E
  have hX : X.PosSemidef := hAhat.smul (inv_nonneg.mpr hμ.le)
  have hY : Y.PosSemidef := hE.smul (inv_nonneg.mpr hμ.le)
  have hAhat_eq : regMatrix Ahat μ = μ • (X + 1) := by
    rw [regMatrix_def, smul_add, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hA_eq : regMatrix A μ = μ • (X + Y + 1) := by
    have hAE : A = Ahat + E := (add_sub_cancel Ahat A).symm
    rw [regMatrix_def, hAE, smul_add, smul_add, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul,
      smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hsub : (regMatrix Ahat μ)⁻¹ - (regMatrix A μ)⁻¹ =
      μ⁻¹ • ((X + 1)⁻¹ - (X + Y + 1)⁻¹) := by
    rw [hAhat_eq, hA_eq, inv_smul_real_eq, inv_smul_real_eq, smul_sub]
  have hnorm_scale :
      ‖((regMatrix Ahat μ)⁻¹ - (regMatrix A μ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ =
        μ⁻¹ * ‖((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hsub, map_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  have hY_op : ‖(Y * (Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ =
      ‖E.toEuclideanLin.toContinuousLinearMap‖ /
        (‖E.toEuclideanLin.toContinuousLinearMap‖ + μ) := by
    have heq_mat : Y * (Y + 1)⁻¹ = Y * (regMatrix Y 1)⁻¹ := by rw [regMatrix_def, one_smul]
    have h_eig :
        nthEig (posSemidef_mul_add_one_inv hY).isHermitian 0 =
          nthEig hY.isHermitian 0 / (nthEig hY.isHermitian 0 + 1) := by
      rw [nthEig_congr heq_mat (posSemidef_mul_add_one_inv hY).isHermitian
        (posSemidef_mul_regMatrix_inv hY zero_lt_one).isHermitian]
      exact nthEig_mul_regMatrix_inv hY zero_lt_one 0
    have h_op : ‖(Y * (Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ =
        ‖Y.toEuclideanLin.toContinuousLinearMap‖ /
          (‖Y.toEuclideanLin.toContinuousLinearMap‖ + 1) := by
      rw [← nthEig_zero_eq_l2_opNorm (posSemidef_mul_add_one_inv hY),
        ← nthEig_zero_eq_l2_opNorm hY]
      exact h_eig
    have hY_norm : ‖Y.toEuclideanLin.toContinuousLinearMap‖ =
        μ⁻¹ * ‖E.toEuclideanLin.toContinuousLinearMap‖ := by
      dsimp [Y]; rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    rw [h_op, hY_norm]
    have hE_nn : 0 ≤ ‖E.toEuclideanLin.toContinuousLinearMap‖ := norm_nonneg _
    field_simp [hμ.ne', (add_pos_of_nonneg_of_pos hE_nn hμ).ne']
  calc ‖((regMatrix Ahat μ)⁻¹ - (regMatrix A μ)⁻¹).toEuclideanLin.toContinuousLinearMap‖
      = μ⁻¹ * ‖((X + 1)⁻¹ - (X + Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := hnorm_scale
    _ ≤ μ⁻¹ * ‖(Y * (Y + 1)⁻¹).toEuclideanLin.toContinuousLinearMap‖ :=
          mul_le_mul_of_nonneg_left (opNorm_inv_add_one_sub_le hX hY) (inv_nonneg.mpr hμ.le)
    _ = (1 / μ) * (‖E.toEuclideanLin.toContinuousLinearMap‖ /
          (‖E.toEuclideanLin.toContinuousLinearMap‖ + μ)) := by rw [one_div, hY_op]

/-- Canonical best rank-`l` spectral truncation `⌊A⌋_l` of a real positive semidefinite matrix `A`.
-/
noncomputable def bestRankApprox {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hA.isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun i : Fin n ↦
      if (e.symm i : ℕ) < l then hA.isHermitian.eigenvalues i else 0)

/-- Definitional formula for `bestRankApprox`. -/
theorem bestRankApprox_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (l : ℕ) :
    bestRankApprox hA l =
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i : Fin n ↦
          if (e.symm i : ℕ) < l then hA.isHermitian.eigenvalues i else 0) := by
  rfl

private lemma sub_bestRankApprox_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    A - bestRankApprox hA l =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i : Fin n ↦
          if (e.symm i : ℕ) < l then 0 else hA.isHermitian.eigenvalues i) := by
  intro e
  rw [bestRankApprox_def]
  conv_lhs => arg 1; rw [hA.isHermitian.spectral_theorem]
  rw [← map_sub]
  congr 1
  ext i j
  dsimp [e]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) |>.symm i :
        ℕ) < l <;>
      simp [hlt]
  · simp [hij]

/-- The best rank-`l` spectral truncation `bestRankApprox hA l` is positive semidefinite. -/
theorem posSemidef_bestRankApprox {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) :
    (bestRankApprox hA l).PosSemidef := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hD : (Matrix.diagonal fun i : Fin n ↦
      if (e.symm i : ℕ) < l then hA.isHermitian.eigenvalues i else 0).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      split_ifs; exacts [hA.eigenvalues_nonneg i, le_rfl]
  rw [bestRankApprox_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact hD.mul_mul_conjTranspose_same _

/-- The truncation residual `A - bestRankApprox hA l` is positive semidefinite. -/
theorem posSemidef_sub_bestRankApprox {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) :
    (A - bestRankApprox hA l).PosSemidef := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hD : (Matrix.diagonal fun i : Fin n ↦
      if (e.symm i : ℕ) < l then 0 else hA.isHermitian.eigenvalues i).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      split_ifs; exacts [le_rfl, hA.eigenvalues_nonneg i]
  rw [sub_bestRankApprox_eq hA l, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact hD.mul_mul_conjTranspose_same _

/-- In the Loewner order, `bestRankApprox hA l ≤ A`. -/
theorem bestRankApprox_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) :
    bestRankApprox hA l ≤ A :=
  Matrix.le_iff.mpr (posSemidef_sub_bestRankApprox hA l)

/-- The spectral truncation `bestRankApprox hA l` has rank at most `l`. -/
theorem rank_bestRankApprox_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) :
    (bestRankApprox hA l).rank ≤ l := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := fun i ↦ if (e.symm i : ℕ) < l then hA.isHermitian.eigenvalues i else 0
  have hU_det : U.det ≠ 0 := (Matrix.UnitaryGroup.det_isUnit _).ne_zero
  have hUstar_det : (Uᴴ).det ≠ 0 := by rw [Matrix.det_conjTranspose, star_trivial]; exact hU_det
  rw [bestRankApprox_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  change (U * Matrix.diagonal d * Uᴴ).rank ≤ l
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero Uᴴ (U * Matrix.diagonal d) hUstar_det,
    Matrix.rank_mul_eq_right_of_det_ne_zero U (Matrix.diagonal d) hU_det, Matrix.rank_diagonal]
  let f : {i : Fin n // d i ≠ 0} → Fin l := fun i ↦
    ⟨(e.symm i.1 : ℕ), by by_contra hge; exact i.2 (by simp [d, hge])⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext <| e.symm.injective <| Fin.ext <| by simpa [f] using congrArg Fin.val h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The spectral norm approximation error of `bestRankApprox hA l` equals `nthEig hA.isHermitian l`.
-/
theorem opNorm_sub_bestRankApprox_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) :
    ‖(A - bestRankApprox hA l).toEuclideanLin.toContinuousLinearMap‖ =
      nthEig hA.isHermitian l := by
  open scoped Matrix.Norms.L2Operator in
  change ‖A - bestRankApprox hA l‖ = nthEig hA.isHermitian l
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let r : Fin n → ℝ := fun i ↦
    if (e.symm i : ℕ) < l then 0 else hA.isHermitian.eigenvalues i
  rw [sub_bestRankApprox_eq hA l, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  change ‖r‖ = nthEig hA.isHermitian l
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ by
    dsimp [r]; split_ifs; exacts [le_rfl, hA.eigenvalues_nonneg i]
  by_cases hln : l < n
  · rw [nthEig_of_lt _ hln]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hA.eigenvalues₀_nonneg _)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hr_nn i)]
      dsimp [r]
      split_ifs with hlt
      · exact hA.eigenvalues₀_nonneg _
      · rw [← Equiv.apply_symm_apply e i, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
        exact hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (not_lt.mp hlt))
    · have hl_e : e.symm (e ⟨l, by simpa using hln⟩) = ⟨l, by simpa using hln⟩ :=
        e.symm_apply_apply _
      have hl_val : r (e ⟨l, by simpa using hln⟩) =
          hA.isHermitian.eigenvalues₀ ⟨l, by simpa using hln⟩ := by
        dsimp [r]
        simp only [hl_e, Fin.val_mk, lt_self_iff_false, ↓reduceIte]
        exact hA.isHermitian.eigenvalues_apply_equivOfCardEq _
      simpa only [hl_val, Real.norm_of_nonneg (hA.eigenvalues₀_nonneg _)] using
        norm_le_pi_norm r (e ⟨l, by simpa using hln⟩)
  · have hge : n ≤ l := not_lt.mp hln
    rw [nthEig_of_ge _ hge]
    have hr0 : r = 0 := funext fun i ↦ by
      have hi : (e.symm i : ℕ) < l :=
        lt_of_lt_of_le (by simpa using (e.symm i).isLt) hge
      simp [r, hi]
    rw [hr0, norm_zero]

/-- Sharpness attainment for regularized inverse approximation: `bestRankApprox hA l` attains
equality in `opNorm_regInv_sub_le` for every `l : ℕ` (in particular for `1 ≤ l ≤ n`) and
`0 < μ`. -/
theorem opNorm_regInv_sub_bestRankApprox_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (l : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ‖((regMatrix (bestRankApprox hA l) μ)⁻¹ -
        (regMatrix A μ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ =
      (1 / μ) *
        (‖(A - bestRankApprox hA l).toEuclideanLin.toContinuousLinearMap‖ /
          (‖(A - bestRankApprox hA l).toEuclideanLin.toContinuousLinearMap‖ + μ)) := by
  open scoped Matrix.Norms.L2Operator in
  change ‖(regMatrix (bestRankApprox hA l) μ)⁻¹ - (regMatrix A μ)⁻¹‖ = _
  rw [opNorm_sub_bestRankApprox_eq hA l]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let U := hA.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := fun i ↦ if (e.symm i : ℕ) < l then hA.isHermitian.eigenvalues i else 0
  let s : Fin n → ℝ := fun i ↦ (d i + μ)⁻¹ - (hA.isHermitian.eigenvalues i + μ)⁻¹
  have hreg_diag (f : Fin n → ℝ) (hf : ∀ i, f i ≠ 0) :
      (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (Matrix.diagonal f))⁻¹ =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
          (Matrix.diagonal fun i ↦ (f i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i ↦ f i * (f i)⁻¹) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hf, Matrix.one_apply]
    rw [h1, map_one]
  have hB : regMatrix (bestRankApprox hA l) μ =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
        (Matrix.diagonal fun i ↦ d i + μ) := by
    rw [regMatrix_def, bestRankApprox_def,
      ← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U), ← map_smul, ← map_add]
    congr 1; ext i j; dsimp [d, e]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hA_reg : regMatrix A μ =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
        (Matrix.diagonal fun i ↦ hA.isHermitian.eigenvalues i + μ) := by
    rw [regMatrix_def]
    conv_lhs => arg 1; rw [hA.isHermitian.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U), ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp [d]; split_ifs; exacts [hA.eigenvalues_nonneg i, le_rfl]
  have hB_inv := hreg_diag (fun i ↦ d i + μ) fun i ↦ (add_pos_of_nonneg_of_pos (hd_nn i) hμ).ne'
  have hA_inv := hreg_diag (fun i ↦ hA.isHermitian.eigenvalues i + μ)
    fun i ↦ (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hμ).ne'
  have hsub : (regMatrix (bestRankApprox hA l) μ)⁻¹ - (regMatrix A μ)⁻¹ =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (Matrix.diagonal s) := by
    rw [hB, hA_reg, hB_inv, hA_inv, ← map_sub]
    congr 1; ext i j; by_cases hij : i = j <;> simp [s, hij]
  rw [hsub, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  change ‖s‖ = (1 / μ) * (nthEig hA.isHermitian l / (nthEig hA.isHermitian l + μ))
  have hs_eq : ∀ i, s i = if (e.symm i : ℕ) < l then 0 else
      (1 / μ) * (hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + μ)) := fun i ↦ by
    dsimp [s, d]
    split_ifs
    · simp
    · have hpos : 0 < hA.isHermitian.eigenvalues i + μ :=
        add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hμ
      field_simp [hμ.ne', hpos.ne']; ring
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ by
    rw [hs_eq]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (one_div_nonneg.mpr hμ.le)
        (div_nonneg (hA.eigenvalues_nonneg i)
          (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hμ).le)
  by_cases hln : l < n
  · rw [nthEig_of_lt _ hln]
    set lam := hA.isHermitian.eigenvalues₀ ⟨l, by simpa using hln⟩
    have hlam_nn : 0 ≤ lam := hA.eigenvalues₀_nonneg _
    have hRHS_nn : 0 ≤ (1 / μ) * (lam / (lam + μ)) :=
      mul_nonneg (one_div_nonneg.mpr hμ.le)
        (div_nonneg hlam_nn (add_pos_of_nonneg_of_pos hlam_nn hμ).le)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hRHS_nn).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hs_nn i), hs_eq i]
      split_ifs with hlt
      · exact hRHS_nn
      · refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hμ.le)
        have hle : hA.isHermitian.eigenvalues i ≤ lam := by
          rw [← Equiv.apply_symm_apply e i, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
          exact hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (not_lt.mp hlt))
        rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hμ)
          (add_pos_of_nonneg_of_pos hlam_nn hμ)]
        nlinarith
    · have hl_e : e.symm (e ⟨l, by simpa using hln⟩) = ⟨l, by simpa using hln⟩ :=
        e.symm_apply_apply _
      have hl_val : s (e ⟨l, by simpa using hln⟩) = (1 / μ) * (lam / (lam + μ)) := by
        rw [hs_eq]
        simp only [hl_e, Fin.val_mk, lt_self_iff_false, ↓reduceIte]
        rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq]
      simpa only [hl_val, Real.norm_of_nonneg hRHS_nn] using
        norm_le_pi_norm s (e ⟨l, by simpa using hln⟩)
  · have hge : n ≤ l := not_lt.mp hln
    rw [nthEig_of_ge _ hge, zero_div, mul_zero]
    have hs0 : s = 0 := funext fun i ↦ by
      have hi : (e.symm i : ℕ) < l :=
        lt_of_lt_of_le (by simpa using (e.symm i).isLt) hge
      rw [hs_eq]; simp [hi]
    rw [hs0, norm_zero]

end RegularizedInverse

/-! ### 2. Woodbury regularized inversion -/

section Woodbury

/-- **Sherman–Morrison–Woodbury regularized inversion formula**: if `Uᵀ * U = 1`, `μ ≠ 0`, and
`Λ + μ • 1` is a unit, then
`(U * Λ * Uᵀ + μ • 1)⁻¹ = U * (Λ + μ • 1)⁻¹ * Uᵀ + μ⁻¹ • (1 - U * Uᵀ)`. -/
theorem regInv_eq_woodbury {n l : ℕ} {U : Matrix (Fin n) (Fin l) ℝ} (hU : Uᵀ * U = 1)
    (Λ : Matrix (Fin l) (Fin l) ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (hΛ : IsUnit (Λ + μ • (1 : Matrix (Fin l) (Fin l) ℝ))) :
    (U * Λ * Uᵀ + μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      U * (Λ + μ • (1 : Matrix (Fin l) (Fin l) ℝ))⁻¹ * Uᵀ +
        μ⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ) := by
  have hdet : IsUnit (Λ + μ • (1 : Matrix (Fin l) (Fin l) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hΛ
  set K : Matrix (Fin l) (Fin l) ℝ := Λ + μ • (1 : Matrix (Fin l) (Fin l) ℝ)
  refine Matrix.inv_eq_right_inv ?_
  have h1 : (U * Λ * Uᵀ) * (U * K⁻¹ * Uᵀ) = U * Λ * K⁻¹ * Uᵀ := by
    calc (U * Λ * Uᵀ) * (U * K⁻¹ * Uᵀ)
        = U * Λ * (Uᵀ * U) * K⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Λ * K⁻¹ * Uᵀ := by rw [hU, Matrix.mul_one]
  have h2 : (U * Λ * Uᵀ) * (μ⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
    have hUU : (U * Λ * Uᵀ) * (U * Uᵀ) = U * Λ * Uᵀ := by
      calc (U * Λ * Uᵀ) * (U * Uᵀ) = U * Λ * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * Λ * Uᵀ := by rw [hU, Matrix.mul_one]
    rw [hUU, sub_self, smul_zero]
  have h3 : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (U * K⁻¹ * Uᵀ) =
      U * (μ • (1 : Matrix (Fin l) (Fin l) ℝ)) * K⁻¹ * Uᵀ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h4 : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (μ⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ)) = 1 - U * Uᵀ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4, add_zero, ← add_assoc]
  calc (U * Λ * K⁻¹ * Uᵀ + U * (μ • (1 : Matrix (Fin l) (Fin l) ℝ)) * K⁻¹ * Uᵀ) +
        (1 - U * Uᵀ)
      = U * (K * K⁻¹) * Uᵀ + (1 - U * Uᵀ) := by
          dsimp [K]
          rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_assoc U]
    _ = U * Uᵀ + (1 - U * Uᵀ) := by rw [Matrix.mul_nonsing_inv K hdet, Matrix.mul_one]
    _ = 1 := add_sub_cancel _ _

end Woodbury

end Papers.arxiv_2110_02820
