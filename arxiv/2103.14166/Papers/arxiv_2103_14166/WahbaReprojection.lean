module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2103_14166.SO3LieCalculus
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Wahba's Problem on `SO(3)` and Camera Pose Reprojection Error on `SO(3) × ℝ³`

Formalization of Section V.A.1–2 and Section V.B of Taeyoung Lee, Molei Tao, and Melvin Leok,
*Variational Symplectic Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`,
`CDC21.1.tex`, lines 500–514 and 625–650) under standard Lean
axioms. Main declarations: `wahbaObj`, `wahbaObj_eq_trace`, `wahbaObj_eq_sub_trace`,
`wahbaOptMatrix`, `wahbaOptRot`, `wahbaOpt`, `trace_le_one_of_mem_orthogonalGroup_det_eq_neg_one`,
`trace_transpose_mul_le_wahbaOptRot`, `wahbaObj_wahbaOptRot_le`,
`so3DualEquiv_leftTrivializedDiff_wahbaObj`, `cameraExtrinsic`, `cameraProject`, `dehomog`,
`dehomog_smul`, `reprojectionErrorAmbient`, `reprojectionError`, `reprojectionError_eq_of_smul_eq`,
`hasFDerivAt_dehomog`, `hasGradientAt_reprojectionError_snd`, and
`so3DualEquiv_leftTrivializedDiff_reprojectionError_fst`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Matrix TauCeti TauCeti.Lie Manifold
open scoped ContDiff InnerProductSpace Matrix

/-! ### 1. Wahba's Problem on `SO(3)`: Objective, SVD Optimality, and Left-Trivialized Gradient -/

section WahbaObjective

/-- Wahba's objective `f(R) = (1 / 2) * ‖A - R‖_F ^ 2`. -/
def wahbaObj (A R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let _ : SeminormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  (1 / 2 : ℝ) * ‖A - R‖ ^ 2
theorem wahbaObj_def (A R : Matrix (Fin 3) (Fin 3) ℝ) : wahbaObj A R =
    let _ : SeminormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup
    (1 / 2 : ℝ) * ‖A - R‖ ^ 2 := by rfl
/-- Trace expression `wahbaObj A R = (1 / 2) * tr((A - R)ᵀ (A - R))`. -/
theorem wahbaObj_eq_trace (A R : Matrix (Fin 3) (Fin 3) ℝ) :
    wahbaObj A R = (1 / 2 : ℝ) * ((A - R)ᵀ * (A - R)).trace := by
  let _ : SeminormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.frobeniusInnerProductSpace
  change (1 / 2 : ℝ) * ‖A - R‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
/-- Entrywise sum-of-squares expansion of `wahbaObj`. -/
theorem wahbaObj_eq_sum_sq (A R : Matrix (Fin 3) (Fin 3) ℝ) :
    wahbaObj A R = (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (A i j - R i j) ^ 2 := by
  rw [wahbaObj_eq_trace, Matrix.trace]; congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, ← sq]
  exact Finset.sum_comm
/-- Frobenius-trace reduction `f(R) = (1 / 2) * (tr(Aᵀ A) + 3) - tr(Aᵀ R)` for `R ∈ O(3)`. -/
theorem wahbaObj_eq_sub_trace_of_mem_orthogonalGroup {A R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    wahbaObj A R = (1 / 2 : ℝ) * ((Aᵀ * A).trace + 3) - (Aᵀ * R).trace := by
  rw [wahbaObj_eq_trace, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.trace_sub, show (Rᵀ * A).trace = (Aᵀ * R).trace by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose],
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR, Matrix.trace_one, Fintype.card_fin]
  norm_num; ring
/-- Frobenius-trace reduction `f(R) = (1 / 2) * (tr(Aᵀ A) + 3) - tr(Aᵀ R)` for `R ∈ SO(3)`. -/
theorem wahbaObj_eq_sub_trace (A : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    wahbaObj A R.1 = (1 / 2 : ℝ) * ((Aᵀ * A).trace + 3) - (Aᵀ * R.1).trace :=
  wahbaObj_eq_sub_trace_of_mem_orthogonalGroup R.2.1

end WahbaObjective

section WahbaOptimality

private lemma det_sq_eq_one_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Q.det ^ 2 = 1 := by
  have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ)
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
private lemma orthogonalGroup_diag_le_one {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (i : Fin 3) : Q i i ≤ 1 := by
  have hrow := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ) i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at hrow
  nlinarith [sq_nonneg (Q i i),
    show Q i i ^ 2 ≤ 1 from hrow ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (Q i j))
      (Finset.mem_univ i)]
/-- Optimal attitude matrix `R* = U * diag[1, 1, det(U * V)] * Vᵀ`. -/
def wahbaOptMatrix (D : Matrix.FullSVD 3 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  D.U * Matrix.diagonal ![1, 1, (D.U * D.V).det] * D.Vᵀ
theorem wahbaOptMatrix_def (D : Matrix.FullSVD 3 3) :
    wahbaOptMatrix D = D.U * Matrix.diagonal ![1, 1, (D.U * D.V).det] * D.Vᵀ := by rfl
/-- `wahbaOptMatrix D` lies in `SO(3)` whenever `D.U, D.V ∈ O(3)`. -/
theorem wahbaOptMatrix_mem_specialOrthogonalGroup {D : Matrix.FullSVD 3 3}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    wahbaOptMatrix D ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hd2 : D.U.det * D.V.det * (D.U.det * D.V.det) = 1 := by
    nlinarith [det_sq_eq_one_of_mem_orthogonalGroup hU, det_sq_eq_one_of_mem_orthogonalGroup hV]
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, (D.U * D.V).det]
  have hJ : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hd2]
  rw [Matrix.mem_specialOrthogonalGroup_iff, wahbaOptMatrix_def]
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hJ) (by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hV), ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show J.det = (D.U * D.V).det by simp [J, Matrix.det_diagonal, Fin.prod_univ_three],
    Matrix.det_mul]; nlinarith
/-- Optimal attitude in `SO(3)` associated with a full SVD `D` of `A`. -/
def wahbaOptRot (D : Matrix.FullSVD 3 3) {A : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsFullSVD A) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨wahbaOptMatrix D, wahbaOptMatrix_mem_specialOrthogonalGroup hD.1 hD.2.1⟩
theorem wahbaOptRot_coe (D : Matrix.FullSVD 3 3) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : D.IsFullSVD A) : (wahbaOptRot D hD).1 = wahbaOptMatrix D := by rfl
/-- Canonical SVD-based Wahba optimal attitude `wahbaOpt A ∈ SO(3)`. -/
def wahbaOpt (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  wahbaOptRot (Matrix.canonicalFullSVD A) (Matrix.isFullSVD_canonicalFullSVD A)
theorem wahbaOpt_def (A : Matrix (Fin 3) (Fin 3) ℝ) : wahbaOpt A =
    wahbaOptRot (Matrix.canonicalFullSVD A) (Matrix.isFullSVD_canonicalFullSVD A) := by rfl
private lemma toEuclideanLin_norm_eq_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hsum (y : Fin 3 → ℝ) : ∑ i : Fin 3, ‖y i‖ ^ 2 = y ⬝ᵥ y := by
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hdot : (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ, Matrix.one_mulVec]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, hsum, hsum]
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hdot
/-- **Trace upper bound for improper `3 × 3` orthogonal matrices**: every `Q ∈ O(3)` with
`det(Q) = -1` satisfies `tr(Q) ≤ 1`. -/
theorem trace_le_one_of_mem_orthogonalGroup_det_eq_neg_one {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : Q.det = -1) : Q.trace ≤ 1 := by
  have h1Q_det : (1 + Q).det = 0 := by
    have hd := congrArg Matrix.det (show Qᵀ * (1 + Q) = (1 + Q)ᵀ by
      rw [mul_add, mul_one, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ,
        Matrix.transpose_add, Matrix.transpose_one, add_comm])
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hdet] at hd; linarith
  obtain ⟨u, hu_ne, hu_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 + Q)).mpr h1Q_det
  have hQu : Q *ᵥ u = -u := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hu_mul; exact eq_neg_of_add_eq_zero_right hu_mul
  let e₀ : EuclideanSpace ℝ (Fin 3) := ‖WithLp.toLp 2 u‖⁻¹ • WithLp.toLp 2 u
  have he0_norm : ‖e₀‖ = 1 := norm_smul_inv_norm fun hv ↦
    hu_ne (WithLp.toLp_injective 2 (hv.trans (WithLp.toLp_zero 2).symm))
  have he0_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he0_norm]; exact one_ne_zero)
  have hQe0 : Q.toEuclideanLin e₀ = -e₀ := by
    rw [map_smul, show Q.toEuclideanLin (WithLp.toLp 2 u) = -WithLp.toLp 2 u from by
      ext i; exact congrFun hQu i, smul_neg]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let bperp : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ e₀)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton 2 he0_ne
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₀, bperp 0, bperp 1]
  have ho (a : Fin 2) : ⟪e₀, (bperp a : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bperp a).2
  have hw_ortho : Orthonormal ℝ w := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
      first | (rw [real_inner_self_eq_norm_sq, he0_norm]; norm_num) | exact ho _ |
        (rw [real_inner_comm]; exact ho _) |
        (rw [← Submodule.coe_inner]; exact orthonormal_iff_ite.mp bperp.orthonormal _ _)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  let b := (basisOfOrthonormalOfCardEqFinrank hw_ortho hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hw_ortho)
  have htr_std : Q.trace = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Q.toEuclideanLin := by
    rw [LinearMap.trace_eq_sum_inner Q.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℝ),
      Matrix.trace]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [EuclideanSpace.basisFun_apply, Matrix.diag_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [htr_std, LinearMap.trace_eq_sum_inner Q.toEuclideanLin b, Fin.sum_univ_three]
  have h0 : ⟪b 0, Q.toEuclideanLin (b 0)⟫_ℝ = -1 := by
    rw [show b 0 = w 0 from by
      rw [Module.Basis.coe_toOrthonormalBasis]
      exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank hw_ortho hcard) 0]
    simp [w, hQe0, he0_norm]
  have hle (i : Fin 3) : ⟪b i, Q.toEuclideanLin (b i)⟫_ℝ ≤ 1 :=
    (real_inner_le_norm _ _).trans_eq <| by
      rw [toEuclideanLin_norm_eq_of_mem_orthogonalGroup hQ, b.orthonormal.norm_eq_one i, mul_one]
  linarith [h0, hle 1, hle 2]
private lemma fullSVD_sigmaMatrix_eq_diagonal (D : Matrix.FullSVD 3 3) :
    D.sigmaMatrix = Matrix.diagonal fun i : Fin 3 ↦ D.s (Fin.cast (by decide) i) := by
  ext i j; by_cases h : i = j
  · subst h; simp [Matrix.FullSVD.sigmaMatrix_apply]
  · simp [Matrix.FullSVD.sigmaMatrix_apply, h, show i.1 ≠ j.1 from fun hv ↦ h (Fin.ext hv)]
/-- **Wahba trace optimality**: for any SVD `D` of `A` and any `R ∈ SO(3)`,
`tr(Aᵀ R) ≤ tr(Aᵀ R*)`. -/
theorem trace_transpose_mul_le_wahbaOptRot {A : Matrix (Fin 3) (Fin 3) ℝ}
    {D : Matrix.FullSVD 3 3} (hD : D.IsFullSVD A) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Aᵀ * R.1).trace ≤ (Aᵀ * (wahbaOptRot D hD).1).trace := by
  let s : Fin 3 → ℝ := fun i ↦ D.s (Fin.cast (by decide) i)
  have hAT_mul (M : Matrix (Fin 3) (Fin 3) ℝ) :
      (Aᵀ * M).trace = (Matrix.diagonal s * (D.Uᵀ * M * D.V)).trace := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm D.V (Matrix.diagonal s * D.Uᵀ * M)
  have hOpt : D.Uᵀ * (wahbaOptRot D hD).1 * D.V = Matrix.diagonal ![1, 1, (D.U * D.V).det] := by
    rw [wahbaOptRot_coe, wahbaOptMatrix_def]; simp only [Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hD.2.1, Matrix.mul_one]
    rw [← Matrix.mul_assoc D.Uᵀ D.U, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hD.1,
      Matrix.one_mul]
  have htr_opt : (Aᵀ * (wahbaOptRot D hD).1).trace = s 0 + s 1 + (D.U * D.V).det * s 2 := by
    rw [hAT_mul, hOpt, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp; ring
  let Z : Matrix (Fin 3) (Fin 3) ℝ := D.Uᵀ * R.1 * D.V
  have hZ_orth : Z ∈ Matrix.orthogonalGroup (Fin 3) ℝ := Submonoid.mul_mem _ (Submonoid.mul_mem _
    (by rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
        exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hD.1) R.2.1) hD.2.1
  have hZ_diag : ∀ i : Fin 3, Z i i ≤ 1 := orthogonalGroup_diag_le_one hZ_orth
  have htr_R : (Aᵀ * R.1).trace = s 0 * Z 0 0 + s 1 * Z 1 1 + s 2 * Z 2 2 := by
    rw [hAT_mul]; change (Matrix.diagonal s * Z).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_three]
  rw [htr_R, htr_opt]
  have hs (i : Fin 3) : 0 ≤ s i := hD.2.2.1 _
  rcases sq_eq_one_iff.mp (by rw [Matrix.det_mul, mul_pow,
      det_sq_eq_one_of_mem_orthogonalGroup hD.1, det_sq_eq_one_of_mem_orthogonalGroup hD.2.1,
      one_mul] : (D.U * D.V).det ^ 2 = 1) with hpos | hneg
  · rw [hpos, one_mul]; nlinarith [mul_le_mul_of_nonneg_left (hZ_diag 0) (hs 0),
      mul_le_mul_of_nonneg_left (hZ_diag 1) (hs 1), mul_le_mul_of_nonneg_left (hZ_diag 2) (hs 2)]
  · rw [hneg, neg_one_mul]
    have hZ_tr' : Z 0 0 + Z 1 1 + Z 2 2 ≤ 1 := by
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using
        trace_le_one_of_mem_orthogonalGroup_det_eq_neg_one hZ_orth (by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
            (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, mul_one, ← Matrix.det_mul]
          exact hneg)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hD.2.2.2.1 (by decide) : s 2 ≤ s 0))
        (sub_nonneg.mpr (hZ_diag 0)), mul_nonneg (sub_nonneg.mpr
        (hD.2.2.2.1 (by decide) : s 2 ≤ s 1)) (sub_nonneg.mpr (hZ_diag 1)),
      mul_nonneg (hs 2) (sub_nonneg.mpr hZ_tr')]
/-- **Wahba optimality theorem (`WahSR65`)**: `wahbaOptRot D hD` minimizes `wahbaObj A`
over `SO(3)`. -/
theorem wahbaObj_wahbaOptRot_le {A : Matrix (Fin 3) (Fin 3) ℝ} {D : Matrix.FullSVD 3 3}
    (hD : D.IsFullSVD A) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    wahbaObj A (wahbaOptRot D hD).1 ≤ wahbaObj A R.1 := by
  rw [wahbaObj_eq_sub_trace, wahbaObj_eq_sub_trace]
  linarith [trace_transpose_mul_le_wahbaOptRot hD R]
/-- Trace optimality specialized to the canonical SVD solution `wahbaOpt A`. -/
theorem trace_transpose_mul_le_wahbaOpt (A : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Aᵀ * R.1).trace ≤ (Aᵀ * (wahbaOpt A).1).trace :=
  trace_transpose_mul_le_wahbaOptRot (Matrix.isFullSVD_canonicalFullSVD A) R
/-- Global `SO(3)` optimality specialized to `wahbaOpt A`. -/
theorem wahbaObj_wahbaOpt_le (A : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : wahbaObj A (wahbaOpt A).1 ≤ wahbaObj A R.1 :=
  wahbaObj_wahbaOptRot_le (Matrix.isFullSVD_canonicalFullSVD A) R
end WahbaOptimality

section InstanceBridges
open scoped Matrix.Norms.Operator
private lemma hasFDerivAt_congr_domain {E F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {A₁ A₂ : AddCommGroup E} (hA : A₁ = A₂)
    {M₁ : @Module ℝ E _ A₁.toAddCommMonoid} {M₂ : @Module ℝ E _ A₂.toAddCommMonoid}
    (hsmul : ∀ (c : ℝ) (x : E), @HSMul.hSMul _ _ _ (@instHSMul _ _ M₁.toSMul) c x =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ M₂.toSMul) c x)
    {T₁ T₂ : TopologicalSpace E} (hT : T₁ = T₂) {f : E → F}
    {f' : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E T₁ A₁.toAddCommMonoid F _ _ M₁ _}
    {f'' : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E T₂ A₂.toAddCommMonoid F _ _ M₂ _}
    (hf' : ∀ v, f' v = f'' v) {x : E} (h : @HasFDerivAt ℝ _ E A₁ M₁ T₁ F _ _ _ f f' x) :
    @HasFDerivAt ℝ _ E A₂ M₂ T₂ F _ _ _ f f'' x := by
  subst hA hT; have hME := Module.ext' M₁ M₂ hsmul; subst hME
  rw [← ContinuousLinearMap.ext hf']; exact h
private abbrev Pi3NormedCLM (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] :=
  @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Fin 3 → ℝ)
    Pi.normedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Pi.normedAddCommGroup.toAddCommGroup.toAddCommMonoid F _ _ Pi.normedSpace.toModule _
private abbrev Mat3NormedCLM (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] :=
  @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
    Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup.toAddCommMonoid F _ _
    Matrix.linftyOpNormedSpace.toModule _
private def pi3IdNormed : Pi3NormedCLM (Fin 3 → ℝ) :=
  { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, cont := continuous_id }
private def mat3NormedCLMOf {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : Matrix (Fin 3) (Fin 3) ℝ → F) (ha : ∀ A B, f (A + B) = f A + f B)
    (hs : ∀ (c : ℝ) A, f (c • A) = c • f A)
    (hc : @Continuous _ _ (Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) ℝ) _ f) :
    Mat3NormedCLM F :=
  { toFun := f, map_add' := ha, map_smul' := hs
    cont := by
      change @Continuous _ _ (Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) ℝ) _ f; exact hc }
private lemma hasFDerivAt_pi3_of_normed {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {f : (Fin 3 → ℝ) → F} {f' : Pi3NormedCLM F}
    {f'' : (Fin 3 → ℝ) →L[ℝ] F} {q : Fin 3 → ℝ} (hf' : ∀ v, f' v = f'' v)
    (h : @HasFDerivAt ℝ _ (Fin 3 → ℝ) Pi.normedAddCommGroup.toAddCommGroup
      Pi.normedSpace.toModule
      Pi.normedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      F _ _ _ f f' q) : HasFDerivAt f f'' q :=
  hasFDerivAt_congr_domain (AddCommGroup.ext (funext fun _ ↦ funext fun _ ↦ rfl))
    (fun _ _ ↦ rfl) rfl hf' h
private lemma hasFDerivAt_mat3_of_normed {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {f : Matrix (Fin 3) (Fin 3) ℝ → F} {f' : Mat3NormedCLM F}
    {f'' : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      (Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) ℝ) Matrix.addCommGroup.toAddCommMonoid F _
      _ Matrix.module _} {R : Matrix (Fin 3) (Fin 3) ℝ} (hf' : ∀ v, f' v = f'' v)
    (h : @HasFDerivAt ℝ _ (Matrix (Fin 3) (Fin 3) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      F _ _ _ f f' R) :
    @HasFDerivAt ℝ _ (Matrix (Fin 3) (Fin 3) ℝ) Matrix.addCommGroup Matrix.module
      (Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) ℝ) F _ _ _ f f'' R :=
  hasFDerivAt_congr_domain (AddCommGroup.ext (funext fun _ ↦ funext fun _ ↦ rfl))
    (fun _ _ ↦ rfl) (Matrix.linftyOpTopologicalSpace_eq (Fin 3) (Fin 3) ℝ) hf' h
end InstanceBridges

section WahbaGradient
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
private def matEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ where
  toFun M := M i j; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := by
    rw [Matrix.linftyOpTopologicalSpace_eq]; exact (continuous_apply j).comp (continuous_apply i)
private lemma hasFDerivAt_wahbaObj (A M : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (wahbaObj A) (∑ i : Fin 3, ∑ j : Fin 3, (M i j - A i j) • matEntryCLM i j) M := by
  rw [show wahbaObj A = fun X ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (A i j - X i j) ^ 2 from
    funext fun X ↦ wahbaObj_eq_sum_sq A X]
  let e (i j : Fin 3) : Mat3NormedCLM ℝ := mat3NormedCLMOf (fun X ↦ X i j)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (matEntryCLM i j).continuous
  refine hasFDerivAt_mat3_of_normed (f' := ∑ i : Fin 3, ∑ j : Fin 3, (M i j - A i j) • e i j)
    (fun _ ↦ by simp only [sum_apply, smul_apply, smul_eq_mul]; rfl) ?_
  have hterm (i j : Fin 3) : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ (A i j - X i j) ^ 2)
      ((2 * (M i j - A i j)) • e i j) M := by
    refine (((e i j).hasFDerivAt.const_sub (A i j)).pow 2).congr_fderiv ?_
    ext H; have he : ∀ X, e i j X = X i j := fun _ ↦ rfl
    simp only [smul_apply, neg_apply, smul_eq_mul, he]; ring
  refine ((HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).const_smul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext H; simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (1 / 2 : ℝ) * (2 * (M i j - A i j) * H i j) = (M i j - A i j) * H i j; ring
/-- Ambient Fréchet differentiability of `wahbaObj A` on `ℝ^{3×3}`. -/
theorem differentiableAt_wahbaObj (A M : Matrix (Fin 3) (Fin 3) ℝ) :
    DifferentiableAt ℝ (wahbaObj A) M := (hasFDerivAt_wahbaObj A M).differentiableAt
/-- Ambient gradient matrix `D(wahbaObj A)(M) = M - A`. -/
theorem so3AmbientGrad_wahbaObj (A M : Matrix (Fin 3) (Fin 3) ℝ) :
    so3AmbientGrad (wahbaObj A) M = M - A := by
  ext a b; rw [so3AmbientGrad_def, Matrix.of_apply, (hasFDerivAt_wahbaObj A M).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, Matrix.sub_apply]
  change (∑ i, ∑ j, (M i j - A i j) * Matrix.single a b (1 : ℝ) i j) = M a b - A a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.single_apply]
/-- **Left-trivialized gradient of Wahba's objective on `SO(3)`**: `∇_L f(R) = (Aᵀ R - Rᵀ A)^∨`. -/
theorem so3DualEquiv_leftTrivializedDiff_wahbaObj (A : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3DualEquiv (leftTrivializedDiff so3I
        (fun X : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ wahbaObj A X.1) R) =
      so3VeeMatrix (Aᵀ * R.1 - R.1ᵀ * A) := by
  rw [so3DualEquiv_leftTrivializedDiff_comp_val (differentiableAt_wahbaObj A R.1),
    so3AmbientGrad_wahbaObj]
  have hRTR : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2.1
  rw [show R.1ᵀ * (R.1 - A) - (R.1 - A)ᵀ * R.1 = Aᵀ * R.1 - R.1ᵀ * A by
    rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul, hRTR]; abel]
end WahbaGradient

/-! ### 2. Camera Projection and Reprojection Error on `SO(3) × ℝ³` -/

section CameraProjection

/-- Camera extrinsic matrix `[R, x] ∈ ℝ^{3×4}`. -/
def cameraExtrinsic (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if hj : j.1 < 3 then R i ⟨j.1, hj⟩ else x i
theorem cameraExtrinsic_def (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    cameraExtrinsic R x =
      Matrix.of fun i j ↦ if hj : j.1 < 3 then R i ⟨j.1, hj⟩ else x i := by rfl
@[simp] theorem cameraExtrinsic_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (i : Fin 3) (j : Fin 4) :
    cameraExtrinsic R x i j = if hj : j.1 < 3 then R i ⟨j.1, hj⟩ else x i := by rfl
/-- Action `[R, x] *ᵥ P = R *ᵥ (Fin.init P) + P 3 • x`. -/
theorem cameraExtrinsic_mulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    cameraExtrinsic R x *ᵥ P = R *ᵥ Fin.init P + P 3 • x := by
  ext i; simp only [Matrix.mulVec, dotProduct, cameraExtrinsic_apply, Fin.sum_univ_four,
    Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  norm_num; change R i 0 * P 0 + R i 1 * P 1 + R i 2 * P 2 + x i * P 3 =
    R i 0 * P 0 + R i 1 * P 1 + R i 2 * P 2 + P 3 * x i; ring
/-- Perspective camera projection `K [R, x] P ∈ ℝ³`. -/
def cameraProject (K R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (P : Fin 4 → ℝ) : Fin 3 → ℝ :=
  K *ᵥ (cameraExtrinsic R x *ᵥ P)
theorem cameraProject_def (K R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    cameraProject K R x P = K *ᵥ (cameraExtrinsic R x *ᵥ P) := by rfl
theorem cameraProject_eq (K R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    cameraProject K R x P = K *ᵥ (R *ᵥ Fin.init P + P 3 • x) := by
  rw [cameraProject_def, cameraExtrinsic_mulVec]
theorem cameraProject_smul_right (K R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (lam : ℝ)
    (P : Fin 4 → ℝ) : cameraProject K R x (lam • P) = lam • cameraProject K R x P := by
  rw [cameraProject_def, Matrix.mulVec_smul, Matrix.mulVec_smul, cameraProject_def]
/-- Dehomogenization map `H⁻¹(q) = (q₀ / q₂, q₁ / q₂) ∈ ℝ²`. -/
def dehomog (q : Fin 3 → ℝ) : Fin 2 → ℝ := fun i ↦ q i.castSucc / q 2
theorem dehomog_def (q : Fin 3 → ℝ) : dehomog q = fun i ↦ q i.castSucc / q 2 := by rfl
@[simp] theorem dehomog_apply (q : Fin 3 → ℝ) (i : Fin 2) :
    dehomog q i = q i.castSucc / q 2 := by rfl
/-- Projective scale invariance of dehomogenization: `H⁻¹(λ q) = H⁻¹(q)` for `λ ≠ 0`. -/
theorem dehomog_smul {lam : ℝ} (hlam : lam ≠ 0) (q : Fin 3 → ℝ) :
    dehomog (lam • q) = dehomog q := by
  ext i; simp only [dehomog_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (q i.castSucc) (q 2) hlam
private lemma norm_sq_toLp_fin_two (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

section ReprojObj
variable {N : ℕ} (K : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin N → Fin 3 → ℝ) (P : Fin N → Fin 4 → ℝ)

/-- Ambient reprojection error on `ℝ^{3×3} × ℝ³`. -/
def reprojectionErrorAmbient (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin N, ‖WithLp.toLp 2 (dehomog (p i) - dehomog (cameraProject K R x (P i)))‖ ^ 2
theorem reprojectionErrorAmbient_def (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    reprojectionErrorAmbient K p P R x = ∑ i : Fin N,
      ‖WithLp.toLp 2 (dehomog (p i) - dehomog (cameraProject K R x (P i)))‖ ^ 2 := by rfl
/-- Camera pose reprojection error on `SO(3) × ℝ³`. -/
def reprojectionError (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := reprojectionErrorAmbient K p P R.1 x.ofLp
theorem reprojectionError_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reprojectionError K p P R x = reprojectionErrorAmbient K p P R.1 x.ofLp := by rfl
/-- Coordinate expansion of `reprojectionError` on `SO(3) × ℝ³`. -/
theorem reprojectionError_eq_sum_coords (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reprojectionError K p P R x = ∑ i : Fin N,
      ((p i 0 / p i 2 - cameraProject K R.1 x.ofLp (P i) 0 /
          cameraProject K R.1 x.ofLp (P i) 2) ^ 2 +
        (p i 1 / p i 2 - cameraProject K R.1 x.ofLp (P i) 1 /
          cameraProject K R.1 x.ofLp (P i) 2) ^ 2) := by
  rw [reprojectionError_def, reprojectionErrorAmbient_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sq_toLp_fin_two]; simp [dehomog_apply]
/-- Invariance of `reprojectionError` under positive homogeneous rescaling of `pⁱ` and `Pⁱ`. -/
theorem reprojectionError_smul_eq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (lam μ : Fin N → ℝ) (hlam : ∀ i, 0 < lam i)
    (hmu : ∀ i, 0 < μ i) :
    reprojectionError K (fun i ↦ lam i • p i) (fun i ↦ μ i • P i) R x =
      reprojectionError K p P R x := by
  simp only [reprojectionError_def, reprojectionErrorAmbient_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [cameraProject_smul_right, dehomog_smul (hlam i).ne', dehomog_smul (hmu i).ne']

end ReprojObj

/-- Scale invariance of `reprojectionError` wrt `λᵢ p̃ⁱ = K [R, x] Pⁱ` (`λᵢ > 0`). -/
theorem reprojectionError_eq_of_smul_eq {N : ℕ} (K : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_tilde : Fin N → Fin 3 → ℝ) (P : Fin N → Fin 4 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (lam : Fin N → ℝ) (hlam : ∀ i, 0 < lam i)
    (hproj : ∀ i, lam i • p_tilde i = cameraProject K R.1 x.ofLp (P i)) :
    reprojectionError K p P R x =
      ∑ i : Fin N, ‖WithLp.toLp 2 (dehomog (p i) - dehomog (p_tilde i))‖ ^ 2 := by
  rw [reprojectionError_def, reprojectionErrorAmbient_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← hproj i, dehomog_smul (hlam i).ne']

end CameraProjection

section ReprojectionCalculus
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- `2 × 3` Jacobian matrix of `dehomog` at `q ∈ ℝ³`. -/
def dehomogJacobian (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 / q 2, 0, -q 0 / q 2 ^ 2; 0, 1 / q 2, -q 1 / q 2 ^ 2]
theorem dehomogJacobian_def (q : Fin 3 → ℝ) :
    dehomogJacobian q = !![1 / q 2, 0, -q 0 / q 2 ^ 2; 0, 1 / q 2, -q 1 / q 2 ^ 2] := by rfl
/-- Continuous linear map `(Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)` given by `dehomogJacobian q`. -/
def dehomogFDeriv (q : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun v := dehomogJacobian q *ᵥ v; map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' _ _ := by rw [Matrix.mulVec_smul, RingHom.id_apply]
  cont := by rw [dehomogJacobian_def]; fun_prop
@[simp] theorem dehomogFDeriv_apply (q v : Fin 3 → ℝ) :
    dehomogFDeriv q v = dehomogJacobian q *ᵥ v := by rfl
private def dot2CLM (u : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ where
  toFun v := u ⬝ᵥ v; map_add' _ _ := dotProduct_add u _ _
  map_smul' _ _ := by rw [dotProduct_smul, RingHom.id_apply]
  cont := by simp only [dotProduct]; fun_prop
private lemma dot2CLM_apply (u v : Fin 2 → ℝ) : dot2CLM u v = u ⬝ᵥ v := by rfl
/-- Continuous linear functional `v ↦ u ⬝ᵥ v` on `Fin 3 → ℝ`. -/
def dot3CLM (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ where
  toFun v := u ⬝ᵥ v; map_add' _ _ := dotProduct_add u _ _
  map_smul' _ _ := by rw [dotProduct_smul, RingHom.id_apply]
  cont := by simp only [dotProduct]; fun_prop
theorem dot3CLM_def (u : Fin 3 → ℝ) : (dot3CLM u : (Fin 3 → ℝ) → ℝ) = fun v ↦ u ⬝ᵥ v := by rfl
@[simp] theorem dot3CLM_apply (u v : Fin 3 → ℝ) : dot3CLM u v = u ⬝ᵥ v := by rfl
/-- Continuous linear functional `H ↦ tr(Gᵀ H)` on `ℝ^{3×3}`. -/
def matTraceCLM (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ where
  toFun H := (Gᵀ * H).trace; map_add' _ _ := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]
  cont := by
    rw [Matrix.linftyOpTopologicalSpace_eq]; simp only [Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]; fun_prop
theorem matTraceCLM_def (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (matTraceCLM G : Matrix (Fin 3) (Fin 3) ℝ → ℝ) = fun H ↦ (Gᵀ * H).trace := by rfl
@[simp] theorem matTraceCLM_apply (G H : Matrix (Fin 3) (Fin 3) ℝ) :
    matTraceCLM G H = (Gᵀ * H).trace := by rfl
private lemma hasFDerivAt_dehomog_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Fin 3 → ℝ} {dg : E →L[ℝ] Fin 3 → ℝ} {x : E}
    (hg : HasFDerivAt g dg x) (hq : g x 2 ≠ 0) :
    HasFDerivAt (fun y ↦ dehomog (g y)) ((dehomogFDeriv (g x)).comp dg) x := by
  have hcomp := hasFDerivAt_pi'.mp hg
  rw [show (fun y ↦ dehomog (g y)) = fun y j ↦ g y j.castSucc * (g y 2)⁻¹ from
    funext fun _ ↦ funext fun _ ↦ div_eq_mul_inv _ _]
  refine (hasFDerivAt_pi.mpr fun j : Fin 2 ↦ (hcomp j.castSucc).fun_mul
    ((hasDerivAt_inv hq).comp_hasFDerivAt x (hcomp 2))).congr_fderiv ?_
  ext v j; fin_cases j <;> simp [dehomogJacobian_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, div_eq_mul_inv] <;> ring
/-- Explicit Fréchet derivative of `dehomog` at any `q` with nonzero depth `q 2 ≠ 0`. -/
theorem hasFDerivAt_dehomog {q : Fin 3 → ℝ} (hq : q 2 ≠ 0) :
    HasFDerivAt dehomog (dehomogFDeriv q) q :=
  hasFDerivAt_pi3_of_normed (fun _ ↦ rfl) (@hasFDerivAt_dehomog_comp (Fin 3 → ℝ)
    Pi.normedAddCommGroup Pi.normedSpace id pi3IdNormed q pi3IdNormed.hasFDerivAt hq)
/-- Positive-depth differentiability of `dehomog`. -/
theorem differentiableAt_dehomog {q : Fin 3 → ℝ} (hq : q 2 ≠ 0) : DifferentiableAt ℝ dehomog q :=
  (hasFDerivAt_dehomog hq).differentiableAt
/-- Explicit `fderiv` of `dehomog` at `q` with `q 2 ≠ 0`. -/
theorem fderiv_dehomog {q : Fin 3 → ℝ} (hq : q 2 ≠ 0) : fderiv ℝ dehomog q = dehomogFDeriv q :=
  (hasFDerivAt_dehomog hq).fderiv

private lemma hasFDerivAt_reprojectionSum_of_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (p : Fin N → Fin 3 → ℝ) (g0 : Fin N → Fin 3 → ℝ)
    (dg : Fin N → E →L[ℝ] Fin 3 → ℝ) (x : E) (hdepth : ∀ i : Fin N, (g0 i + dg i x) 2 ≠ 0) :
    HasFDerivAt (fun y : E ↦
        ∑ i : Fin N, ‖WithLp.toLp 2 (dehomog (p i) - dehomog (g0 i + dg i y))‖ ^ 2)
      (∑ i : Fin N, (2 : ℝ) • ((dot2CLM (dehomog (g0 i + dg i x) - dehomog (p i))).comp
        ((dehomogFDeriv (g0 i + dg i x)).comp (dg i)))) x := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hde := hasFDerivAt_pi'.mp
    (hasFDerivAt_dehomog_comp ((dg i).hasFDerivAt.const_add (g0 i)) (hdepth i))
  rw [show (fun y ↦ ‖WithLp.toLp 2 (dehomog (p i) - dehomog (g0 i + dg i y))‖ ^ 2) = fun y ↦
      (dehomog (p i) 0 - dehomog (g0 i + dg i y) 0) ^ 2 +
      (dehomog (p i) 1 - dehomog (g0 i + dg i y) 1) ^ 2 from
    funext fun _ ↦ by rw [norm_sq_toLp_fin_two]; rfl]
  refine ((((hde 0).const_sub _).pow 2).fun_add (((hde 1).const_sub _).pow 2)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, dot2CLM_apply, Pi.sub_apply, smul_eq_mul, dotProduct,
    Fin.sum_univ_two]; ring
private lemma trace_transpose_vecMulVec_mul (u w : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ((Matrix.vecMulVec u w)ᵀ * H).trace = u ⬝ᵥ (H *ᵥ w) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma so3VeeMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    so3VeeMatrix (∑ i ∈ s, f i) = ∑ i ∈ s, so3VeeMatrix (f i) := by
  ext k; fin_cases k <;> simp [so3VeeMatrix_def, Matrix.sum_apply]
private lemma so3VeeMatrix_transpose_mul_vecMulVec_sub (R : Matrix (Fin 3) (Fin 3) ℝ)
    (u w : Fin 3 → ℝ) :
    so3VeeMatrix (Rᵀ * Matrix.vecMulVec u w - (Matrix.vecMulVec u w)ᵀ * R) = w ⨯₃ (Rᵀ *ᵥ u) := by
  ext k; fin_cases k <;> simp [so3VeeMatrix_def, cross_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
private lemma dot_dehomogJacobian_mulVec_K (q r v : Fin 3 → ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) :
    (dehomog q - dehomog r) ⬝ᵥ (dehomogJacobian q *ᵥ (K *ᵥ v)) =
      ((dehomogJacobian q * K)ᵀ *ᵥ (dehomog q - dehomog r)) ⬝ᵥ v := by
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

section ReprojGrads
variable {N : ℕ} (K : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin N → Fin 3 → ℝ) (P : Fin N → Fin 4 → ℝ)

/-- Analytical Euclidean gradient of `reprojectionErrorAmbient` with respect to `x`. -/
def reprojectionGradSnd (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ i : Fin N, (2 * P i 3) • ((dehomogJacobian (cameraProject K R x (P i)) * K)ᵀ *ᵥ
    (dehomog (cameraProject K R x (P i)) - dehomog (p i)))
theorem reprojectionGradSnd_def (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    reprojectionGradSnd K p P R x = ∑ i : Fin N, (2 * P i 3) •
      ((dehomogJacobian (cameraProject K R x (P i)) * K)ᵀ *ᵥ
        (dehomog (cameraProject K R x (P i)) - dehomog (p i))) := by rfl
private lemma hasFDerivAt_reprojectionError_snd_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (R : Matrix (Fin 3) (Fin 3) ℝ) (L : E →L[ℝ] Fin 3 → ℝ) (x : E)
    (hdepth : ∀ i : Fin N, cameraProject K R (L x) (P i) 2 ≠ 0) :
    HasFDerivAt (fun y ↦ reprojectionErrorAmbient K p P R (L y))
      ((dot3CLM (reprojectionGradSnd K p P R (L x))).comp L) x := by
  let g0 (i : Fin N) : Fin 3 → ℝ := K *ᵥ (R *ᵥ Fin.init (P i))
  let dg (i : Fin N) : E →L[ℝ] Fin 3 → ℝ :=
    { toFun := fun v ↦ P i 3 • (K *ᵥ L v)
      map_add' := fun _ _ ↦ by rw [map_add, Matrix.mulVec_add, smul_add]
      map_smul' := fun c _ ↦ by
        rw [map_smul, Matrix.mulVec_smul, smul_comm (P i 3) c, RingHom.id_apply]
      cont := by have hL : Continuous L := L.continuous; fun_prop }
  have hcam (i : Fin N) (y : E) : g0 i + dg i y = cameraProject K R (L y) (P i) := by
    rw [cameraProject_eq, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
  have hsum := hasFDerivAt_reprojectionSum_of_affine p g0 dg x
    (fun i ↦ by rw [hcam]; exact hdepth i)
  rw [show (fun y ↦ ∑ i : Fin N, ‖WithLp.toLp 2 (dehomog (p i) - dehomog (g0 i + dg i y))‖ ^ 2) =
      fun y ↦ reprojectionErrorAmbient K p P R (L y) from
    funext fun _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hcam]] at hsum
  refine hsum.congr_fderiv ?_
  ext v; simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, dot2CLM_apply,
    dot3CLM_apply, dehomogFDeriv_apply, hcam, reprojectionGradSnd_def, sum_dotProduct,
    smul_dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show dg i v = P i 3 • (K *ᵥ L v) from rfl, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, dot_dehomogJacobian_mulVec_K]; ring
/-- Explicit Fréchet derivative of `x ↦ reprojectionErrorAmbient K p P R x` away from zero depth. -/
theorem hasFDerivAt_reprojectionErrorAmbient_snd (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hdepth : ∀ i : Fin N, cameraProject K R x (P i) 2 ≠ 0) :
    HasFDerivAt (fun y ↦ reprojectionErrorAmbient K p P R y)
      (dot3CLM (reprojectionGradSnd K p P R x)) x :=
  hasFDerivAt_pi3_of_normed (fun _ ↦ rfl) (@hasFDerivAt_reprojectionError_snd_gen N K p P
    (Fin 3 → ℝ) Pi.normedAddCommGroup Pi.normedSpace R pi3IdNormed x hdepth)
/-- Differentiability of `x ↦ reprojectionErrorAmbient K p P R x` away from zero depth. -/
theorem differentiableAt_reprojectionErrorAmbient_snd (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hdepth : ∀ i : Fin N, cameraProject K R x (P i) 2 ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ reprojectionErrorAmbient K p P R y) x :=
  (hasFDerivAt_reprojectionErrorAmbient_snd K p P R x hdepth).differentiableAt
/-- Positive-depth differentiability of `x ↦ reprojectionErrorAmbient K p P R x`. -/
theorem differentiableAt_reprojectionErrorAmbient_snd_of_pos (R : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (hdepth : ∀ i : Fin N, 0 < cameraProject K R x (P i) 2) :
    DifferentiableAt ℝ (fun y ↦ reprojectionErrorAmbient K p P R y) x :=
  differentiableAt_reprojectionErrorAmbient_snd K p P R x fun i ↦ (hdepth i).ne'
/-- Explicit `fderiv` of `x ↦ reprojectionErrorAmbient K p P R x` away from zero depth. -/
theorem fderiv_reprojectionErrorAmbient_snd (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hdepth : ∀ i : Fin N, cameraProject K R x (P i) 2 ≠ 0) :
    fderiv ℝ (fun y ↦ reprojectionErrorAmbient K p P R y) x =
      dot3CLM (reprojectionGradSnd K p P R x) :=
  (hasFDerivAt_reprojectionErrorAmbient_snd K p P R x hdepth).fderiv
/-- Explicit Euclidean gradient `HasGradientAt` of `x ↦ reprojectionError K p P R x`. -/
theorem hasGradientAt_reprojectionError_snd (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hdepth : ∀ i : Fin N, cameraProject K R.1 x.ofLp (P i) 2 ≠ 0) :
    HasGradientAt (fun y ↦ reprojectionError K p P R y)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm (reprojectionGradSnd K p P R.1 x.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_reprojectionError_snd_gen K p P R.1
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap x hdepth).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, dot3CLM_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]; rfl
/-- Explicit gradient `gradient` of `x ↦ reprojectionError K p P R x` away from zero depth. -/
theorem gradient_reprojectionError_snd (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hdepth : ∀ i : Fin N, cameraProject K R.1 x.ofLp (P i) 2 ≠ 0) :
    gradient (fun y ↦ reprojectionError K p P R y) x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (reprojectionGradSnd K p P R.1 x.ofLp) :=
  (hasGradientAt_reprojectionError_snd K p P R x hdepth).gradient

/-- Ambient `3 × 3` matrix gradient of `R ↦ reprojectionErrorAmbient K p P R x`. -/
def reprojectionAmbientGradFst (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin N, Matrix.vecMulVec ((2 : ℝ) • ((dehomogJacobian (cameraProject K R x (P i)) * K)ᵀ *ᵥ
    (dehomog (cameraProject K R x (P i)) - dehomog (p i)))) (Fin.init (P i))
theorem reprojectionAmbientGradFst_def (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    reprojectionAmbientGradFst K p P R x = ∑ i : Fin N, Matrix.vecMulVec
      ((2 : ℝ) • ((dehomogJacobian (cameraProject K R x (P i)) * K)ᵀ *ᵥ
        (dehomog (cameraProject K R x (P i)) - dehomog (p i)))) (Fin.init (P i)) := by rfl
/-- Left-trivialized `SO(3)` gradient vector of `R ↦ reprojectionError K p P R x`. -/
def reprojectionLeftGradFst (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ∑ i : Fin N, Fin.init (P i) ⨯₃ (R.1ᵀ *ᵥ ((2 : ℝ) •
    ((dehomogJacobian (cameraProject K R.1 x.ofLp (P i)) * K)ᵀ *ᵥ
      (dehomog (cameraProject K R.1 x.ofLp (P i)) - dehomog (p i)))))
theorem reprojectionLeftGradFst_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reprojectionLeftGradFst K p P R x = ∑ i : Fin N, Fin.init (P i) ⨯₃ (R.1ᵀ *ᵥ ((2 : ℝ) •
      ((dehomogJacobian (cameraProject K R.1 x.ofLp (P i)) * K)ᵀ *ᵥ
        (dehomog (cameraProject K R.1 x.ofLp (P i)) - dehomog (p i))))) := by rfl
/-- Explicit Fréchet derivative of `R ↦ reprojectionErrorAmbient K p P R x` away from zero depth. -/
theorem hasFDerivAt_reprojectionErrorAmbient_fst (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hdepth : ∀ i : Fin N, cameraProject K R x (P i) 2 ≠ 0) :
    HasFDerivAt (fun M ↦ reprojectionErrorAmbient K p P M x)
      (matTraceCLM (reprojectionAmbientGradFst K p P R x)) R := by
  let g0 (i : Fin N) : Fin 3 → ℝ := P i 3 • (K *ᵥ x)
  let dg (i : Fin N) : Mat3NormedCLM (Fin 3 → ℝ) := mat3NormedCLMOf
    (fun H ↦ K *ᵥ (H *ᵥ Fin.init (P i))) (fun _ _ ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add])
    (fun _ _ ↦ by rw [Matrix.smul_mulVec, Matrix.mulVec_smul])
    (by rw [Matrix.linftyOpTopologicalSpace_eq]; fun_prop)
  let L0 : Mat3NormedCLM ℝ := mat3NormedCLMOf (matTraceCLM (reprojectionAmbientGradFst K p P R x))
    (matTraceCLM _).map_add (matTraceCLM _).map_smul (matTraceCLM _).continuous
  have hcam (i : Fin N) (M : Matrix (Fin 3) (Fin 3) ℝ) :
      g0 i + dg i M = cameraProject K M x (P i) := by
    rw [cameraProject_eq, Matrix.mulVec_add, Matrix.mulVec_smul, add_comm]; rfl
  refine hasFDerivAt_mat3_of_normed (f' := L0) (fun _ ↦ rfl) ?_
  have hsum := @hasFDerivAt_reprojectionSum_of_affine (Matrix (Fin 3) (Fin 3) ℝ)
    Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace N p g0 dg R
    (fun i ↦ by rw [hcam]; exact hdepth i)
  rw [show (fun M ↦ ∑ i : Fin N, ‖WithLp.toLp 2 (dehomog (p i) - dehomog (g0 i + dg i M))‖ ^ 2) =
      fun M ↦ reprojectionErrorAmbient K p P M x from
    funext fun _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hcam]] at hsum
  refine hsum.congr_fderiv ?_
  ext H; simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, dot2CLM_apply,
    smul_eq_mul, dehomogFDeriv_apply, hcam, reprojectionAmbientGradFst_def, Matrix.transpose_sum,
    Matrix.sum_mul, Matrix.trace_sum, trace_transpose_vecMulVec_mul, L0, mat3NormedCLMOf,
    matTraceCLM_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show dg i H = K *ᵥ (H *ᵥ Fin.init (P i)) from rfl, dot_dehomogJacobian_mulVec_K,
      smul_dotProduct, smul_eq_mul]
/-- Differentiability of `R ↦ reprojectionErrorAmbient K p P R x` away from zero depth. -/
theorem differentiableAt_reprojectionErrorAmbient_fst (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hdepth : ∀ i : Fin N, cameraProject K R x (P i) 2 ≠ 0) :
    DifferentiableAt ℝ (fun M ↦ reprojectionErrorAmbient K p P M x) R :=
  (hasFDerivAt_reprojectionErrorAmbient_fst K p P R x hdepth).differentiableAt
/-- Positive-depth differentiability of `R ↦ reprojectionErrorAmbient K p P R x`. -/
theorem differentiableAt_reprojectionErrorAmbient_fst_of_pos (R : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (hdepth : ∀ i : Fin N, 0 < cameraProject K R x (P i) 2) :
    DifferentiableAt ℝ (fun M ↦ reprojectionErrorAmbient K p P M x) R :=
  differentiableAt_reprojectionErrorAmbient_fst K p P R x fun i ↦ (hdepth i).ne'
/-- Ambient gradient matrix `D_R(reprojectionErrorAmbient K p P · x)(R)`. -/
theorem so3AmbientGrad_reprojectionErrorAmbient_fst (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hdepth : ∀ i : Fin N, cameraProject K R x (P i) 2 ≠ 0) :
    so3AmbientGrad (fun M ↦ reprojectionErrorAmbient K p P M x) R =
      reprojectionAmbientGradFst K p P R x := by
  ext a b; rw [so3AmbientGrad_def, Matrix.of_apply,
    (hasFDerivAt_reprojectionErrorAmbient_fst K p P R x hdepth).fderiv, matTraceCLM_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.single_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp
/-- Left-trivialized `SO(3)` gradient of `R ↦ reprojectionError K p P R x` in matrix-vee form. -/
theorem so3DualEquiv_leftTrivializedDiff_reprojectionError_fst_eq_vee
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hdepth : ∀ i : Fin N, cameraProject K R.1 x.ofLp (P i) 2 ≠ 0) :
    so3DualEquiv (leftTrivializedDiff so3I
        (fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ reprojectionError K p P M x) R) =
      so3VeeMatrix (R.1ᵀ * reprojectionAmbientGradFst K p P R.1 x.ofLp -
        (reprojectionAmbientGradFst K p P R.1 x.ofLp)ᵀ * R.1) := by
  rw [show (fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ reprojectionError K p P M x) =
      fun M ↦ reprojectionErrorAmbient K p P M.1 x.ofLp from rfl,
    so3DualEquiv_leftTrivializedDiff_comp_val
      (differentiableAt_reprojectionErrorAmbient_fst K p P R.1 x.ofLp hdepth),
    so3AmbientGrad_reprojectionErrorAmbient_fst K p P R.1 x.ofLp hdepth]
/-- **Left-trivialized `SO(3)` gradient of `R ↦ reprojectionError K p P R x`** away from zero
depth, expressed explicitly as `∑ i, P_world^i × (Rᵀ u^i)`. -/
theorem so3DualEquiv_leftTrivializedDiff_reprojectionError_fst
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hdepth : ∀ i : Fin N, cameraProject K R.1 x.ofLp (P i) 2 ≠ 0) :
    so3DualEquiv (leftTrivializedDiff so3I
        (fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ reprojectionError K p P M x) R) =
      reprojectionLeftGradFst K p P R x := by
  rw [so3DualEquiv_leftTrivializedDiff_reprojectionError_fst_eq_vee K p P R x hdepth,
    reprojectionAmbientGradFst_def, Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul,
    ← Finset.sum_sub_distrib, so3VeeMatrix_sum, reprojectionLeftGradFst_def]
  exact Finset.sum_congr rfl fun i _ ↦ so3VeeMatrix_transpose_mul_vecMulVec_sub R.1 _ _

end ReprojGrads

end ReprojectionCalculus

end Papers.arxiv_2103_14166
