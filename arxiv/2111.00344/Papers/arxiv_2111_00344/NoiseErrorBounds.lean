module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Mirzapour, Andrzej Cegielski, Tommy
   Elfving, "Convergence and Semi-convergence of a class of constrained block iterative
   methods", arXiv:2111.00344, https://arxiv.org/abs/2111.00344. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00344.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Regularized P-BIM Noise-Error Bounds, Elfving Polynomial, and Decreasing Relaxation

Formalization under standard Lean axioms of Section 3 (`SIRT:Sec`) and the Elfving polynomial /
decreasing-relaxation part of Section 4 of `arXiv:2111.00344` ("Convergence and Semi-convergence
of a Class of Constrained Block Iterative Methods", Mahdi Mirzapour, Andrzej Cegielski, Tommy
Elfving), together with repaired hypotheses and concrete counterexamples to literal source gaps.

## Source correspondence

- `Final-black.tex:1089` (`q1-form`): `opNorm_errMatrixQ_le`,
  `opNorm_errMatrixQ_eq_of_ker_ne_bot`, `opNorm_errMatrixQ_lt_of_injective`,
  `not_opNorm_errMatrixQ_eq_of_injective`, `exists_opNorm_errMatrixQ_gt`.
- `Final-black.tex:974-990, 1120` (Theorem 3, `upper:bound:block`, and control remark):
  `noiseError_upperBound_repaired`, `noiseError_upperBound_cyclic`,
  `exists_noiseError_upperBound_literal_counterexample`,
  `exists_noiseError_upperBound_ne_x0_counterexample`.
- `Final-black.tex:1124-1135` (positive regularization contraction remark):
  `lipschitzWith_pbimRegStep`, `pbimRegSeq_contraction_convergence`.
- `Final-black.tex:1137-1162` (`UpperNew` remark): `noiseError_upperBound_eq_theta`,
  `div_one_sub_sq_pow_le_sqrt`, `psiFn_le_sqrt_mul_sqrt_nat`, `noiseError_upperNew_repaired`,
  `exists_upperNew_literal_counterexample`.
- `Final-black.tex:1170-1174, 1195-1199` (Elfving polynomial `g_{k-1}` and `max:Psi`):
  `one_sub_mul_elfvingPoly`, `existsUnique_elfvingZeta`, `elfvingZeta_mem_Ioo`,
  `elfvingPoly_elfvingZeta`, `elfvingZeta_lt_bound`, `elfvingZeta_strictMono`,
  `elfvingZeta_pow_strictMono`, `tendsto_elfvingZeta_one`, `psiFn_le_elfving_max`,
  `exists_psiFn_eq_elfving_max`.
- `Final-black.tex:1175-1188` (Theorem 4, `thm:dec:relax`):
  `noiseError_decreasingRelax_repaired`, `exists_decreasingRelax_literal_counterexample_step`,
  `exists_decreasingRelax_literal_counterexample_barTheta`.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2111_00344

/-! ### Part 1: Error-Propagation Matrix Norm Bound (`q1-form`) -/

section ErrorMatrixQ

private lemma cfcSqrt_transpose_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]

private lemma hatMatrix_transpose_mul_self {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) :
    (CFC.sqrt M * A)ᵀ * (CFC.sqrt M * A) = Aᵀ * M * A := by
  rw [Matrix.transpose_mul, cfcSqrt_transpose_eq M, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt M) (CFC.sqrt M) A,
    CFC.sqrt_mul_sqrt_self M hM.nonneg, ← Matrix.mul_assoc]

private lemma cfcSqrt_det_ne_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).det ≠ 0 := by
  intro hd
  have hpos := hM.det_pos
  rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, Matrix.det_mul, hd, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma hatMatrix_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : CFC.sqrt M * A ≠ 0 := by
  intro h0
  apply hA
  calc
    A = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * A := by
      rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero hM).isUnit, Matrix.one_mul]
    _ = (CFC.sqrt M)⁻¹ * (CFC.sqrt M * A) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [h0, Matrix.mul_zero]

private lemma hatMatrix_injective {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hinj : Function.Injective A.toEuclideanLin) :
    Function.Injective (CFC.sqrt M * A).toEuclideanLin := by
  intro x y hxy
  apply hinj
  have hmul : ∀ z : EuclideanSpace ℝ (Fin n),
      (CFC.sqrt M * A).toEuclideanLin z = (CFC.sqrt M).toEuclideanLin (A.toEuclideanLin z) :=
    fun z ↦ WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec z.ofLp _ _).symm
  rw [hmul, hmul, ← sub_eq_zero, ← map_sub] at hxy
  have hv : CFC.sqrt M *ᵥ (A.toEuclideanLin x - A.toEuclideanLin y).ofLp = 0 :=
    congrArg WithLp.ofLp hxy
  refine sub_eq_zero.mp (WithLp.ofLp_injective 2 ?_)
  calc
    (A.toEuclideanLin x - A.toEuclideanLin y).ofLp
        = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) *ᵥ (A.toEuclideanLin x - A.toEuclideanLin y).ofLp := by
      rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero hM).isUnit, Matrix.one_mulVec]
    _ = (CFC.sqrt M)⁻¹ *ᵥ (CFC.sqrt M *ᵥ (A.toEuclideanLin x - A.toEuclideanLin y).ofLp) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

private lemma isHermitian_transpose_mul_posSemidef_mul {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) : (Aᵀ * M * A).IsHermitian := by
  rw [← hatMatrix_transpose_mul_self hM A, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt M * A)).isHermitian

private lemma isSelfAdjoint_errMatrixQ {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (α θ : ℝ) :
    IsSelfAdjoint (errMatrixQ M A α θ) := by
  rw [errMatrixQ_def]
  have h1 : IsSelfAdjoint ((1 - θ * α) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
    IsSelfAdjoint.smul (star_trivial _)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr LinearMap.IsSymmetric.id)
  have hsym : ((Aᵀ * M * A).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_transpose_mul_posSemidef_mul hM A)
  exact h1.sub (IsSelfAdjoint.smul (star_trivial _)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym))

private lemma inner_errMatrixQ_eq {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (α θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪errMatrixQ M A α θ x, x⟫_ℝ =
      (1 - θ * α) * ‖x‖ ^ 2 - θ * ‖(CFC.sqrt M * A).toEuclideanLin x‖ ^ 2 := by
  rw [errMatrixQ_apply, inner_sub_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  congr 2
  rw [real_inner_comm, ← hatMatrix_transpose_mul_self hM A]
  have hmul : ((CFC.sqrt M * A)ᵀ * (CFC.sqrt M * A)).toEuclideanLin x =
      (CFC.sqrt M * A)ᵀ.toEuclideanLin ((CFC.sqrt M * A).toEuclideanLin x) :=
    WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp _ _).symm
  rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

private lemma one_sub_mul_nonneg_of_step {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : θ ≤ 2 / (a + 2 * b)) : 0 ≤ 1 - θ * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · have hden : 0 < a + 2 * b := by linarith
    have hmul := mul_le_mul_of_nonneg_right hθ hb
    have hle1 : 2 / (a + 2 * b) * b ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hden]; linarith
    linarith

private lemma norm_hatMatrix_sq_le {m n : ℕ} (aHat : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖aHat.toEuclideanLin x‖ ^ 2 ≤ Matrix.spectralNorm aHat ^ 2 * ‖x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm aHat x) 2

private lemma opNorm_errMatrixQ_le_of_formBounds {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) {α θ b : ℝ} (hb : 0 ≤ b)
    (hlo : ∀ x : EuclideanSpace ℝ (Fin n),
      -b * ‖x‖ ^ 2 ≤ (1 - θ * α) * ‖x‖ ^ 2 - θ * ‖(CFC.sqrt M * A).toEuclideanLin x‖ ^ 2)
    (hhi : ∀ x : EuclideanSpace ℝ (Fin n),
      (1 - θ * α) * ‖x‖ ^ 2 - θ * ‖(CFC.sqrt M * A).toEuclideanLin x‖ ^ 2 ≤ b * ‖x‖ ^ 2) :
    ‖errMatrixQ M A α θ‖ ≤ b := by
  have hsa := isSelfAdjoint_errMatrixQ hM A α θ
  rw [hsa.opNorm_le_iff_smul_one_bounds hb,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsa,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  exact ⟨fun x _ ↦ by rw [RCLike.re_to_real, inner_errMatrixQ_eq hM A α θ x]; exact hlo x,
    fun x _ ↦ by rw [RCLike.re_to_real, inner_errMatrixQ_eq hM A α θ x]; exact hhi x⟩

/-- For any positive-semidefinite `M`, `0 ≤ α`, and `0 ≤ θ ≤ 2 / (‖M^{1/2} A‖^2 + 2 α)`,
`‖errMatrixQ M A α θ‖ ≤ 1 - θ α`. -/
theorem opNorm_errMatrixQ_le_of_posSemidef {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) {α θ : ℝ} (hα : 0 ≤ α) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 2 / (Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 + 2 * α)) :
    ‖errMatrixQ M A α θ‖ ≤ 1 - θ * α := by
  set aHat := CFC.sqrt M * A
  have hb_nn : 0 ≤ 1 - θ * α := one_sub_mul_nonneg_of_step (sq_nonneg _) hα hθ
  refine opNorm_errMatrixQ_le_of_formBounds hM A hb_nn (fun x ↦ ?_) (fun x ↦ ?_)
  · have hsum_nn : 0 ≤ Matrix.spectralNorm aHat ^ 2 + 2 * α :=
      add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hα)
    have hθ_sum : θ * (Matrix.spectralNorm aHat ^ 2 + 2 * α) ≤ 2 := by
      rcases eq_or_lt_of_le hsum_nn with h0 | hpos
      · rw [← h0, mul_zero]; norm_num
      · exact (le_div_iff₀ hpos).mp hθ
    have h1 := mul_le_mul_of_nonneg_left (norm_hatMatrix_sq_le aHat x) hθ0
    have h2 : -(1 - θ * α) ≤ 1 - θ * α - θ * Matrix.spectralNorm aHat ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x‖)]
  · linarith [mul_nonneg hθ0 (sq_nonneg ‖aHat.toEuclideanLin x‖)]

/-- Repaired spectral norm bound for `Q = errMatrixQ M A α θ` (`Final-black.tex:1089`,
`q1-form`): under `M.PosDef`, `A ≠ 0`, `0 < σ ≤ σ_min^+(M^{1/2} A)`, `α = σ^2`, and
`0 ≤ θ ≤ 2 / (‖M^{1/2} A‖^2 + 2 σ^2)`, `‖errMatrixQ M A α θ‖ ≤ 1 - θ σ^2`. -/
theorem opNorm_errMatrixQ_le {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (_hA : A ≠ 0) {σ α θ : ℝ} (hσ_pos : 0 < σ)
    (_hσ_le : σ ≤ Matrix.minPosSingularValue (CFC.sqrt M * A)) (hα : α = σ ^ 2)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 / (Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 + 2 * σ ^ 2)) :
    ‖errMatrixQ M A α θ‖ ≤ 1 - θ * σ ^ 2 := by
  subst hα
  exact opNorm_errMatrixQ_le_of_posSemidef hM.posSemidef A (pow_pos hσ_pos 2).le hθ0 hθ

/-- When `A.toEuclideanLin` has nontrivial kernel, `‖errMatrixQ M A α θ‖ = 1 - θ σ^2`. -/
theorem opNorm_errMatrixQ_eq_of_ker_ne_bot {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {σ α θ : ℝ} (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ Matrix.minPosSingularValue (CFC.sqrt M * A)) (hα : α = σ ^ 2)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 / (Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 + 2 * σ ^ 2))
    (hker : LinearMap.ker A.toEuclideanLin ≠ ⊥) :
    ‖errMatrixQ M A α θ‖ = 1 - θ * σ ^ 2 := by
  refine le_antisymm (opNorm_errMatrixQ_le hM hA hσ_pos hσ_le hα hθ0 hθ) ?_
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hx_mem
  have hAMA : (Aᵀ * M * A).toEuclideanLin x = 0 := WithLp.ofLp_injective 2 <| by
    have hx_vec : A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx_mem
    change (Aᵀ * M * A) *ᵥ x.ofLp = 0
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx_vec,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hQx : errMatrixQ M A α θ x = (1 - θ * σ ^ 2) • x := by
    rw [errMatrixQ_apply, hAMA, smul_zero, sub_zero, hα]
  have hb_nn : 0 ≤ 1 - θ * σ ^ 2 :=
    one_sub_mul_nonneg_of_step (sq_nonneg _) (pow_pos hσ_pos 2).le hθ
  have hnorm : (1 - θ * σ ^ 2) * ‖x‖ ≤ ‖errMatrixQ M A α θ‖ * ‖x‖ := by
    calc
      (1 - θ * σ ^ 2) * ‖x‖ = |1 - θ * σ ^ 2| * ‖x‖ := by rw [abs_of_nonneg hb_nn]
      _ = ‖errMatrixQ M A α θ x‖ := by rw [hQx, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖errMatrixQ M A α θ‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
  exact le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr hx_ne)

/-- When `A.toEuclideanLin` is injective and `0 < θ < 2 / (‖M^{1/2} A‖^2 + 2 σ^2)`,
`‖errMatrixQ M A α θ‖ < 1 - θ σ^2`. -/
theorem opNorm_errMatrixQ_lt_of_injective {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ} (_hA : A ≠ 0) {σ α θ : ℝ} (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ Matrix.minPosSingularValue (CFC.sqrt M * A)) (hα : α = σ ^ 2)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 2 / (Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 + 2 * σ ^ 2))
    (hinj : Function.Injective A.toEuclideanLin) :
    ‖errMatrixQ M A α θ‖ < 1 - θ * σ ^ 2 := by
  subst hα
  set aHat := CFC.sqrt M * A
  have hker_orth : (LinearMap.ker aHat.toEuclideanLin)ᗮ = ⊤ := by
    rw [LinearMap.ker_eq_bot.mpr (hatMatrix_injective hM hinj), Submodule.bot_orthogonal_eq_top]
  set b := max (1 - 2 * θ * σ ^ 2) (θ * (Matrix.spectralNorm aHat ^ 2 + σ ^ 2) - 1)
  have hθ_sum_lt : θ * (Matrix.spectralNorm aHat ^ 2 + 2 * σ ^ 2) < 2 :=
    (lt_div_iff₀ (by positivity)).mp hθ_lt
  have hb_lt : b < 1 - θ * σ ^ 2 := by
    rw [max_lt_iff]; constructor <;> nlinarith [mul_pos hθ_pos (sq_pos_of_pos hσ_pos)]
  have hσ_le_norm : σ ≤ Matrix.spectralNorm aHat := by
    rw [Matrix.spectralNorm_eq_l2OpNorm]
    exact hσ_le.trans (Matrix.minPosSingularValue_le_opNorm _)
  have hb_nn : 0 ≤ b := by
    have hsq_le := pow_le_pow_left₀ hσ_pos.le hσ_le_norm 2
    linarith [le_max_left (1 - 2 * θ * σ ^ 2) (θ * (Matrix.spectralNorm aHat ^ 2 + σ ^ 2) - 1),
      le_max_right (1 - 2 * θ * σ ^ 2) (θ * (Matrix.spectralNorm aHat ^ 2 + σ ^ 2) - 1),
      mul_nonneg hθ_pos.le (sub_nonneg.mpr hsq_le)]
  refine (opNorm_errMatrixQ_le_of_formBounds hM.posSemidef A hb_nn (fun x ↦ ?_)
    (fun x ↦ ?_)).trans_lt hb_lt
  · have h1 := mul_le_mul_of_nonneg_left (norm_hatMatrix_sq_le aHat x) hθ_pos.le
    have hb2 := mul_le_mul_of_nonneg_right
      (le_max_right (1 - 2 * θ * σ ^ 2) (θ * (Matrix.spectralNorm aHat ^ 2 + σ ^ 2) - 1))
      (sq_nonneg ‖x‖)
    linarith
  · have hx_orth : x ∈ (LinearMap.ker aHat.toEuclideanLin)ᗮ := by rw [hker_orth]; trivial
    have hlow := Matrix.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker aHat hx_orth
    have hσ_sq : σ ^ 2 * ‖x‖ ^ 2 ≤ ‖aHat.toEuclideanLin x‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ_pos.le hσ_le 2) (sq_nonneg ‖x‖)]
    have h1 := mul_le_mul_of_nonneg_left hσ_sq hθ_pos.le
    have hb1 := mul_le_mul_of_nonneg_right
      (le_max_left (1 - 2 * θ * σ ^ 2) (θ * (Matrix.spectralNorm aHat ^ 2 + σ ^ 2) - 1))
      (sq_nonneg ‖x‖)
    linarith

/-! ### Private `Fin 1` / `Fin 2` Helpers for Concrete Counterexamples -/

section CounterexampleHelpers

private lemma spectralNorm_one_fin1 :
    Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  rw [Matrix.spectralNorm_def]
  have hid : LinearMap.toContinuousLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext x i; simp
  rw [hid, ContinuousLinearMap.norm_id]

private lemma minPosSingularValue_one_fin1 :
    Matrix.minPosSingularValue (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  rw [Matrix.minPosSingularValue_def]
  have hrank : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by simp
  rw [hrank, Nat.sub_self, ← Matrix.singularValue_def,
    Matrix.singularValue_zero_eq_spectralNorm, spectralNorm_one_fin1]

private noncomputable def e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

private lemma one_toEuclideanLin (v : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (by simp)

private lemma errMatrixQ_one_one_apply (α θ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    errMatrixQ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 α θ x = (1 - θ * α - θ) • x := by
  rw [errMatrixQ_apply, Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, one_toEuclideanLin,
    sub_smul (1 - θ * α) θ x]

private lemma regGradStep_one_one_smul_e0 (α x b : ℝ) :
    regGradStep (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 α (x • e0) (b • e0) =
      (b - (1 + α) * x) • e0 := by
  rw [regGradStep_apply, Matrix.transpose_one, one_toEuclideanLin, one_toEuclideanLin,
    one_toEuclideanLin, ← sub_smul, smul_smul, ← sub_smul]
  congr 1; ring

private lemma nearestPointProj_univ (x : EuclideanSpace ℝ (Fin 1)) :
    Metric.nearestPointProj Set.univ x = x := by
  have h := Metric.norm_sub_nearestPointProj_eq_infDist Set.univ_nonempty isClosed_univ
    convex_univ x
  rw [Metric.infDist_zero_of_mem (Set.mem_univ x), norm_eq_zero, sub_eq_zero] at h
  exact h.symm

private lemma sigmaMin_const_one {p : ℕ} [NeZero p] :
    sigmaMin (fun _ : Fin p ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin p ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  rw [sigmaMin_def]
  have h : (fun _ : Fin p ↦
      Matrix.minPosSingularValue (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1)) =
      fun _ ↦ (1 : ℝ) := by
    ext t; rw [CFC.sqrt_one, Matrix.one_mul, minPosSingularValue_one_fin1]
  rw [h, Finset.inf'_const]

private noncomputable def fin2D (t : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  if t = 0 then e0 else (-1 : ℝ) • e0

private lemma deltaHat_fin2_one :
    deltaHat (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) fin2D = 1 := by
  rw [deltaHat_def]
  have hfn : (fun t : Fin 2 ↦
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin
        ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (fin2D t))‖) = fun _ ↦ 1 := by
    ext t
    rw [Matrix.transpose_one, one_toEuclideanLin, one_toEuclideanLin, fin2D]
    by_cases ht : t = 0 <;> simp [ht, norm_e0]
  rw [hfn, Finset.sup'_const]

private lemma pbimSeq_fin2_norm_eq :
    ‖pbimRegSeq (fun _ ↦ Set.univ) (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun t ↦ 0 + fin2D t)
        (cyclicControl 2) 1 (fun _ ↦ 1) 0 2 -
      pbimRegSeq (fun _ ↦ Set.univ) (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
        (cyclicControl 2) 1 (fun _ ↦ 1) 0 2‖ = 2 := by
  let C : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let b : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun t ↦ 0 + fin2D t
  have hx1 : pbimRegSeq C M M b (cyclicControl 2) 1 (fun _ ↦ 1) 0 1 = (1 : ℝ) • e0 := by
    rw [pbimRegSeq_succ, pbimRegSeq_zero, pbimRegStep_apply, nearestPointProj_univ]
    have hb0 : b (cyclicControl 2 0) = (1 : ℝ) • e0 := by
      rw [show cyclicControl 2 0 = 0 from Fin.ext (by simp)]; simp [b, fin2D]
    rw [hb0, show (0 : EuclideanSpace ℝ (Fin 1)) = (0 : ℝ) • e0 from (zero_smul ℝ e0).symm,
      show M (cyclicControl 2 0) = 1 from rfl, regGradStep_one_one_smul_e0]; norm_num
  have hx2 : pbimRegSeq C M M b (cyclicControl 2) 1 (fun _ ↦ 1) 0 2 = (-2 : ℝ) • e0 := by
    rw [pbimRegSeq_succ, hx1, pbimRegStep_apply, nearestPointProj_univ]
    have hb1 : b (cyclicControl 2 1) = (-1 : ℝ) • e0 := by
      rw [show cyclicControl 2 1 = 1 from Fin.ext (by simp)]; simp [b, fin2D]
    rw [hb1, show M (cyclicControl 2 1) = 1 from rfl, regGradStep_one_one_smul_e0]
    conv_lhs => arg 2; rw [one_smul]
    rw [← add_smul]; norm_num
  have hxBar2 : pbimRegSeq C M M (fun _ ↦ 0) (cyclicControl 2) 1 (fun _ ↦ 1) 0 2 = 0 := by
    rw [pbimRegSeq_succ, pbimRegSeq_succ, pbimRegSeq_zero, pbimRegStep_apply, pbimRegStep_apply,
      nearestPointProj_univ]
    simp [C, regGradStep_apply, nearestPointProj_univ]
  change ‖pbimRegSeq C M M b (cyclicControl 2) 1 (fun _ ↦ 1) 0 2 -
    pbimRegSeq C M M (fun _ ↦ 0) (cyclicControl 2) 1 (fun _ ↦ 1) 0 2‖ = 2
  rw [hx2, hxBar2, sub_zero, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]; norm_num

end CounterexampleHelpers

/-- Counterexample to literal equality in `q1-form`: for `1 × 1` `A = 1` (injective), `M = 1`,
`σ = 1`, `α = 1`, `θ = 1 / 2`, we have `‖errMatrixQ M A α θ‖ = 0 < 1 / 2 = 1 - θ σ^2`. -/
theorem not_opNorm_errMatrixQ_eq_of_injective :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (σ α θ : ℝ),
      M.PosDef ∧ A ≠ 0 ∧ Function.Injective A.toEuclideanLin ∧
      0 < σ ∧ σ ≤ Matrix.minPosSingularValue (CFC.sqrt M * A) ∧ α = σ ^ 2 ∧
      0 < θ ∧ θ ≤ 2 / (Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 + 2 * σ ^ 2) ∧
      ‖errMatrixQ M A α θ‖ < 1 - θ * σ ^ 2 := by
  refine ⟨1, 1, 1, 1, 1 / 2, Matrix.PosDef.one, one_ne_zero, ?_, one_pos, ?_, by norm_num,
    by norm_num, ?_, ?_⟩
  · intro x y hxy; simpa using hxy
  · rw [CFC.sqrt_one, Matrix.one_mul, minPosSingularValue_one_fin1]
  · rw [CFC.sqrt_one, Matrix.one_mul, spectralNorm_one_fin1]; norm_num
  · have hQ : errMatrixQ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (1 / 2) = 0 := by
      ext x i; rw [errMatrixQ_one_one_apply]; norm_num
    rw [hQ, norm_zero]; norm_num

/-- Counterexample showing `q1-form` fails (`‖Q‖ > 1 - θ σ^2`) when `θ = 1 / ‖M^{1/2} A‖^2`
exceeds `2 / (‖M^{1/2} A‖^2 + 2 σ^2)`. -/
theorem exists_opNorm_errMatrixQ_gt :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (σ α θ : ℝ),
      M.PosDef ∧ A ≠ 0 ∧ 0 < σ ∧ σ ≤ Matrix.minPosSingularValue (CFC.sqrt M * A) ∧
      α = σ ^ 2 ∧ θ = 1 / Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 ∧
      1 - θ * σ ^ 2 < ‖errMatrixQ M A α θ‖ := by
  refine ⟨1, 1, 1, 1, 1, Matrix.PosDef.one, one_ne_zero, one_pos, ?_, by norm_num, ?_, ?_⟩
  · rw [CFC.sqrt_one, Matrix.one_mul, minPosSingularValue_one_fin1]
  · rw [CFC.sqrt_one, Matrix.one_mul, spectralNorm_one_fin1]; norm_num
  · have hle := ContinuousLinearMap.le_opNorm (errMatrixQ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1) e0
    rw [errMatrixQ_one_one_apply, show (1 - 1 * 1 - 1 : ℝ) = -1 by norm_num, neg_one_smul,
      norm_neg, norm_e0, mul_one] at hle
    linarith

end ErrorMatrixQ

/-! ### Part 2: Theorem 3 (`upper:bound:block`), Contraction Remark, and `UpperNew` -/

section Theorem3AndRemarks

private lemma sigmaMin_pos {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ}
    {A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ}
    (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef) : 0 < sigmaMin M A := by
  rw [sigmaMin_def, Finset.lt_inf'_iff]
  exact fun t _ ↦ Matrix.minPosSingularValue_pos_iff.mpr (hatMatrix_ne_zero (hMA t).2 (hMA t).1)

private lemma deltaHat_nonneg {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) : 0 ≤ deltaHat M A deltaB := by
  rw [deltaHat_def]
  exact (norm_nonneg _).trans (Finset.le_sup'
    (fun t : Fin p ↦ ‖(A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (deltaB t))‖)
    (Finset.mem_univ (0 : Fin p)))

private lemma uHatMax_nonneg {p n : ℕ} {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (bBar : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (xBar : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 ≤ uHatMax M A bBar idx α xBar k := by
  rw [uHatMax_def]
  exact (norm_nonneg _).trans (Finset.le_sup' (fun s ↦
    ‖regGradStep (M (idx s)) (A (idx s)) α (xBar s) (bBar (idx s))‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

private lemma etaMin_pos_of_pos {θ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hθ : ∀ j < k, 0 < θ j) : 0 < etaMin θ (k - 1) := by
  rw [etaMin_def, Finset.lt_inf'_iff]
  exact fun j hj ↦ hθ j (by rw [Finset.mem_range] at hj; omega)

private lemma etaMax_nonneg_of_pos {θ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hθ : ∀ j < k, 0 < θ j) : 0 ≤ etaMax θ (k - 1) := by
  rw [etaMax_def]
  exact (hθ 0 hk).le.trans (Finset.le_sup' θ (Finset.mem_range.mpr (by omega)))

private lemma regGradStep_sub_eq {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (α θ θBar : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (b bBar : EuclideanSpace ℝ (Fin m)) :
    (x + θ • regGradStep M A α x b) - (xBar + θBar • regGradStep M A α xBar bBar) =
      errMatrixQ M A α θ (x - xBar) +
        θ • Aᵀ.toEuclideanLin (M.toEuclideanLin (b - bBar)) +
        (θ - θBar) • regGradStep M A α xBar bBar := by
  rw [regGradStep_apply, regGradStep_apply, errMatrixQ_apply]
  have hmul : (Aᵀ * M * A).toEuclideanLin (x - xBar) =
      Aᵀ.toEuclideanLin (M.toEuclideanLin (A.toEuclideanLin (x - xBar))) :=
    WithLp.ofLp_injective 2 <| by
      change (Aᵀ * M * A) *ᵥ (x - xBar).ofLp = Aᵀ *ᵥ (M *ᵥ (A *ᵥ (x - xBar).ofLp))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsub : (b - A.toEuclideanLin x) - (bBar - A.toEuclideanLin xBar) =
      (b - bBar) - A.toEuclideanLin (x - xBar) := by rw [map_sub]; abel
  have h1 : Aᵀ.toEuclideanLin (M.toEuclideanLin (b - A.toEuclideanLin x)) -
      Aᵀ.toEuclideanLin (M.toEuclideanLin (bBar - A.toEuclideanLin xBar)) =
      Aᵀ.toEuclideanLin (M.toEuclideanLin (b - bBar)) -
        (Aᵀ * M * A).toEuclideanLin (x - xBar) := by
    rw [hmul, ← map_sub, ← map_sub, hsub, map_sub, map_sub]
  ext i
  have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h1
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1i ⊢
  linear_combination θ * h1i

private lemma pbimRegSeq_recurrence_le {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) {α : ℝ} (hα : 0 ≤ α)
    (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) {k j : ℕ} (hj : j < k)
    (hθj0 : 0 ≤ θ j)
    (hθj : θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α)) :
    ‖pbimRegSeq C M A b idx α θ x₀ (j + 1) -
        pbimRegSeq C M A bBar idx α θBar xBar₀ (j + 1)‖ ≤
      (1 - etaMin θ (k - 1) * α) *
        ‖pbimRegSeq C M A b idx α θ x₀ j - pbimRegSeq C M A bBar idx α θBar xBar₀ j‖ +
      (gammaMax θBar θ (k - 1) *
          uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
        etaMax θ (k - 1) * deltaHat M A deltaB) := by
  set x := pbimRegSeq C M A b idx α θ x₀
  set xBar := pbimRegSeq C M A bBar idx α θBar xBar₀
  set t := idx j
  have hproj : ‖x (j + 1) - xBar (j + 1)‖ ≤
      ‖(x j + θ j • regGradStep (M t) (A t) α (x j) (b t)) -
        (xBar j + θBar j • regGradStep (M t) (A t) α (xBar j) (bBar t))‖ := by
    dsimp only [x, xBar]
    rw [pbimRegSeq_succ, pbimRegSeq_succ, pbimRegStep_apply, pbimRegStep_apply]
    exact Metric.norm_nearestPointProj_sub_le (hC_ne t) (hC_closed t) (hC_conv t) _ _
  rw [regGradStep_sub_eq] at hproj
  have hnorm1 := norm_add_le
    (errMatrixQ (M t) (A t) α (θ j) (x j - xBar j) +
      θ j • (A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (b t - bBar t)))
    ((θ j - θBar j) • regGradStep (M t) (A t) α (xBar j) (bBar t))
  have hnorm2 := norm_add_le (errMatrixQ (M t) (A t) α (θ j) (x j - xBar j))
    (θ j • (A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (b t - bBar t)))
  have hsm1 : ‖θ j • (A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (b t - bBar t))‖ =
      θ j * ‖(A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (deltaB t))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθj0, hb t, add_sub_cancel_left]
  have hsm2 : ‖(θ j - θBar j) • regGradStep (M t) (A t) α (xBar j) (bBar t)‖ =
      |θBar j - θ j| * ‖regGradStep (M t) (A t) α (xBar j) (bBar t)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have hop := ContinuousLinearMap.le_opNorm (errMatrixQ (M t) (A t) α (θ j)) (x j - xBar j)
  have hQ := opNorm_errMatrixQ_le_of_posSemidef (hMA t).2.posSemidef (A t) hα hθj0 hθj
  have hj_mem : j ∈ Finset.range (k - 1 + 1) := Finset.mem_range.mpr (by omega)
  have heta_min : etaMin θ (k - 1) ≤ θ j := by rw [etaMin_def]; exact Finset.inf'_le θ hj_mem
  have heta_max : θ j ≤ etaMax θ (k - 1) := by rw [etaMax_def]; exact Finset.le_sup' θ hj_mem
  have hgamma : |θBar j - θ j| ≤ gammaMax θBar θ (k - 1) := by
    rw [gammaMax_def]; exact Finset.le_sup' (fun s ↦ |θBar s - θ s|) hj_mem
  have huhat : ‖regGradStep (M t) (A t) α (xBar j) (bBar t)‖ ≤
      uHatMax M A bBar idx α xBar (k - 1) := by
    rw [uHatMax_def]
    exact Finset.le_sup' (fun s ↦
      ‖regGradStep (M (idx s)) (A (idx s)) α (xBar s) (bBar (idx s))‖) hj_mem
  have hdelta : ‖(A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (deltaB t))‖ ≤
      deltaHat M A deltaB := by
    rw [deltaHat_def]
    exact Finset.le_sup' (fun s ↦ ‖(A s)ᵀ.toEuclideanLin ((M s).toEuclideanLin (deltaB s))‖)
      (Finset.mem_univ t)
  have h1 : ‖errMatrixQ (M t) (A t) α (θ j)‖ * ‖x j - xBar j‖ ≤
      (1 - etaMin θ (k - 1) * α) * ‖x j - xBar j‖ :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right heta_min hα])
      (norm_nonneg _)
  have h2 := mul_le_mul heta_max hdelta (norm_nonneg _) (hθj0.trans heta_max)
  have h3 := mul_le_mul hgamma huhat (norm_nonneg _) ((abs_nonneg _).trans hgamma)
  linarith

private lemma linear_recurrence_geom_sum {e : ℕ → ℝ} {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (he0 : e 0 = 0) {k : ℕ} (hrec : ∀ j < k, e (j + 1) ≤ q * e j + B) :
    e k ≤ B * ((1 - q ^ k) / (1 - q)) := by
  have hsum : ∀ n ≤ k, e n ≤ B * ∑ i ∈ Finset.range n, q ^ i := by
    intro n hn
    induction n with
    | zero => simp [he0]
    | succ n ih =>
      have h1 := hrec n hn
      have h2 := ih (Nat.le_of_succ_le hn)
      have h3 : q * (B * ∑ i ∈ Finset.range n, q ^ i) + B =
          B * ∑ i ∈ Finset.range (n + 1), q ^ i := by
        rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one]
        congr 1
        rw [← mul_assoc, mul_comm q B, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' q i).symm
      linarith [mul_le_mul_of_nonneg_left h2 hq0]
  have h := hsum k le_rfl
  rw [geom_sum_eq hq1.ne] at h
  rwa [← neg_div_neg_eq, neg_sub, neg_sub] at h

/-- **Repaired Theorem 3 (`upper:bound:block`, `Final-black.tex:974-990` and Remark `L1120`)**:
upper bound on `‖x^k - xBar^k‖` for any shared control `idx`, under `x₀ = xBar₀`, `α = σ̲^2`,
`A_t ≠ 0`, `M_t.PosDef`, closed convex nonempty `C_t`, and
`0 < θ_j ≤ 2 / (‖M_{idx j}^{1/2} A_{idx j}‖^2 + 2 α)` for `j < k`. -/
theorem noiseError_upperBound_repaired {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) (θ θBar : ℕ → ℝ)
    (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀) {k : ℕ} (hk : 1 ≤ k)
    (hθ : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α)) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      (1 / sigmaMin M A) *
        ((gammaMax θBar θ (k - 1) *
            uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
          etaMax θ (k - 1) * deltaHat M A deltaB) / etaMin θ (k - 1)) *
        psiFn k (sigmaMin M A) (etaMin θ (k - 1)) := by
  have hσ_pos : 0 < sigmaMin M A := sigmaMin_pos hMA
  have hα_nn : 0 ≤ α := by rw [hα]; exact sq_nonneg _
  have hη_pos : 0 < etaMin θ (k - 1) := etaMin_pos_of_pos hk fun j hj ↦ (hθ j hj).1
  obtain ⟨j₀, hj₀_mem, hη_eq⟩ : ∃ j₀ ∈ Finset.range (k - 1 + 1), etaMin θ (k - 1) = θ j₀ := by
    rw [etaMin_def]; exact Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one θ
  have hj₀_lt : j₀ < k := by rw [Finset.mem_range] at hj₀_mem; omega
  have hq0 : 0 ≤ 1 - etaMin θ (k - 1) * α := by
    rw [hη_eq]
    exact one_sub_mul_nonneg_of_step (sq_nonneg _) hα_nn (hθ j₀ hj₀_lt).2
  have hq1 : 1 - etaMin θ (k - 1) * α < 1 := by
    have hα_pos : 0 < α := by rw [hα]; exact sq_pos_of_pos hσ_pos
    linarith [mul_pos hη_pos hα_pos]
  have he0 : ‖pbimRegSeq C M A b idx α θ x₀ 0 -
      pbimRegSeq C M A bBar idx α θBar xBar₀ 0‖ = 0 := by
    rw [pbimRegSeq_zero, pbimRegSeq_zero, hx0, sub_self, norm_zero]
  have hgeom := linear_recurrence_geom_sum
    (e := fun j ↦ ‖pbimRegSeq C M A b idx α θ x₀ j - pbimRegSeq C M A bBar idx α θBar xBar₀ j‖)
    hq0 hq1 he0 fun j hj ↦
      pbimRegSeq_recurrence_le C hC_ne hC_closed hC_conv M A hMA b bBar deltaB hb idx hα_nn
        θ θBar x₀ xBar₀ hj (hθ j hj).1.le (hθ j hj).2
  refine hgeom.trans_eq ?_
  rw [psiFn_def, hα, show 1 - (1 - etaMin θ (k - 1) * sigmaMin M A ^ 2) =
    etaMin θ (k - 1) * sigmaMin M A ^ 2 by ring]
  field_simp [hσ_pos.ne', hη_pos.ne']

/-- Cyclic-control specialization of `noiseError_upperBound_repaired`. -/
theorem noiseError_upperBound_cyclic {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) (θ θBar : ℕ → ℝ)
    (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀) {k : ℕ} (hk : 1 ≤ k)
    (hθ : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm
        (CFC.sqrt (M (cyclicControl p j)) * A (cyclicControl p j)) ^ 2 + 2 * α)) :
    ‖pbimRegSeq C M A b (cyclicControl p) α θ x₀ k -
        pbimRegSeq C M A bBar (cyclicControl p) α θBar xBar₀ k‖ ≤
      (1 / sigmaMin M A) *
        ((gammaMax θBar θ (k - 1) *
            uHatMax M A bBar (cyclicControl p) α
              (pbimRegSeq C M A bBar (cyclicControl p) α θBar xBar₀) (k - 1) +
          etaMax θ (k - 1) * deltaHat M A deltaB) / etaMin θ (k - 1)) *
        psiFn k (sigmaMin M A) (etaMin θ (k - 1)) :=
  noiseError_upperBound_repaired C hC_ne hC_closed hC_conv M A hMA b bBar deltaB hb
    (cyclicControl p) α hα θ θBar x₀ xBar₀ hx0 hk hθ

/-- Counterexample to literal Theorem 3 (`upper:bound:block`): with `θ_j = θBar_j = 1 =
1 / ‖M^{1/2} A‖^2`, a 2-block system satisfies `‖x^2 - xBar^2‖ = 2 > 1 = RHS`. -/
theorem exists_noiseError_upperBound_literal_counterexample :
    ∃ (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (b bBar deltaB : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (α : ℝ) (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ t, (C t).Nonempty ∧ IsClosed (C t) ∧ Convex ℝ (C t)) ∧
      (∀ t, A t ≠ 0 ∧ (M t).PosDef) ∧ (∀ t, b t = bBar t + deltaB t) ∧
      x₀ = xBar₀ ∧ α = sigmaMin M A ^ 2 ∧
      (∀ j t, 0 < θ j ∧ θ j ≤ 1 / Matrix.spectralNorm (CFC.sqrt (M t) * A t) ^ 2) ∧
      (1 / sigmaMin M A) *
        ((gammaMax θBar θ 1 *
            uHatMax M A bBar (cyclicControl 2) α
              (pbimRegSeq C M A bBar (cyclicControl 2) α θBar xBar₀) 1 +
          etaMax θ 1 * deltaHat M A deltaB) / etaMin θ 1) *
        psiFn 2 (sigmaMin M A) (etaMin θ 1) <
      ‖pbimRegSeq C M A b (cyclicControl 2) α θ x₀ 2 -
        pbimRegSeq C M A bBar (cyclicControl 2) α θBar xBar₀ 2‖ := by
  refine ⟨fun _ ↦ Set.univ, fun _ ↦ 1, fun _ ↦ 1, fun t ↦ 0 + fin2D t, fun _ ↦ 0, fin2D,
    1, fun _ ↦ 1, fun _ ↦ 1, 0, 0,
    fun _ ↦ ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩,
    fun _ ↦ ⟨one_ne_zero, Matrix.PosDef.one⟩, fun _ ↦ rfl, rfl, ?_, ?_, ?_⟩
  · rw [sigmaMin_const_one]; norm_num
  · intro _ _; rw [CFC.sqrt_one, Matrix.one_mul, spectralNorm_one_fin1]; norm_num
  · have hgam : gammaMax (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) 1 = 0 := by
      rw [gammaMax_def]; simp [Finset.sup'_const]
    have hmin : etaMin (fun _ : ℕ ↦ (1 : ℝ)) 1 = 1 := by
      rw [etaMin_def]; simp [Finset.inf'_const]
    have hmax : etaMax (fun _ : ℕ ↦ (1 : ℝ)) 1 = 1 := by
      rw [etaMax_def]; simp [Finset.sup'_const]
    rw [sigmaMin_const_one, hgam, zero_mul, zero_add, hmin, hmax, deltaHat_fin2_one,
      psiFn_def, pbimSeq_fin2_norm_eq]
    norm_num

/-- Counterexample showing `x₀ = xBar₀` is necessary in Theorem 3 (`upper:bound:block`). -/
theorem exists_noiseError_upperBound_ne_x0_counterexample :
    ∃ (C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)))
      (M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (b bBar deltaB : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (α : ℝ) (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ t, (C t).Nonempty ∧ IsClosed (C t) ∧ Convex ℝ (C t)) ∧
      (∀ t, A t ≠ 0 ∧ (M t).PosDef) ∧ (∀ t, b t = bBar t + deltaB t) ∧
      α = sigmaMin M A ^ 2 ∧
      (∀ j, 0 < θ j ∧ θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M 0) * A 0) ^ 2 + 2 * α)) ∧
      (1 / sigmaMin M A) *
        ((gammaMax θBar θ 0 *
            uHatMax M A bBar (fun _ ↦ 0) α
              (pbimRegSeq C M A bBar (fun _ ↦ 0) α θBar xBar₀) 0 +
          etaMax θ 0 * deltaHat M A deltaB) / etaMin θ 0) *
        psiFn 1 (sigmaMin M A) (etaMin θ 0) <
      ‖pbimRegSeq C M A b (fun _ ↦ 0) α θ x₀ 1 -
        pbimRegSeq C M A bBar (fun _ ↦ 0) α θBar xBar₀ 1‖ := by
  let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let M1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  refine ⟨fun _ ↦ Set.univ, M1, M1, b, b, b, 1, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, e0, 0,
    fun _ ↦ ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩,
    fun _ ↦ ⟨one_ne_zero, Matrix.PosDef.one⟩, fun _ ↦ (add_zero _).symm, ?_, ?_, ?_⟩
  · rw [sigmaMin_const_one]; norm_num
  · intro _; rw [CFC.sqrt_one, Matrix.one_mul, spectralNorm_one_fin1]; norm_num
  · have hgam : gammaMax (fun _ : ℕ ↦ (1 / 4 : ℝ)) (fun _ : ℕ ↦ (1 / 4 : ℝ)) 0 = 0 := by
      rw [gammaMax_def]; simp
    have hdelta : deltaHat M1 M1 b = 0 := by rw [deltaHat_def]; simp [b]
    have hx1 : pbimRegSeq (fun _ ↦ Set.univ) M1 M1 b (fun _ ↦ 0) 1
        (fun _ ↦ 1 / 4) e0 1 = (1 / 2 : ℝ) • e0 := by
      rw [pbimRegSeq_succ, pbimRegSeq_zero, pbimRegStep_apply, nearestPointProj_univ,
        show e0 = (1 : ℝ) • e0 from (one_smul ℝ e0).symm,
        show b 0 = (0 : ℝ) • e0 from (zero_smul ℝ e0).symm,
        show M1 0 = 1 from rfl, regGradStep_one_one_smul_e0, smul_smul, ← add_smul]
      norm_num
    have hxBar1 : pbimRegSeq (fun _ ↦ Set.univ) M1 M1 b (fun _ ↦ 0) 1
        (fun _ ↦ 1 / 4) 0 1 = 0 := by
      rw [pbimRegSeq_succ, pbimRegSeq_zero, pbimRegStep_apply, nearestPointProj_univ]
      simp [b, regGradStep_apply]
    rw [hgam, hdelta, zero_mul, mul_zero, add_zero, zero_div, mul_zero, zero_mul,
      hx1, hxBar1, sub_zero, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    norm_num

/-- **Lipschitz contraction of a single regularized P-BIM step (`Final-black.tex:1124-1135`)**:
under `M_{idx k}.PosDef`, `0 ≤ α`, and `0 ≤ θ_k ≤ 2 / (‖M_{idx k}^{1/2} A_{idx k}‖^2 + 2 α)`,
`pbimRegStep C M A b idx α θ k` is `(1 - θ_k α)`-Lipschitz. -/
theorem lipschitzWith_pbimRegStep {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (hM : ∀ t, (M t).PosDef) (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) {α : ℝ} (hα : 0 ≤ α) (θ : ℕ → ℝ) (k : ℕ) (hθ0 : 0 ≤ θ k)
    (hθ : θ k ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx k)) * A (idx k)) ^ 2 + 2 * α)) :
    ∃ hnn : 0 ≤ 1 - θ k * α,
      LipschitzWith ⟨1 - θ k * α, hnn⟩ (pbimRegStep C M A b idx α θ k) := by
  have hnn : 0 ≤ 1 - θ k * α := one_sub_mul_nonneg_of_step (sq_nonneg _) hα hθ
  refine ⟨hnn, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pbimRegStep_apply, pbimRegStep_apply]
  set t := idx k
  have hproj := Metric.norm_nearestPointProj_sub_le (hC_ne t) (hC_closed t) (hC_conv t)
    (x + θ k • regGradStep (M t) (A t) α x (b t))
    (y + θ k • regGradStep (M t) (A t) α y (b t))
  have hsub := regGradStep_sub_eq (M t) (A t) α (θ k) (θ k) x y (b t) (b t)
  rw [sub_self, map_zero, map_zero, smul_zero, sub_self, zero_smul, add_zero, add_zero] at hsub
  rw [hsub] at hproj
  have hQ := opNorm_errMatrixQ_le_of_posSemidef (hM t).posSemidef (A t) hα hθ0 hθ
  exact hproj.trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))

/-- **Linear convergence under positive regularization (`Final-black.tex:1124-1135`)**:
when `0 < α`, `M_t` is SPD, `0 < θ_min ≤ θ_k ≤ 2 / (‖M_{idx k}^{1/2} A_{idx k}‖^2 + 2 α)`,
and `xStar` is a common fixed point of every step, iterates converge linearly to `xStar`. -/
theorem pbimRegSeq_contraction_convergence {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (hM : ∀ t, (M t).PosDef) (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) {α θ_min : ℝ} (hα : 0 < α) (hθ_min : 0 < θ_min)
    (θ : ℕ → ℝ) (hθ_lo : ∀ k, θ_min ≤ θ k)
    (hθ_hi : ∀ k,
      θ k ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx k)) * A (idx k)) ^ 2 + 2 * α))
    (x₀ xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : ∀ k, pbimRegStep C M A b idx α θ k xStar = xStar) :
    let ρ := 1 - θ_min * α
    0 ≤ ρ ∧ ρ < 1 ∧
      (∀ k, ‖pbimRegSeq C M A b idx α θ x₀ k - xStar‖ ≤ ρ ^ k * ‖x₀ - xStar‖) ∧
      Tendsto (pbimRegSeq C M A b idx α θ x₀) atTop (𝓝 xStar) := by
  set ρ := 1 - θ_min * α
  have hθ0 : ∀ k, 0 ≤ θ k := fun k ↦ hθ_min.le.trans (hθ_lo k)
  have h0_nn := one_sub_mul_nonneg_of_step (sq_nonneg _) hα.le (hθ_hi 0)
  have hρ0 : 0 ≤ ρ := by linarith [mul_le_mul_of_nonneg_right (hθ_lo 0) hα.le]
  have hρ1 : ρ < 1 := by linarith [mul_pos hθ_min hα]
  have hbound : ∀ k, ‖pbimRegSeq C M A b idx α θ x₀ k - xStar‖ ≤ ρ ^ k * ‖x₀ - xStar‖ := by
    intro k
    induction k with
    | zero => simp [pbimRegSeq_zero]
    | succ k ih =>
      obtain ⟨_, hlip⟩ := lipschitzWith_pbimRegStep
        C hC_ne hC_closed hC_conv M A hM b idx hα.le θ k (hθ0 k) (hθ_hi k)
      have hstep : ‖pbimRegSeq C M A b idx α θ x₀ (k + 1) - xStar‖ ≤
          (1 - θ k * α) * ‖pbimRegSeq C M A b idx α θ x₀ k - xStar‖ := by
        rw [pbimRegSeq_succ]
        conv_lhs => rw [← hxStar k]
        have hdist := hlip.dist_le_mul (pbimRegSeq C M A b idx α θ x₀ k) xStar
        rw [dist_eq_norm, dist_eq_norm] at hdist
        exact hdist
      have hle_ρ : 1 - θ k * α ≤ ρ := by linarith [mul_le_mul_of_nonneg_right (hθ_lo k) hα.le]
      exact hstep.trans ((mul_le_mul_of_nonneg_right hle_ρ (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left ih hρ0).trans_eq (by ring)))
  refine ⟨hρ0, hρ1, hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ‖x₀ - xStar‖

/-- Specialization of Theorem 3 when `θBar = θ` (`γ_{k-1} = 0`, `UpperNew` at
`Final-black.tex:1138-1144`). -/
theorem noiseError_upperBound_eq_theta {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) (θ θBar : ℕ → ℝ)
    (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀) {k : ℕ} (hk : 1 ≤ k)
    (hθ_eq : ∀ j < k, θBar j = θ j)
    (hθ : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α)) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      (1 / sigmaMin M A) * ((etaMax θ (k - 1) * deltaHat M A deltaB) / etaMin θ (k - 1)) *
        psiFn k (sigmaMin M A) (etaMin θ (k - 1)) := by
  have hgamma : gammaMax θBar θ (k - 1) = 0 := by
    rw [gammaMax_def]
    refine le_antisymm (Finset.sup'_le Finset.nonempty_range_add_one _ fun j hj ↦ ?_) ?_
    · rw [hθ_eq j (by rw [Finset.mem_range] at hj; omega), sub_self, abs_zero]
    · exact (abs_nonneg _).trans (Finset.le_sup' (fun s ↦ |θBar s - θ s|)
        (Finset.mem_range.mpr (Nat.zero_lt_succ (k - 1))))
  have hmain := noiseError_upperBound_repaired C hC_ne hC_closed hC_conv M A hMA
    b bBar deltaB hb idx α hα θ θBar x₀ xBar₀ hx0 hk hθ
  rwa [hgamma, zero_mul, zero_add] at hmain

/-- Fundamental bound `(1 - (1 - x^2)^k) / x ≤ √k` for `x ∈ (0, 1]` (`Final-black.tex:1149`). -/
theorem div_one_sub_sq_pow_le_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - (1 - x ^ 2) ^ k) / x ≤ Real.sqrt k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
    have hx2_nn : 0 ≤ 1 - x ^ 2 := by linarith
    by_cases hk_le : (k : ℝ) * x ^ 2 ≤ 1
    · have hbern : 1 - (k : ℝ) * x ^ 2 ≤ (1 - x ^ 2) ^ k := by
        simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -(x ^ 2)) k
      have hdiv : (1 - (1 - x ^ 2) ^ k) / x ≤ (k : ℝ) * x := by rw [div_le_iff₀ hx0]; nlinarith
      have hsq : ((k : ℝ) * x) ^ 2 ≤ (Real.sqrt k) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg k)]
        nlinarith [mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg k)]
      exact hdiv.trans ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg k)).mp hsq)
    · push Not at hk_le
      have hdiv : (1 - (1 - x ^ 2) ^ k) / x ≤ 1 / x :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hx2_nn k]) hx0.le
      have hsq : (1 / x) ^ 2 ≤ (Real.sqrt k) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg k), div_pow, one_pow, div_le_iff₀ (sq_pos_of_pos hx0)]
        nlinarith
      exact hdiv.trans ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg k)).mp hsq)

/-- Repaired `Ψ^k(σ, y) ≤ √y √k` under `σ ≤ 1 / √y` (`Final-black.tex:1152-1155`). -/
theorem psiFn_le_sqrt_mul_sqrt_nat {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y)
    (hle : σ ≤ 1 / Real.sqrt y) (k : ℕ) : psiFn k σ y ≤ Real.sqrt y * Real.sqrt k := by
  have hx0 : 0 < Real.sqrt y * σ := mul_pos (Real.sqrt_pos.mpr hy) hσ
  have hx1 : Real.sqrt y * σ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg y)
    rwa [mul_one_div_cancel (Real.sqrt_pos.mpr hy).ne'] at hm
  rw [show psiFn k σ y =
      Real.sqrt y * ((1 - (1 - (Real.sqrt y * σ) ^ 2) ^ k) / (Real.sqrt y * σ)) by
    rw [psiFn_def, mul_pow, Real.sq_sqrt hy.le]; field_simp [hσ.ne', (Real.sqrt_pos.mpr hy).ne']]
  exact mul_le_mul_of_nonneg_left (div_one_sub_sq_pow_le_sqrt hx0 hx1 k) (Real.sqrt_nonneg y)

private lemma sigmaMin_le_inv_sqrt_of_step {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ}
    {A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ} (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (idx : ℕ → Fin p) {α η : ℝ} (hα : α = sigmaMin M A ^ 2) {j : ℕ} (hη_pos : 0 < η)
    (hθj : η ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α)) :
    sigmaMin M A ≤ 1 / Real.sqrt η := by
  have hσ_pos : 0 < sigmaMin M A := sigmaMin_pos hMA
  have hσ_le_aHat : sigmaMin M A ≤ Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) :=
    (show sigmaMin M A ≤ Matrix.minPosSingularValue (CFC.sqrt (M (idx j)) * A (idx j)) by
      rw [sigmaMin_def]; exact Finset.inf'_le _ (Finset.mem_univ (idx j))).trans
      (by rw [Matrix.spectralNorm_eq_l2OpNorm]; exact Matrix.minPosSingularValue_le_opNorm _)
  have hθ_le : η ≤ 2 / (3 * sigmaMin M A ^ 2) := by
    rw [hα] at hθj
    refine hθj.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    nlinarith [pow_le_pow_left₀ hσ_pos.le hσ_le_aHat 2]
  have hη_sq : η * sigmaMin M A ^ 2 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hθ_le (sq_nonneg (sigmaMin M A))
    rw [show 2 / (3 * sigmaMin M A ^ 2) * sigmaMin M A ^ 2 = 2 / 3 by
      field_simp [hσ_pos.ne']] at hm
    linarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hη_pos)]
  exact (sq_le_sq₀ (by positivity) zero_le_one).mp (by
    rw [mul_pow, Real.sq_sqrt hη_pos.le, one_pow]; linarith)

/-- Repaired `O(√k)` noise-error bound (`UpperNew`, `Final-black.tex:1155-1159`). -/
theorem noiseError_upperNew_repaired {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) (θ θBar : ℕ → ℝ)
    (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀) {k : ℕ} (hk : 1 ≤ k)
    (hθ_eq : ∀ j < k, θBar j = θ j)
    (hθ : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α)) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      ((etaMax θ (k - 1) * deltaHat M A deltaB) /
        (Real.sqrt (etaMin θ (k - 1)) * sigmaMin M A)) * Real.sqrt k := by
  have hσ_pos : 0 < sigmaMin M A := sigmaMin_pos hMA
  have hη_pos : 0 < etaMin θ (k - 1) := etaMin_pos_of_pos hk fun j hj ↦ (hθ j hj).1
  have hη_le0 : etaMin θ (k - 1) ≤ θ 0 := by
    rw [etaMin_def]; exact Finset.inf'_le θ (Finset.mem_range.mpr (by omega))
  have hσ_le : sigmaMin M A ≤ 1 / Real.sqrt (etaMin θ (k - 1)) :=
    sigmaMin_le_inv_sqrt_of_step hMA idx hα hη_pos (hη_le0.trans (hθ 0 hk).2)
  have hbase := noiseError_upperBound_eq_theta C hC_ne hC_closed hC_conv M A hMA
    b bBar deltaB hb idx α hα θ θBar x₀ xBar₀ hx0 hk hθ_eq hθ
  have hpsi := psiFn_le_sqrt_mul_sqrt_nat hσ_pos hη_pos hσ_le k
  have hdelta_nn := deltaHat_nonneg M A deltaB
  have hetaMax_nn := etaMax_nonneg_of_pos hk fun j hj ↦ (hθ j hj).1
  have hcoef_nn : 0 ≤ (1 / sigmaMin M A) *
      ((etaMax θ (k - 1) * deltaHat M A deltaB) / etaMin θ (k - 1)) := by positivity
  refine hbase.trans ((mul_le_mul_of_nonneg_left hpsi hcoef_nn).trans_eq ?_)
  field_simp [hσ_pos.ne', hη_pos.ne', (Real.sqrt_pos.mpr hη_pos).ne']
  rw [Real.sq_sqrt hη_pos.le]

/-- Counterexample to the literal `UpperNew` condition `σ ≤ 1 / η` at `Final-black.tex:1155`:
taking `η = 1 / 2`, `σ = 3 / 2`, `k = 1`, we have `σ ≤ 1 / η` yet
`Ψ^1(σ, η) = 3 / 4 > 1 / √2 = √η √1`. -/
theorem exists_upperNew_literal_counterexample :
    ∃ (k : ℕ) (σ η : ℝ), 1 ≤ k ∧ 0 < σ ∧ 0 < η ∧ σ ≤ 1 / η ∧
      Real.sqrt η * Real.sqrt k < psiFn k σ η := by
  refine ⟨1, 3 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [psiFn_def, show (1 - (1 - (1 / 2 : ℝ) * (3 / 2) ^ 2) ^ 1) / (3 / 2) = 3 / 4 by norm_num,
    Nat.cast_one, Real.sqrt_one, mul_one]
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

end Theorem3AndRemarks

/-! ### Part 3: Elfving Polynomial `g_{k-1}`, Root `ζ_k`, and `max:Psi` -/

section ElfvingPolynomial

/-- Algebraic identity `(1 - y) g_{k-1}(y) = 2 k y^{k-1} - (2 k - 1) y^k - 1` for `k ≥ 1`. -/
theorem one_sub_mul_elfvingPoly {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    (1 - y) * elfvingPoly k y = 2 * (k : ℝ) * y ^ (k - 1) - (2 * (k : ℝ) - 1) * y ^ k - 1 := by
  rw [elfvingPoly_def, mul_sub]
  have hgeom : (1 - y) * ∑ j ∈ Finset.range (k - 1), y ^ j = 1 - y ^ (k - 1) := by
    linarith [mul_geom_sum y (k - 1)]
  rw [hgeom, show y ^ k = y ^ (k - 1) * y by rw [← pow_succ, Nat.sub_add_cancel hk]]; ring

private noncomputable def elfvingAux (k : ℕ) (y : ℝ) : ℝ :=
  (2 * (k : ℝ) - 1) - ∑ j ∈ Finset.range (k - 1), (y⁻¹) ^ (j + 1)

private lemma elfvingPoly_eq_pow_mul_elfvingAux {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ≠ 0) :
    elfvingPoly k y = y ^ (k - 1) * elfvingAux k y := by
  rw [elfvingPoly_def, elfvingAux, mul_sub, mul_comm (2 * (k : ℝ) - 1)]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j ↦ y ^ j) (k - 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have hk_eq : k - 1 = (k - 1 - 1 - j) + (j + 1) := by omega
  conv_rhs => rw [hk_eq, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]

private lemma strictMonoOn_elfvingAux {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (elfvingAux k) (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [elfvingAux, elfvingAux]
  exact sub_lt_sub_left (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun j _ ↦ pow_lt_pow_left₀ ((inv_lt_inv₀ hb ha).mpr hab) (inv_nonneg.mpr hb.le)
      (Nat.succ_ne_zero j)) _

private lemma elfvingPoly_one_pos {k : ℕ} (hk : 2 ≤ k) : 0 < elfvingPoly k 1 := by
  rw [elfvingPoly_def]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith

private lemma elfvingPoly_inv_two_mul_neg {k : ℕ} (hk : 2 ≤ k) :
    elfvingPoly k (1 / (2 * (k : ℝ))) < 0 := by
  set y : ℝ := 1 / (2 * (k : ℝ))
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsum : 1 ≤ ∑ j ∈ Finset.range (k - 1), y ^ j := by
    simpa only [pow_zero] using Finset.single_le_sum (f := fun j ↦ y ^ j)
      (fun j _ ↦ pow_nonneg hy0.le j) (Finset.mem_range.mpr (by omega : 0 < k - 1))
  have hpow : y ^ (k - 1) ≤ y := by
    simpa only [pow_one] using pow_le_pow_of_le_one hy0.le hy1.le (by omega : 1 ≤ k - 1)
  have h1 := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 2 * (k : ℝ) - 1)
  have h2 : (2 * (k : ℝ) - 1) * y = 1 - y := by
    simp only [y]; field_simp [show (k : ℝ) ≠ 0 by linarith]
  rw [elfvingPoly_def]; linarith

private lemma continuous_elfvingPoly (k : ℕ) : Continuous (elfvingPoly k) := by
  have hfun : elfvingPoly k =
      fun y ↦ (2 * (k : ℝ) - 1) * y ^ (k - 1) - ∑ j ∈ Finset.range (k - 1), y ^ j :=
    funext (elfvingPoly_def k)
  rw [hfun]; fun_prop

/-- For `k ≥ 2`, `elfvingPoly k` (`g_{k-1}`) has a unique root in `(0, 1)`. -/
theorem existsUnique_elfvingZeta {k : ℕ} (hk : 2 ≤ k) :
    ∃! y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ elfvingPoly k y = 0 := by
  set y₀ : ℝ := 1 / (2 * (k : ℝ))
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hy₀_pos : 0 < y₀ := by positivity
  have hy₀_lt1 : y₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ := intermediate_value_Ioo hy₀_lt1.le
    (continuous_elfvingPoly k).continuousOn
    ⟨elfvingPoly_inv_two_mul_neg hk, elfvingPoly_one_pos hk⟩
  refine ⟨ζ, ⟨⟨hy₀_pos.trans hζ_mem.1, hζ_mem.2⟩, hζ_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have haux : ∀ z, 0 < z → elfvingPoly k z = 0 → elfvingAux k z = 0 := fun z hz0 hze ↦ by
    have h := elfvingPoly_eq_pow_mul_elfvingAux (le_trans one_le_two hk) hz0.ne'
    rw [hze] at h; exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hz0.ne')
  exact (strictMonoOn_elfvingAux hk).injOn hy_mem.1 (hy₀_pos.trans hζ_mem.1)
    ((haux y hy_mem.1 hy_eq).trans (haux ζ (hy₀_pos.trans hζ_mem.1) hζ_eq).symm)

/-- For `k ≥ 2`, `elfvingZeta k ∈ (0, 1)`. -/
theorem elfvingZeta_mem_Ioo {k : ℕ} (hk : 2 ≤ k) : elfvingZeta k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [elfvingZeta_def]; exact (Classical.epsilon_spec (existsUnique_elfvingZeta hk).exists).1

/-- For `k ≥ 2`, `elfvingPoly k (elfvingZeta k) = 0`. -/
theorem elfvingPoly_elfvingZeta {k : ℕ} (hk : 2 ≤ k) : elfvingPoly k (elfvingZeta k) = 0 := by
  rw [elfvingZeta_def]; exact (Classical.epsilon_spec (existsUnique_elfvingZeta hk).exists).2

private lemma elfvingAux_elfvingZeta {k : ℕ} (hk : 2 ≤ k) : elfvingAux k (elfvingZeta k) = 0 := by
  have hζ_pos : 0 < elfvingZeta k := (elfvingZeta_mem_Ioo hk).1
  have h := elfvingPoly_eq_pow_mul_elfvingAux (le_trans one_le_two hk) hζ_pos.ne'
  rw [elfvingPoly_elfvingZeta hk] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hζ_pos.ne')

/-- For `k ≥ 2` and `0 < y`, `elfvingPoly k y < 0 ↔ y < elfvingZeta k`. -/
theorem elfvingPoly_lt_zero_iff {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    elfvingPoly k y < 0 ↔ y < elfvingZeta k := by
  rw [elfvingPoly_eq_pow_mul_elfvingAux (le_trans one_le_two hk) hy.ne',
    mul_neg_iff, or_iff_left (not_and_of_not_left _ (not_lt.mpr (pow_nonneg hy.le _))),
    and_iff_right (pow_pos hy _)]
  conv_lhs => rw [← elfvingAux_elfvingZeta hk]
  exact (strictMonoOn_elfvingAux hk).lt_iff_lt hy (elfvingZeta_mem_Ioo hk).1

/-- For `k ≥ 2` and `0 < y`, `0 < elfvingPoly k y ↔ elfvingZeta k < y`. -/
theorem elfvingPoly_pos_iff {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    0 < elfvingPoly k y ↔ elfvingZeta k < y := by
  rw [elfvingPoly_eq_pow_mul_elfvingAux (le_trans one_le_two hk) hy.ne',
    mul_pos_iff, or_iff_left (not_and_of_not_left _ (not_lt.mpr (pow_nonneg hy.le _))),
    and_iff_right (pow_pos hy _)]
  conv_lhs => rw [← elfvingAux_elfvingZeta hk]
  exact (strictMonoOn_elfvingAux hk).lt_iff_lt (elfvingZeta_mem_Ioo hk).1 hy

/-- For `k ≥ 2` and `0 < y`, `elfvingPoly k y = 0 ↔ y = elfvingZeta k`. -/
theorem elfvingPoly_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    elfvingPoly k y = 0 ↔ y = elfvingZeta k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ elfvingPoly_elfvingZeta hk⟩
  rcases lt_trichotomy y (elfvingZeta k) with hlt | heq | hgt
  · exact False.elim (((elfvingPoly_lt_zero_iff hk hy).mpr hlt).ne h)
  · exact heq
  · exact False.elim (((elfvingPoly_pos_iff hk hy).mpr hgt).ne' h)

/-- Bernoulli upper bound `ζ_k < 2 k / (2 k + 1)` for `k ≥ 2`. -/
theorem elfvingZeta_lt_bound {k : ℕ} (hk : 2 ≤ k) :
    elfvingZeta k < 2 * (k : ℝ) / (2 * (k : ℝ) + 1) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set y : ℝ := 2 * (k : ℝ) / (2 * (k : ℝ) + 1)
  have hden : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hy_pos : 0 < y := by positivity
  have h1y : 1 - y = 1 / (2 * (k : ℝ) + 1) := by dsimp [y]; field_simp [hden.ne']; ring
  rw [← elfvingPoly_pos_iff hk hy_pos]
  have hmul : 0 < (1 - y) * elfvingPoly k y := by
    rw [one_sub_mul_elfvingPoly (le_trans one_le_two hk)]
    have hbern : ((k : ℝ) + 2) / (2 * (k : ℝ) + 1) ≤ y ^ (k - 1) := by
      have hb := one_add_mul_le_pow (by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hden]; linarith :
        -2 ≤ -1 / (2 * (k : ℝ) + 1)) (k - 1)
      rw [show 1 + -1 / (2 * (k : ℝ) + 1) = y by dsimp [y]; field_simp [hden.ne']; ring] at hb
      refine le_trans ?_ hb
      rw [Nat.cast_sub (le_trans one_le_two hk), Nat.cast_one]
      have hd : ((k : ℝ) + 2) / (2 * (k : ℝ) + 1) =
          1 + (k - 1 : ℝ) * (-1 / (2 * (k : ℝ) + 1)) := by field_simp [hden.ne']; ring
      linarith
    have h1k : 2 * (k : ℝ) - (2 * (k : ℝ) - 1) * y = 4 * (k : ℝ) / (2 * (k : ℝ) + 1) := by
      dsimp [y]; field_simp [hden.ne']; ring
    have hlin : 2 * (k : ℝ) * y ^ (k - 1) - (2 * (k : ℝ) - 1) * y ^ k =
        y ^ (k - 1) * (4 * (k : ℝ) / (2 * (k : ℝ) + 1)) := by
      have hpk : y ^ k = y ^ (k - 1) * y := by
        rw [← pow_succ, Nat.sub_add_cancel (le_trans one_le_two hk)]
      rw [hpk, ← h1k]; ring
    have hprod : 1 < (((k : ℝ) + 2) / (2 * (k : ℝ) + 1)) * (4 * (k : ℝ) / (2 * (k : ℝ) + 1)) := by
      rw [div_mul_div_comm, ← pow_two, one_lt_div (pow_pos hden 2)]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hbern (by positivity : 0 ≤ 4 * (k : ℝ) / (2 * k + 1))]
  exact (mul_pos_iff.mp hmul).elim (fun h ↦ h.2) fun h ↦ by
    exfalso; linarith [show 0 < 1 - y by rw [h1y]; positivity]

private lemma elfvingPoly_succ {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    elfvingPoly (k + 1) y = y * elfvingPoly k y + 2 * y ^ k - 1 := by
  rw [elfvingPoly_def, elfvingPoly_def, Nat.add_sub_cancel]
  have hsum : ∑ j ∈ Finset.range k, y ^ j = 1 + y * ∑ j ∈ Finset.range (k - 1), y ^ j := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Finset.sum_range_succ']
    rw [pow_zero, Finset.mul_sum, add_comm]; simp only [pow_succ']
  rw [hsum, show y ^ k = y ^ (k - 1) * y by rw [← pow_succ, Nat.sub_add_cancel hk]]
  push_cast; ring

private lemma elfvingZeta_pow_lt_half {k : ℕ} (hk : 2 ≤ k) : elfvingZeta k ^ k < 1 / 2 := by
  set ζ := elfvingZeta k
  have hζ0 : 0 < ζ := (elfvingZeta_mem_Ioo hk).1
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ k := le_trans one_le_two hk
  have hpow_split : ζ ^ k = ζ ^ (k - 1) * ζ := by rw [← pow_succ, Nat.sub_add_cancel h1]
  have hid : (2 * (k : ℝ) - (2 * (k : ℝ) - 1) * ζ) * ζ ^ (k - 1) = 1 := by
    have h := one_sub_mul_elfvingPoly h1 ζ
    rw [elfvingPoly_elfvingZeta hk, mul_zero, hpow_split] at h; linarith
  have hinv : 2 * (k : ℝ) + 1 < 2 * (k : ℝ) / ζ := by
    rw [lt_div_iff₀ hζ0]
    have hm := mul_lt_mul_of_pos_right (elfvingZeta_lt_bound hk)
      (by linarith : 0 < 2 * (k : ℝ) + 1)
    rwa [div_mul_cancel₀ _ (by linarith), mul_comm] at hm
  have hpow : ζ ^ k * (2 * (k : ℝ) / ζ - (2 * (k : ℝ) - 1)) = 1 := by
    have hmul_div : ζ ^ k * (2 * (k : ℝ) / ζ) = 2 * (k : ℝ) * ζ ^ (k - 1) := by
      rw [hpow_split]; field_simp [hζ0.ne']
    rw [mul_sub, hmul_div, hpow_split]; linarith [hid]
  have hlt2 : (2 : ℝ) < 2 * (k : ℝ) / ζ - (2 * (k : ℝ) - 1) := by linarith
  linarith [mul_lt_mul_of_pos_left hlt2 (pow_pos hζ0 k)]

/-- Strict monotonicity `ζ_k < ζ_{k+1}` on `Set.Ici 2` (`Final-black.tex:1173`). -/
theorem elfvingZeta_strictMono : StrictMonoOn elfvingZeta (Set.Ici 2) := by
  have hstep : ∀ k : ℕ, 2 ≤ k → elfvingZeta k < elfvingZeta (k + 1) := fun k hk ↦ by
    have hζ0 : 0 < elfvingZeta k := (elfvingZeta_mem_Ioo hk).1
    rw [← elfvingPoly_lt_zero_iff (by omega) hζ0, elfvingPoly_succ (le_trans one_le_two hk),
      elfvingPoly_elfvingZeta hk, mul_zero, zero_add]
    linarith [elfvingZeta_pow_lt_half hk]
  intro a ha b hb hab
  induction b, hab using Nat.le_induction with
  | base => exact hstep a ha
  | succ m hm ih =>
    have hm' : 2 ≤ m := ha.trans (Nat.le_of_succ_le hm)
    exact (ih hm').trans (hstep m hm')

/-- Strict monotonicity `ζ_k^k < ζ_{k+1}^{k+1}` for `k ≥ 2` (`Final-black.tex:1173`,
`[elfving2010, Prop 2.4]`). -/
theorem elfvingZeta_pow_strictMono {k : ℕ} (hk : 2 ≤ k) :
    elfvingZeta k ^ k < elfvingZeta (k + 1) ^ (k + 1) := by
  set ζ := elfvingZeta k
  have h1 : 1 ≤ k := le_trans one_le_two hk
  have hζ0 : 0 < ζ := (elfvingZeta_mem_Ioo hk).1
  have hu1 : 1 < ζ⁻¹ := one_lt_inv₀ hζ0 |>.mpr (elfvingZeta_mem_Ioo hk).2
  have hu_eq : ζ⁻¹ ^ k = 2 * (k : ℝ) * ζ⁻¹ - (2 * (k : ℝ) - 1) := by
    have h := one_sub_mul_elfvingPoly h1 ζ
    rw [elfvingPoly_elfvingZeta hk, mul_zero] at h
    have hp1 : ζ⁻¹ ^ k * ζ ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ0.ne', one_pow]
    have hp2 : ζ⁻¹ ^ k * ζ ^ (k - 1) = ζ⁻¹ := by
      have hk_inv : ζ⁻¹ ^ k = ζ⁻¹ * ζ⁻¹ ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      rw [hk_inv, mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0.ne', one_pow, mul_one]
    have hmul : ζ⁻¹ ^ k * (2 * (k : ℝ) * ζ ^ (k - 1) - (2 * (k : ℝ) - 1) * ζ ^ k) = ζ⁻¹ ^ k := by
      rw [show 2 * (k : ℝ) * ζ ^ (k - 1) - (2 * (k : ℝ) - 1) * ζ ^ k = 1 by linarith, mul_one]
    linear_combination -hmul + 2 * (k : ℝ) * hp2 - (2 * (k : ℝ) - 1) * hp1
  set w := ζ⁻¹ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hw1 : 1 < w := Real.one_lt_rpow hu1 (by positivity)
  have hw_pow : w ^ (k + 1) = ζ⁻¹ := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hζ0).le]
    push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  set t := w ^ k
  have ht1 : 1 < t := one_lt_pow₀ hw1 (by omega)
  have ht_pow : t ^ (k + 1) = ζ⁻¹ ^ k := by
    dsimp [t]; rw [← pow_mul, mul_comm k (k + 1), pow_mul, hw_pow]
  have htel : (k : ℝ) * w ^ (k + 1) - ((k : ℝ) + 1) * w ^ k + 1 =
      (w - 1) * ∑ j ∈ Finset.range k, (w ^ k - w ^ j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    have hg : (w - 1) * ∑ j ∈ Finset.range k, w ^ j = w ^ k - 1 := by linarith [geom_sum_mul w k]
    rw [hg, pow_succ]; ring
  have hsum_pos : 0 < ∑ j ∈ Finset.range k, (w ^ k - w ^ j) :=
    Finset.sum_pos (fun j hj ↦ by linarith [pow_lt_pow_right₀ hw1 (Finset.mem_range.mp hj)])
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hft_pos : 0 < t ^ (k + 1) - 2 * ((k + 1 : ℕ) : ℝ) * t + (2 * ((k + 1 : ℕ) : ℝ) - 1) := by
    rw [show t ^ (k + 1) - 2 * ((k + 1 : ℕ) : ℝ) * t + (2 * ((k + 1 : ℕ) : ℝ) - 1) =
        2 * ((k : ℝ) * w ^ (k + 1) - ((k : ℝ) + 1) * w ^ k + 1) by
      rw [ht_pow, hu_eq, hw_pow]; push_cast; ring, htel]
    exact mul_pos two_pos (mul_pos (by linarith) hsum_pos)
  set y := t⁻¹
  have hy0 : 0 < y := inv_pos.mpr (by linarith)
  have hy_lt : y < elfvingZeta (k + 1) := by
    rw [← elfvingPoly_lt_zero_iff (by omega) hy0]
    have hmul : (1 - y) * elfvingPoly (k + 1) y < 0 := by
      rw [one_sub_mul_elfvingPoly (by omega), Nat.add_sub_cancel]
      have hty : y * t = 1 := inv_mul_cancel₀ (by linarith)
      have hyk1 : y ^ (k + 1) * t ^ (k + 1) = 1 := by rw [← mul_pow, hty, one_pow]
      have hyk2 : y ^ (k + 1) * t = y ^ k := by rw [pow_succ y k, mul_assoc, hty, mul_one]
      rw [show 2 * ((k + 1 : ℕ) : ℝ) * y ^ k - (2 * ((k + 1 : ℕ) : ℝ) - 1) * y ^ (k + 1) - 1 =
          -(y ^ (k + 1) *
            (t ^ (k + 1) - 2 * ((k + 1 : ℕ) : ℝ) * t + (2 * ((k + 1 : ℕ) : ℝ) - 1))) by
        linear_combination 2 * ((k + 1 : ℕ) : ℝ) * hyk2.symm - hyk1.symm]
      exact neg_lt_zero.mpr (mul_pos (pow_pos hy0 (k + 1)) hft_pos)
    exact (mul_neg_iff.mp hmul).elim (fun h ↦ h.2) fun h ↦ by
      exfalso; linarith [inv_lt_one_of_one_lt₀ ht1]
  have hy_pow : y ^ (k + 1) = ζ ^ k := by dsimp [y]; rw [inv_pow, ht_pow, inv_pow, inv_inv]
  rw [← hy_pow]; exact pow_lt_pow_left₀ hy_lt hy0.le (by omega)

/-- Limit `lim_{k → ∞} ζ_k = 1` (`Final-black.tex:1174`). -/
theorem tendsto_elfvingZeta_one : Tendsto elfvingZeta atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set y : ℝ := 1 - min ε 1 / 2
  have hy0 : 0 < y := by dsimp [y]; linarith [min_le_right ε 1]
  have hy1 : y < 1 := by dsimp [y]; linarith [lt_min hε one_pos]
  have hy_eps : 1 - ε < y := by dsimp [y]; linarith [min_le_left ε 1, lt_min hε one_pos]
  have hlim2 : Tendsto (fun k : ℕ ↦ (2 / y) * ((k : ℝ) * y ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one hy0.le hy1).const_mul (2 / y)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim2) 1 one_pos
  refine ⟨max N 2, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_right N 2).trans hk
  have hbound : (2 / y) * ((k : ℝ) * y ^ k) < 1 := by
    have hd := hN k ((le_max_left N 2).trans hk)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hmul : (1 - y) * elfvingPoly k y < 0 := by
    rw [one_sub_mul_elfvingPoly (le_trans one_le_two hk2)]
    have hpow : 2 * (k : ℝ) * y ^ (k - 1) = (2 / y) * ((k : ℝ) * y ^ k) := by
      have hpk : y ^ k = y ^ (k - 1) * y := by
        rw [← pow_succ, Nat.sub_add_cancel (le_trans one_le_two hk2)]
      rw [hpk]; field_simp [hy0.ne']
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith [mul_nonneg (by linarith : 0 ≤ 2 * (k : ℝ) - 1) (pow_nonneg hy0.le k)]
  have hpoly_neg : elfvingPoly k y < 0 :=
    (mul_neg_iff.mp hmul).elim (fun h ↦ h.2) fun h ↦ by exfalso; linarith
  have hy_lt : y < elfvingZeta k := (elfvingPoly_lt_zero_iff hk2 hy0).mp hpoly_neg
  have hζ1 : elfvingZeta k < 1 := (elfvingZeta_mem_Ioo hk2).2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_elfvingAuxPhi {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ (1 - (1 - t) ^ k) / Real.sqrt t)
      (elfvingPoly k (1 - z) / (2 * Real.sqrt z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ k) ((k : ℝ) * (1 - z) ^ (k - 1)) z :=
    ((h1.pow k).const_sub 1).congr_deriv (by ring)
  refine (hnum.fun_div (Real.hasDerivAt_sqrt hz.ne') (Real.sqrt_pos.mpr hz).ne').congr_deriv ?_
  have hz_geom : z * ∑ j ∈ Finset.range k, (1 - z) ^ j = 1 - (1 - z) ^ k := by
    have h := mul_geom_sum (1 - z) k; linarith [show (1 - (1 - z)) = z by ring]
  have hsplit : ∑ j ∈ Finset.range k, (1 - z) ^ j =
      (1 - z) ^ (k - 1) + ∑ j ∈ Finset.range (k - 1), (1 - z) ^ j := by
    conv_lhs => rw [← Nat.sub_add_cancel (le_trans one_le_two hk), Finset.sum_range_succ]
    ring
  have hnum_eq : 2 * (k : ℝ) * z * (1 - z) ^ (k - 1) - (1 - (1 - z) ^ k) =
      z * elfvingPoly k (1 - z) := by rw [← hz_geom, hsplit, elfvingPoly_def]; ring
  have hsqrt_sq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz.le
  have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  calc
    (↑k * (1 - z) ^ (k - 1) * Real.sqrt z - (1 - (1 - z) ^ k) * (1 / (2 * Real.sqrt z))) /
        Real.sqrt z ^ 2
        = (2 * (k : ℝ) * (Real.sqrt z * Real.sqrt z) * (1 - z) ^ (k - 1) - (1 - (1 - z) ^ k)) /
            (2 * Real.sqrt z ^ 2 * Real.sqrt z) := by field_simp [hsqrt_ne]
    _ = (z * elfvingPoly k (1 - z)) / (2 * z * Real.sqrt z) := by
      rw [hsqrt_sq, hnum_eq, pow_two, hsqrt_sq, mul_assoc]
    _ = elfvingPoly k (1 - z) / (2 * Real.sqrt z) := by field_simp [hz.ne', hsqrt_ne]

/-- **Sharp Elfving maximum (`max:Psi`, `Final-black.tex:1195-1199`)**: for `k ≥ 2`, `0 < θ`,
and `0 < σ ≤ 1 / √θ`, `Ψ^k(σ, θ) ≤ √θ (1 - ζ_k^k) / √(1 - ζ_k)`. -/
theorem psiFn_le_elfving_max {k : ℕ} (hk : 2 ≤ k) {θ σ : ℝ} (hθ : 0 < θ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / Real.sqrt θ) :
    psiFn k σ θ ≤ Real.sqrt θ * (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k) := by
  set φ : ℝ → ℝ := fun z ↦ (1 - (1 - z) ^ k) / Real.sqrt z
  set z : ℝ := θ * σ ^ 2
  set z₀ : ℝ := 1 - elfvingZeta k
  have hζ_mem := elfvingZeta_mem_Ioo hk
  have hz0_pos : 0 < z₀ := by dsimp [z₀]; linarith [hζ_mem.2]
  have hz0_lt1 : z₀ < 1 := by dsimp [z₀]; linarith [hζ_mem.1]
  have hz_pos : 0 < z := mul_pos hθ (sq_pos_of_pos hσ0)
  have hz_le1 : z ≤ 1 := by
    have h1 := pow_le_pow_left₀ hσ0.le hσ1 2
    rw [div_pow, one_pow, Real.sq_sqrt hθ.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hθ.le
    rwa [mul_one_div_cancel hθ.ne'] at hmul
  have hcont : ContinuousOn φ (Set.Ioi 0) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).pow k)).continuousOn.div
      Real.continuous_sqrt.continuousOn fun u hu ↦ (Real.sqrt_pos.mpr hu).ne'
  have hphi_le : φ z ≤ φ z₀ := by
    rcases le_or_gt z z₀ with hzz0 | hz0z
    · exact monotoneOn_of_deriv_nonneg (convex_Icc z z₀)
        (hcont.mono fun t ht ↦ hz_pos.trans_le ht.1)
        (fun t ht ↦ by
          have hti : t ∈ Set.Ioo z z₀ := by rwa [interior_Icc] at ht
          exact (hasDerivAt_elfvingAuxPhi hk
            (hz_pos.trans hti.1)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have hti : t ∈ Set.Ioo z z₀ := by rwa [interior_Icc] at ht
          have hpoly : 0 < elfvingPoly k (1 - t) :=
            (elfvingPoly_pos_iff hk (by linarith [hti.2, hz0_lt1])).mpr (by linarith [hti.2])
          rw [(hasDerivAt_elfvingAuxPhi hk (hz_pos.trans hti.1)).deriv]
          exact div_nonneg hpoly.le (by positivity))
        (Set.left_mem_Icc.mpr hzz0) (Set.right_mem_Icc.mpr hzz0) hzz0
    · exact antitoneOn_of_deriv_nonpos (convex_Icc z₀ z)
        (hcont.mono fun t ht ↦ hz0_pos.trans_le ht.1)
        (fun t ht ↦ by
          have hti : t ∈ Set.Ioo z₀ z := by rwa [interior_Icc] at ht
          exact (hasDerivAt_elfvingAuxPhi hk
            (hz0_pos.trans hti.1)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have hti : t ∈ Set.Ioo z₀ z := by rwa [interior_Icc] at ht
          have hpoly : elfvingPoly k (1 - t) < 0 :=
            (elfvingPoly_lt_zero_iff hk (by linarith [hti.2, hz_le1])).mpr (by linarith [hti.1])
          rw [(hasDerivAt_elfvingAuxPhi hk (hz0_pos.trans hti.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg hpoly.le (by positivity))
        (Set.left_mem_Icc.mpr hz0z.le) (Set.right_mem_Icc.mpr hz0z.le) hz0z.le
  have hpsi : psiFn k σ θ = Real.sqrt θ * φ z := by
    have hsqrt_z : Real.sqrt z = Real.sqrt θ * σ := by
      rw [show z = θ * σ ^ 2 from rfl, Real.sqrt_mul hθ.le, Real.sqrt_sq hσ0.le]
    rw [psiFn_def]; simp only [φ, z, hsqrt_z]; field_simp [hσ0.ne', (Real.sqrt_pos.mpr hθ).ne']
  have hφ0 : Real.sqrt θ * φ z₀ =
      Real.sqrt θ * (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k) := by
    simp only [φ, z₀, sub_sub_cancel]; ring
  rw [hpsi, ← hφ0]; exact mul_le_mul_of_nonneg_left hphi_le (Real.sqrt_nonneg θ)

/-- Attainment of the sharp Elfving maximum in `psiFn_le_elfving_max` at
`σ = √((1 - ζ_k) / θ)` (`Final-black.tex:1195-1199`). -/
theorem exists_psiFn_eq_elfving_max {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    ∃ σ ∈ Set.Ioc (0 : ℝ) (1 / Real.sqrt θ),
      psiFn k σ θ = Real.sqrt θ * (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k) := by
  have hζ_mem := elfvingZeta_mem_Ioo hk
  have h1ζ_pos : 0 < 1 - elfvingZeta k := by linarith [hζ_mem.2]
  have h1ζ_lt1 : 1 - elfvingZeta k < 1 := by linarith [hζ_mem.1]
  set σ : ℝ := Real.sqrt ((1 - elfvingZeta k) / θ)
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (div_pos h1ζ_pos hθ)
  have hσ_sq : σ ^ 2 = (1 - elfvingZeta k) / θ := Real.sq_sqrt (div_pos h1ζ_pos hθ).le
  have hσ1 : σ ≤ 1 / Real.sqrt θ := (sq_le_sq₀ hσ0.le (by positivity)).mp (by
    rw [hσ_sq, div_pow, one_pow, Real.sq_sqrt hθ.le]
    exact div_le_div_of_nonneg_right h1ζ_lt1.le hθ.le)
  refine ⟨σ, ⟨hσ0, hσ1⟩, ?_⟩
  rw [psiFn_def, show θ * σ ^ 2 = 1 - elfvingZeta k by rw [hσ_sq, mul_div_cancel₀ _ hθ.ne'],
    sub_sub_cancel, show σ = Real.sqrt (1 - elfvingZeta k) / Real.sqrt θ from by
      simp only [σ, Real.sqrt_div h1ζ_pos.le]]
  field_simp [(Real.sqrt_pos.mpr hθ).ne', (Real.sqrt_pos.mpr h1ζ_pos).ne']

end ElfvingPolynomial

/-! ### Part 4: Theorem 4 (`thm:dec:relax`) and Literal Counterexamples -/

section Theorem4DecreasingRelax

/-- **Repaired Theorem 4 (`thm:dec:relax`, `Final-black.tex:1175-1188`)**:
for `k ≥ 2`, decreasing `θ`, `x₀ = xBar₀`, `α = σ̲^2`, `A_t ≠ 0`, `M_t.PosDef`,
`0 < θ_j ≤ 2 / (‖M_{idx j}^{1/2} A_{idx j}‖^2 + 2 α)`, and `θ_{k-1} ≤ θBar_j ≤ θ_0`
for all `j < k`, the noise error satisfies the Elfving upper bound. -/
theorem noiseError_decreasingRelax_repaired {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) (θ θBar : ℕ → ℝ)
    (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀) {k : ℕ} (hk : 2 ≤ k)
    (hθ_anti : Antitone θ)
    (hθ : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α))
    (hθBar : ∀ j < k, θ (k - 1) ≤ θBar j ∧ θBar j ≤ θ 0) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      (1 / sigmaMin M A) *
        (((θ 0 - θ (k - 1)) *
            uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
          θ 0 * deltaHat M A deltaB) / Real.sqrt (θ (k - 1))) *
        ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) := by
  have hσ_pos : 0 < sigmaMin M A := sigmaMin_pos hMA
  have hetaMin : etaMin θ (k - 1) = θ (k - 1) := by
    rw [etaMin_def]
    exact le_antisymm (Finset.inf'_le θ (Finset.mem_range.mpr (by omega)))
      (Finset.le_inf' _ _ fun j hj ↦ hθ_anti (by rw [Finset.mem_range] at hj; omega))
  have hetaMax : etaMax θ (k - 1) = θ 0 := by
    rw [etaMax_def]
    exact le_antisymm (Finset.sup'_le Finset.nonempty_range_add_one _ fun j _ ↦
      hθ_anti (Nat.zero_le j)) (Finset.le_sup' θ (Finset.mem_range.mpr (by omega)))
  have hgamma : gammaMax θBar θ (k - 1) ≤ θ 0 - θ (k - 1) := by
    rw [gammaMax_def]
    refine Finset.sup'_le Finset.nonempty_range_add_one _ fun j hj ↦ ?_
    have hj_lt : j < k := by rw [Finset.mem_range] at hj; omega
    rw [abs_le]
    exact ⟨by linarith [(hθBar j hj_lt).1, hθ_anti (Nat.zero_le j)],
      by linarith [(hθBar j hj_lt).2, hθ_anti (by omega : j ≤ k - 1)]⟩
  have hθk_pos : 0 < θ (k - 1) := (hθ (k - 1) (by omega)).1
  have hσ_le : sigmaMin M A ≤ 1 / Real.sqrt (θ (k - 1)) :=
    sigmaMin_le_inv_sqrt_of_step hMA idx hα hθk_pos (hθ (k - 1) (by omega)).2
  have hbase := noiseError_upperBound_repaired C hC_ne hC_closed hC_conv M A hMA
    b bBar deltaB hb idx α hα θ θBar x₀ xBar₀ hx0 (by omega) hθ
  rw [hetaMin, hetaMax] at hbase
  set uM := uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1)
  have hpsi := psiFn_le_elfving_max hk hθk_pos hσ_pos hσ_le
  have hpsi_nn : 0 ≤ psiFn k (sigmaMin M A) (θ (k - 1)) := by
    have hsq := pow_le_pow_left₀ (by positivity)
      ((le_div_iff₀ (Real.sqrt_pos.mpr hθk_pos)).mp hσ_le) 2
    rw [mul_pow, Real.sq_sqrt hθk_pos.le, one_pow] at hsq
    have hpow_le : (1 - θ (k - 1) * sigmaMin M A ^ 2) ^ k ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [mul_pos hθk_pos (sq_pos_of_pos hσ_pos)])
    rw [psiFn_def]; exact div_nonneg (by linarith) hσ_pos.le
  have hu_nn := uHatMax_nonneg M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1)
  have hdelta_nn := deltaHat_nonneg M A deltaB
  have h0le : 0 ≤ θ 0 - θ (k - 1) := by linarith [hθ_anti (Nat.zero_le (k - 1))]
  have hθ0_pos : 0 < θ 0 := (hθ 0 (by omega)).1
  have hcoef_nn : 0 ≤ (1 / sigmaMin M A) *
      (((θ 0 - θ (k - 1)) * uM + θ 0 * deltaHat M A deltaB) / θ (k - 1)) := by positivity
  have hstep1 :
      (1 / sigmaMin M A) * ((gammaMax θBar θ (k - 1) * uM + θ 0 * deltaHat M A deltaB) /
          θ (k - 1)) * psiFn k (sigmaMin M A) (θ (k - 1)) ≤
      (1 / sigmaMin M A) * (((θ 0 - θ (k - 1)) * uM + θ 0 * deltaHat M A deltaB) /
          θ (k - 1)) * psiFn k (sigmaMin M A) (θ (k - 1)) := by gcongr
  refine hbase.trans (hstep1.trans ((mul_le_mul_of_nonneg_left hpsi hcoef_nn).trans_eq ?_))
  field_simp [hσ_pos.ne', hθk_pos.ne', (Real.sqrt_pos.mpr hθk_pos).ne']
  rw [Real.sq_sqrt hθk_pos.le]; ring

private lemma elfvingZeta_two : elfvingZeta 2 = 1 / 3 := by
  symm; rw [← elfvingPoly_eq_zero_iff (k := 2) le_rfl (by norm_num), elfvingPoly_def]
  simp; norm_num

/-- Counterexample to the literal step-size hypothesis `θ_j ≤ 1 / ‖M_t^{1/2} A_t‖^2` in
Theorem 4 (`thm:dec:relax`, `Final-black.tex:1175-1188`): at `k = 2` with `θ = θBar = 1`,
`‖x^2 - xBar^2‖ = 2 > (8 / 9) / √(2 / 3) = RHS`. -/
theorem exists_decreasingRelax_literal_counterexample_step :
    ∃ (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (b bBar deltaB : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (α : ℝ) (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ t, (C t).Nonempty ∧ IsClosed (C t) ∧ Convex ℝ (C t)) ∧
      (∀ t, A t ≠ 0 ∧ (M t).PosDef) ∧ (∀ t, b t = bBar t + deltaB t) ∧
      x₀ = xBar₀ ∧ α = sigmaMin M A ^ 2 ∧ Antitone θ ∧
      (∀ j t, 0 < θ j ∧ θ j ≤ 1 / Matrix.spectralNorm (CFC.sqrt (M t) * A t) ^ 2) ∧
      (∀ j < 2, θ 1 ≤ θBar j ∧ θBar j ≤ θ 0) ∧
      (1 / sigmaMin M A) *
        (((θ 0 - θ 1) *
            uHatMax M A bBar (cyclicControl 2) α
              (pbimRegSeq C M A bBar (cyclicControl 2) α θBar xBar₀) 1 +
          θ 0 * deltaHat M A deltaB) / Real.sqrt (θ 1)) *
        ((1 - elfvingZeta 2 ^ 2) / Real.sqrt (1 - elfvingZeta 2)) <
      ‖pbimRegSeq C M A b (cyclicControl 2) α θ x₀ 2 -
        pbimRegSeq C M A bBar (cyclicControl 2) α θBar xBar₀ 2‖ := by
  refine ⟨fun _ ↦ Set.univ, fun _ ↦ 1, fun _ ↦ 1, fun t ↦ 0 + fin2D t, fun _ ↦ 0, fin2D,
    1, fun _ ↦ 1, fun _ ↦ 1, 0, 0,
    fun _ ↦ ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩,
    fun _ ↦ ⟨one_ne_zero, Matrix.PosDef.one⟩, fun _ ↦ rfl, rfl, ?_, antitone_const,
    ?_, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
  · rw [sigmaMin_const_one]; norm_num
  · intro _ _; rw [CFC.sqrt_one, Matrix.one_mul, spectralNorm_one_fin1]; norm_num
  · rw [sigmaMin_const_one, deltaHat_fin2_one, elfvingZeta_two, pbimSeq_fin2_norm_eq]
    dsimp only
    rw [sub_self, zero_mul, zero_add, one_mul, div_one, Real.sqrt_one, div_one, one_mul]
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp
      (by rw [one_mul, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)

/-- Counterexample showing Theorem 4 (`thm:dec:relax`) also requires `θ̄_j ∈ [θ_{k-1}, θ_0]`:
even under the repaired step-size bound, with `θ = 1/5`, `θBar = 2/5`, `δb = 0`, `bBar = ![1]`,
at `k = 2` the RHS vanishes while `‖x^2 - xBar^2‖ = 4 / 25 > 0`. -/
theorem exists_decreasingRelax_literal_counterexample_barTheta :
    ∃ (C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)))
      (M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (b bBar deltaB : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (α : ℝ) (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ t, (C t).Nonempty ∧ IsClosed (C t) ∧ Convex ℝ (C t)) ∧
      (∀ t, A t ≠ 0 ∧ (M t).PosDef) ∧ (∀ t, b t = bBar t + deltaB t) ∧
      x₀ = xBar₀ ∧ α = sigmaMin M A ^ 2 ∧ Antitone θ ∧ Antitone θBar ∧
      (∀ j, 0 < θ j ∧ θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M 0) * A 0) ^ 2 + 2 * α)) ∧
      (1 / sigmaMin M A) *
        (((θ 0 - θ 1) *
            uHatMax M A bBar (fun _ ↦ 0) α
              (pbimRegSeq C M A bBar (fun _ ↦ 0) α θBar xBar₀) 1 +
          θ 0 * deltaHat M A deltaB) / Real.sqrt (θ 1)) *
        ((1 - elfvingZeta 2 ^ 2) / Real.sqrt (1 - elfvingZeta 2)) <
      ‖pbimRegSeq C M A b (fun _ ↦ 0) α θ x₀ 2 -
        pbimRegSeq C M A bBar (fun _ ↦ 0) α θBar xBar₀ 2‖ := by
  let M1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let bBar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
  let deltaB : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let θ : ℕ → ℝ := fun _ ↦ 1 / 5
  let θBar : ℕ → ℝ := fun _ ↦ 2 / 5
  have hseq : ∀ r : ℝ,
      pbimRegSeq (fun _ ↦ Set.univ) M1 M1 bBar (fun _ ↦ 0) 1 (fun _ ↦ r) 0 2 =
        (2 * r - 2 * r ^ 2) • e0 := fun r ↦ by
    have hstep : ∀ (k : ℕ) (c : ℝ),
        pbimRegStep (fun _ ↦ Set.univ) M1 M1 bBar (fun _ ↦ 0) 1 (fun _ ↦ r) k (c • e0) =
          (c + r * (1 - 2 * c)) • e0 := fun k c ↦ by
      rw [pbimRegStep_apply, nearestPointProj_univ, show M1 0 = 1 from rfl,
        show bBar 0 = (1 : ℝ) • e0 from (one_smul ℝ e0).symm,
        regGradStep_one_one_smul_e0, smul_smul, ← add_smul]
      congr 1; ring
    rw [pbimRegSeq_succ, pbimRegSeq_succ, pbimRegSeq_zero,
      show (0 : EuclideanSpace ℝ (Fin 1)) = (0 : ℝ) • e0 from (zero_smul ℝ e0).symm,
      hstep, hstep]
    congr 1; ring
  refine ⟨fun _ ↦ Set.univ, M1, M1, bBar, bBar, deltaB, 1, θ, θBar, 0, 0,
    fun _ ↦ ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩,
    fun _ ↦ ⟨one_ne_zero, Matrix.PosDef.one⟩, fun _ ↦ (add_zero _).symm, rfl, ?_,
    antitone_const, antitone_const, ?_, ?_⟩
  · rw [sigmaMin_const_one]; norm_num
  · intro _; rw [CFC.sqrt_one, Matrix.one_mul, spectralNorm_one_fin1]; norm_num [θ]
  · have hdelta : deltaHat M1 M1 deltaB = 0 := by rw [deltaHat_def]; simp [deltaB]
    rw [hdelta, hseq (1 / 5), hseq (2 / 5), ← sub_smul, norm_smul, norm_e0, mul_one,
      Real.norm_eq_abs]
    simp [θ]; norm_num

end Theorem4DecreasingRelax

end Papers.arxiv_2111_00344
