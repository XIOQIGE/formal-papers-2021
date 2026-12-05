module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif, "Eigenvalue
   Bounds for Double Saddle-Point Systems", arXiv:2110.13328, https://arxiv.org/abs/2110.13328.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13328.Inertia

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unpreconditioned Eigenvalue Bounds and Tightness for Double Saddle-Point Systems

Eigenvalue bounds for `saddleK`/`saddleK0` (`arXiv:2110.13328`, Sections 2.2–2.3):
- Spectral/singular-value bounds, full-row-rank characterizations, and Weyl monotonicity.
- Theorem 1 (`thm_bounds_unprec`) and Corollary 2 (`cor_bounds_unprec2*`).
- Section 2.3 tightness (`tightness_unprec_one_by_one`, `*_neg_upper`, `*_pos_lower`).
-/

public section

open Matrix Polynomial
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2110_13328

/-! ### 1. Block Spectral/Singular-Value Helpers and Weyl Monotonicity -/

section EigHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The smallest eigenvalue of a positive definite real matrix is strictly positive. -/
theorem minEig_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < minEig (isHermitian_iff_isSymm.mp hA.isHermitian) := by
  rw [minEig_def]; exact hA.minEigenvalue_pos

/-- The smallest eigenvalue of a positive semidefinite real matrix is nonnegative. -/
theorem minEig_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ minEig (isHermitian_iff_isSymm.mp hA.isHermitian) := by
  rw [minEig_def]; exact hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA

/-- For any symmetric real matrix on a nonempty finite index type, `minEig ≤ maxEig`. -/
theorem minEig_le_maxEig {A : Matrix ι ι ℝ} (hA : A.IsSymm) : minEig hA ≤ maxEig hA := by
  rw [minEig_def, maxEig_def]; exact IsHermitian.minEigenvalue_le_maxEigenvalue _

/-- Lower quadratic-form bound `minEig hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x`. -/
theorem minEig_mul_dotProduct_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : ι → ℝ) :
    minEig hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  rw [minEig_def]; exact (isHermitian_iff_isSymm.mpr hA).minEigenvalue_mul_dotProduct_le x

/-- Upper quadratic-form bound `x ⬝ᵥ A *ᵥ x ≤ maxEig hA * (x ⬝ᵥ x)`. -/
theorem dotProduct_le_maxEig_mul {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ maxEig hA * (x ⬝ᵥ x) := by
  rw [maxEig_def]; exact (isHermitian_iff_isSymm.mpr hA).dotProduct_le_maxEigenvalue_mul x

end EigHelpers

/-- Upper operator-norm bound `‖B.toEuclideanLin x‖ ≤ maxSing B * ‖x‖`. -/
theorem norm_toEuclideanLin_le_maxSing {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] (B : Matrix ι₂ ι₁ ℝ) (x : EuclideanSpace ℝ ι₁) :
    ‖B.toEuclideanLin x‖ ≤ maxSing B * ‖x‖ := by
  rw [maxSing_def, singularValue_zero_eq_spectralNorm]
  exact norm_toEuclideanLin_le_spectralNorm B x

/-- Lower singular-value bound `minSing C * ‖z‖ ≤ ‖Cᵀ.toEuclideanLin z‖` for all `ι₂, ι₃`. -/
theorem minSing_mul_norm_le_norm_toEuclideanLin_transpose {ι₃ ι₂ : Type*}
    [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃] [Fintype ι₂] [DecidableEq ι₂]
    (C : Matrix ι₃ ι₂ ℝ) (z : EuclideanSpace ℝ ι₃) :
    minSing C * ‖z‖ ≤ ‖Cᵀ.toEuclideanLin z‖ := by
  rw [minSing_def, ← singularValue_transpose C, singularValue_def]
  refine Cᵀ.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi; exfalso; apply hi
  have hi' : (i : ℕ) < Fintype.card ι₃ := by simpa only [finrank_euclideanSpace] using i.2
  have hpos : 0 < Fintype.card ι₃ := Fintype.card_pos; simp only [Set.mem_ofPred_eq]; omega

/-- Cauchy–Schwarz mixed-form bound `|x ⬝ᵥ Bᵀ *ᵥ y| ≤ maxSing B * ‖x‖₂ * ‖y‖₂`. -/
theorem abs_dotProduct_mulVec_le_maxSing {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    |x ⬝ᵥ Bᵀ *ᵥ y| ≤ maxSing B * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have hid : x ⬝ᵥ Bᵀ *ᵥ y = ⟪WithLp.toLp 2 y, B.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hid]; nlinarith [Real.norm_eq_abs _ ▸
      norm_inner_le_norm (𝕜 := ℝ) (WithLp.toLp 2 y) (B.toEuclideanLin (WithLp.toLp 2 x)),
    norm_toEuclideanLin_le_maxSing B (WithLp.toLp 2 x), norm_nonneg (WithLp.toLp 2 y)]

/-- Strict positivity of `minSing C` implies full row rank of `C`. -/
theorem hasFullRowRank_of_minSing_pos {ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] {C : Matrix ι₃ ι₂ ℝ} (hC : 0 < minSing C) : C.HasFullRowRank := by
  classical
  rw [hasFullRowRank_iff_transpose_mulVec_injective]
  rcases isEmpty_or_nonempty ι₃ with _ | _
  · exact fun z₁ z₂ _ ↦ Subsingleton.elim z₁ z₂
  · intro z₁ z₂ hz
    have hle := minSing_mul_norm_le_norm_toEuclideanLin_transpose C (WithLp.toLp 2 (z₁ - z₂))
    rw [show Cᵀ.toEuclideanLin (WithLp.toLp 2 (z₁ - z₂)) = 0 from by
      ext i; simp only [toLpLin_apply, WithLp.ofLp_toLp, PiLp.zero_apply, mulVec_sub, hz,
        sub_self, Pi.zero_apply], norm_zero] at hle
    exact sub_eq_zero.mp (by simpa only [WithLp.toLp_eq_zero] using norm_eq_zero.mp (le_antisymm
      (le_of_mul_le_mul_left (hle.trans_eq (mul_zero _).symm) hC) (norm_nonneg _)))

/-- On a nonempty row index type, full row rank implies strict positivity of `minSing C`. -/
theorem minSing_pos_of_hasFullRowRank {ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [Nonempty ι₃] {C : Matrix ι₃ ι₂ ℝ} (hC : C.HasFullRowRank) :
    0 < minSing C := by
  classical
  rw [minSing_def, ← singularValue_transpose, singularValue_pos_iff, Matrix.rank_transpose,
    show C.rank = Fintype.card ι₃ from by
      rw [← Matrix.rank_transpose]
      exact (Matrix.rank_eq_card_iff_mulVec_injective Cᵀ).mpr hC.transpose_mulVec_injective]
  exact Nat.sub_lt Fintype.card_pos Nat.one_pos

/-- Weyl–Loewner eigenvalue monotonicity: if `M ≤ N` (`(N - M).PosSemidef`), then every ascending
eigenvalue of `M` is at most the corresponding ascending eigenvalue of `N`. -/
theorem eigenvaluesInc_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) (hMN : M ≤ N)
    (i : Fin (Fintype.card ι)) : hM.eigenvaluesInc i ≤ hN.eigenvaluesInc i := by
  have hP := Matrix.le_iff.mp hMN
  let j : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) Nat.one_pos⟩
  have hweyl := hM.le_eigenvalues₀_add hP.isHermitian
    (show (i.rev : ℕ) + Fintype.card ι ≤ (i.rev : ℕ) + (j : ℕ) + 1 by dsimp [j]; omega)
  rw [IsHermitian.eigenvaluesInc_def, ← congrFun (IsHermitian.eigenvaluesInc_congr
    (add_sub_cancel M N) (hM.add hP.isHermitian) hN) i, IsHermitian.eigenvaluesInc_def]
  linarith [hP.eigenvalues₀_nonneg j]

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x :=
  dotProduct_self_eq_norm_sq x ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦
    hx (by simpa only [WithLp.toLp_eq_zero] using h))

private lemma eq_zero_of_maxSing_eq_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] {B : Matrix ι₂ ι₁ ℝ} (hB : maxSing B = 0) : B = 0 := by
  rwa [maxSing_def, singularValue_zero_eq_spectralNorm, spectralNorm_eq_zero_iff] at hB

private lemma mulVec_eq_inv_mulVec_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {x r : ι → ℝ} (h : M *ᵥ x = r) : x = M⁻¹ *ᵥ r := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit), one_mulVec]

private lemma inv_quad_ge_of_maxEig_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : M.PosDef) (C : Matrix m n ℝ) {U : ℝ}
    (hU : hM.isHermitian.maxEigenvalue ≤ U) {z : m → ℝ} (hz : z ≠ 0) :
    (minSing C ^ 2 / U) * (z ⬝ᵥ z) ≤ (Cᵀ *ᵥ z) ⬝ᵥ M⁻¹ *ᵥ (Cᵀ *ᵥ z) := by
  classical
  obtain ⟨k₀, _⟩ := Function.ne_iff.mp hz; have : Nonempty m := ⟨k₀⟩
  have hmin : minSing C ^ 2 * (z ⬝ᵥ z) ≤ (Cᵀ *ᵥ z) ⬝ᵥ (Cᵀ *ᵥ z) := by
    simpa only [mul_pow, dotProduct_self_eq_norm_sq, toLpLin_apply, WithLp.ofLp_toLp] using
      pow_le_pow_left₀ (mul_nonneg (minSing_nonneg C) (norm_nonneg _))
        (minSing_mul_norm_le_norm_toEuclideanLin_transpose C (WithLp.toLp 2 z)) 2
  have h1 : U⁻¹ * (minSing C ^ 2 * (z ⬝ᵥ z)) ≤ ‖M‖⁻¹ * ((Cᵀ *ᵥ z) ⬝ᵥ (Cᵀ *ᵥ z)) :=
    mul_le_mul (hM.posSemidef.l2_opNorm_eq_maxEigenvalue ▸
      inv_anti₀ (hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue) hU)
      hmin (mul_nonneg (sq_nonneg _) (dotProduct_self_pos_of_ne_zero hz).le)
      (inv_nonneg.mpr (norm_nonneg M))
  simpa only [div_eq_mul_inv, mul_comm (minSing C ^ 2) U⁻¹, mul_assoc] using
    h1.trans (hM.inv_dotProduct_bounds (Cᵀ *ᵥ z)).1

private lemma maxEig_le_of_quad {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hc : ∀ x : ι → ℝ, x ⬝ᵥ M *ᵥ x ≤ c * (x ⬝ᵥ x)) : hM.maxEigenvalue ≤ c := by
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hu1 : (⇑(hM.eigenvectorBasis i)) ⬝ᵥ (⇑(hM.eigenvectorBasis i)) = 1 := by
    rw [dotProduct_self_eq_norm_sq]; change ‖hM.eigenvectorBasis i‖ ^ 2 = 1
    rw [hM.eigenvectorBasis.orthonormal.1 i, one_pow]
  simpa only [← hi, hM.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hu1, mul_one]
    using hc (⇑(hM.eigenvectorBasis i))

private lemma posDef_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {t : ℝ}
    (ht : t < minEig (isHermitian_iff_isSymm.mp hA.isHermitian)) : (A - t • 1).PosDef := by
  have hAs := isHermitian_iff_isSymm.mp hA.isHermitian
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (by
    rw [Matrix.IsSymm, transpose_sub, transpose_smul, transpose_one, hAs.eq])) fun u hu ↦ ?_
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  nlinarith [minEig_mul_dotProduct_le hAs u, dotProduct_self_pos_of_ne_zero hu]

private lemma solve_sub_smul_one_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {t : ℝ} (hM : (A - t • 1).PosDef)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hx : A *ᵥ x + Bᵀ *ᵥ y = t • x) :
    x = -((A - t • 1)⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by
  rw [← mulVec_neg]; refine mulVec_eq_inv_mulVec_of_posDef hM ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec]
  exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hx, sub_self])

private lemma exists_eigenvaluesInc_eq_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ} (hμ : μ ∈ spectrum ℝ M) :
    ∃ i : Fin (Fintype.card ι), hM.eigenvaluesInc i = μ := by
  rw [hM.spectrum_real_eq_range_eigenvalues] at hμ; obtain ⟨idx, rfl⟩ := hμ
  exact ⟨((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm idx).rev, by
    rw [IsHermitian.eigenvaluesInc_def, Fin.rev_rev, ← hM.eigenvalues_apply_equivOfCardEq,
      Equiv.apply_symm_apply]⟩

private lemma eigenvaluesInc_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : Fin (Fintype.card ι)) :
    hM.eigenvaluesInc i ∈ spectrum ℝ M := by
  rw [hM.spectrum_real_eq_range_eigenvalues, IsHermitian.eigenvaluesInc_def]
  exact ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i.rev,
    hM.eigenvalues_apply_equivOfCardEq i.rev⟩

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (y : m → ℝ) (w : n → ℝ) : y ⬝ᵥ B *ᵥ w = (Bᵀ *ᵥ y) ⬝ᵥ w :=
  by rw [dotProduct_mulVec, ← mulVec_transpose]

private lemma add_sq_div_nonpos_iff {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (h : a + b ^ 2 / c ≤ 0) : a = 0 ∧ b = 0 := by
  have hb : 0 ≤ b ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  exact ⟨by linarith, sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hc.ne')⟩

/-! ### 2. Upper Positive Bound and Lower Negative Bound via Rayleigh Quotients -/

private lemma dotProduct_fin3_tripleMat (a b c d e u₀ u₁ u₂ : ℝ) :
    (![u₀, u₁, u₂] : Fin 3 → ℝ) ⬝ᵥ tripleMat a b c d e *ᵥ ![u₀, u₁, u₂] =
      a * u₀ ^ 2 - d * u₁ ^ 2 + e * u₂ ^ 2 + 2 * b * (u₀ * u₁) + 2 * c * (u₁ * u₂) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three, tripleMat_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma cubicNegRoot_neg_bc (a b c d e : ℝ) :
    cubicNegRoot a (-b) (-c) d e = cubicNegRoot a b c d e := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 1]
  have hconj : Uᴴ * tripleMat a b c d e * U = tripleMat a (-b) (-c) d e := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hP := isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)
  rw [cubicNegRoot_def, cubicNegRoot_def, IsHermitian.eigenvaluesInc_congr hconj.symm
    (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a (-b) (-c) d e))
    (isHermitian_conjTranspose_mul_mul U hP)]
  exact hP.eigenvaluesInc_conjTranspose_mul_mul_of_unitary
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [U]) 0

section ExtremalDims

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]

private lemma eigenvector_tripleMat_sandwiches
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.IsSymm) (hD : D.IsSymm) (hE : E.IsSymm)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (saddleK A B C D E)) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
      rayleighQuotient
          (tripleMat (minEig hA) (-maxSing B) (-maxSing C) (maxEig hD) (minEig hE)) w ≤ μ ∧
      μ ≤ rayleighQuotient
          (tripleMat (maxEig hA) (maxSing B) (maxSing C) (minEig hD) (maxEig hE)) w := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul).mp hμ
  let x := fun i ↦ v (Sum.inl (Sum.inl i)); let y := fun j ↦ v (Sum.inl (Sum.inr j))
  let z := fun k ↦ v (Sum.inr k); have hv_eq : vec3 x y z = v := vec3_surjective v
  let w : Fin 3 → ℝ := ![‖WithLp.toLp 2 x‖, ‖WithLp.toLp 2 y‖, ‖WithLp.toLp 2 z‖]
  have hww : w ⬝ᵥ w = v ⬝ᵥ v := by
    rw [← hv_eq, dotProduct_vec3, dotProduct_self_eq_norm_sq x, dotProduct_self_eq_norm_sq y,
      dotProduct_self_eq_norm_sq z, dotProduct, Fin.sum_univ_three]
    simp only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← sq]
  have hw0 : w ≠ 0 := fun hw ↦
    (dotProduct_self_pos_of_ne_zero hv0).ne' (by rw [← hww, hw, dotProduct_zero])
  have hvKv : v ⬝ᵥ saddleK A B C D E *ᵥ v = μ * (v ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have hBy := abs_le.mp (abs_dotProduct_mulVec_le_maxSing B x y)
  have hCz := abs_le.mp (abs_dotProduct_mulVec_le_maxSing C y z)
  refine ⟨w, hw0, ?_, ?_⟩ <;> [rw [rayleighQuotient_le_iff hw0]; rw [le_rayleighQuotient_iff hw0]]
  all_goals
    rw [hww, ← hvKv, ← hv_eq, dotProduct_vec3_saddleK_mulVec_vec3, dotProduct_fin3_tripleMat]
  · linarith [dotProduct_self_eq_norm_sq x ▸ minEig_mul_dotProduct_le hA x,
      dotProduct_self_eq_norm_sq y ▸ dotProduct_le_maxEig_mul hD y,
      dotProduct_self_eq_norm_sq z ▸ minEig_mul_dotProduct_le hE z]
  · linarith [dotProduct_self_eq_norm_sq x ▸ dotProduct_le_maxEig_mul hA x,
      dotProduct_self_eq_norm_sq y ▸ minEig_mul_dotProduct_le hD y,
      dotProduct_self_eq_norm_sq z ▸ dotProduct_le_maxEig_mul hE z]

/-- Upper bound on all eigenvalues (in particular positive ones) of `saddleK` via the largest
root of `unprecPolyQ`. -/
theorem thm1_pos_upper {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.IsSymm) (hD : D.IsSymm) (hE : E.IsSymm)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (saddleK A B C D E)) :
    μ ≤ cubicMaxRoot (maxEig hA) (maxSing B) (maxSing C) (minEig hD) (maxEig hE) := by
  obtain ⟨w, hw0, _, hray⟩ := eigenvector_tripleMat_sandwiches hA hD hE hμ
  have hup := (isHermitian_iff_isSymm.mpr (tripleMat_isSymm (maxEig hA) (maxSing B) (maxSing C)
    (minEig hD) (maxEig hE))).rayleighQuotient_le_eigenvaluesInc_last hw0
  rw [show (⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 3))) = 2 from Fin.ext (by simp), ← cubicMaxRoot_def] at hup
  exact hray.trans hup

/-- Lower bound on all eigenvalues (in particular negative ones) of `saddleK` via the negative
root of `unprecPolyR`. -/
theorem thm1_neg_lower {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.IsSymm) (hD : D.IsSymm) (hE : E.IsSymm)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (saddleK A B C D E)) :
    cubicNegRoot (minEig hA) (maxSing B) (maxSing C) (maxEig hD) (minEig hE) ≤ μ := by
  obtain ⟨w, hw0, hray, _⟩ := eigenvector_tripleMat_sandwiches hA hD hE hμ
  have hlow := (isHermitian_iff_isSymm.mpr (tripleMat_isSymm (minEig hA) (-maxSing B) (-maxSing C)
    (maxEig hD) (minEig hE))).eigenvaluesInc_zero_le_rayleighQuotient hw0
  rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 3))) = 0 from Fin.ext rfl,
    ← cubicNegRoot_def, cubicNegRoot_neg_bc] at hlow
  exact hlow.trans hray

end ExtremalDims

/-! ### 3. Upper Bound on Negative Eigenvalues (Silvester–Wathen + Cauchy Interlacing) -/

/-- Exact inertia `(n, m, 0)` of the leading `2 × 2` saddle-point block `saddleK₂ A B D`. -/
theorem saddleK₂_inertia {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hD : D.IsSymm) (hS₁ : (schur1 A B D).PosDef) :
    let hK₂ := isHermitian_iff_isSymm.mpr
      (isSymm_saddleK₂ (isHermitian_iff_isSymm.mp hA.isHermitian) hD B)
    hK₂.posInertia = Fintype.card ι₁ ∧
      hK₂.negInertia = Fintype.card ι₂ ∧ (saddleK₂ A B D).nullity = 0 := by
  classical
  have hAs := isHermitian_iff_isSymm.mp hA.isHermitian
  have hK₂ := isHermitian_iff_isSymm.mpr (isSymm_saddleK₂ hAs hD B)
  let L : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := fromBlocks 1 0 (B * A⁻¹) 1
  have hL : IsUnit L := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hAu := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hfac : saddleK₂ A B D = L * fromBlocks A 0 0 (-schur1 A B D) * Lᵀ := by
    rw [show Lᵀ = fromBlocks 1 (A⁻¹ * Bᵀ) 0 1 by
        simp only [L, fromBlocks_transpose, transpose_one, transpose_zero, transpose_mul,
          transpose_nonsing_inv, hAs.eq],
      saddleK₂_def, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, mul_nonsing_inv A hAu, Matrix.one_mul]
    · rw [Matrix.mul_assoc, nonsing_inv_mul A hAu, Matrix.mul_one]
    · rw [Matrix.mul_assoc B A⁻¹ A, nonsing_inv_mul A hAu, Matrix.mul_one, ← Matrix.mul_assoc,
        schur1_def]; abel
  let hAh := hA.isHermitian; let hS₁n := hS₁.isHermitian.neg
  have hDblk := hAh.fromBlocks conjTranspose_zero hS₁n
  have hpos : hK₂.posInertia = Fintype.card ι₁ := by
    rw [posInertia_congr_eq hL hfac hDblk hK₂, hAh.posInertia_fromBlocks_zero hS₁n,
      hS₁.isHermitian.posInertia_neg, posInertia_of_posDef hA, negInertia_of_posDef hS₁, add_zero]
  have hneg : hK₂.negInertia = Fintype.card ι₂ := by
    rw [negInertia_congr_eq hL hfac hDblk hK₂, hAh.negInertia_fromBlocks_zero hS₁n,
      hS₁.isHermitian.negInertia_neg, negInertia_of_posDef hA, posInertia_of_posDef hS₁, zero_add]
  have hsum := hK₂.posInertia_add_negInertia_add_nullity
  rw [hpos, hneg, Fintype.card_sum] at hsum; exact ⟨hpos, hneg, by omega⟩

/-- Silvester–Wathen bound on negative eigenvalues of the `2 × 2` block saddle-point matrix
`saddleK₂ A B D`. -/
theorem silvester_wathen_neg_upper {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hD : D.PosSemidef) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (saddleK₂ A B D)) (hμ_neg : μ < 0) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    μ ≤ (maxEig hAs - Real.sqrt (maxEig hAs ^ 2 + 4 * minSing B ^ 2)) / 2 := by
  intro hAs; obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul).mp hμ
  let x := v ∘ Sum.inl; let y := v ∘ Sum.inr
  have hv_eq : Sum.elim x y = v := Sum.elim_comp_inl_inr v
  rw [← hv_eq, saddleK₂_def, fromBlocks_mulVec, neg_mulVec] at hv
  have hx_eq : A *ᵥ x + Bᵀ *ᵥ y = μ • x := funext fun i ↦ congrFun hv (Sum.inl i)
  have hy_eq : B *ᵥ x + -(D *ᵥ y) = μ • y := funext fun j ↦ congrFun hv (Sum.inr j)
  let M := A - μ • 1
  have hM := posDef_sub_smul_one hA (hμ_neg.trans (minEig_pos_of_posDef hA))
  have hy0 : y ≠ 0 := fun hy ↦ by
    rw [hy, mulVec_zero, add_zero] at hx_eq
    have hx0 : x ≠ 0 := fun hx ↦ hv0 (by rw [← hv_eq, hx, hy]; ext (i | j) <;> rfl)
    have hpos : 0 < x ⬝ᵥ A *ᵥ x := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx0
    rw [hx_eq, dotProduct_smul, smul_eq_mul] at hpos
    nlinarith [dotProduct_self_pos_of_ne_zero hx0]
  have hquad : μ * (y ⬝ᵥ y) + (Bᵀ *ᵥ y) ⬝ᵥ M⁻¹ *ᵥ (Bᵀ *ᵥ y) + y ⬝ᵥ D *ᵥ y = 0 := by
    have hdot := congrArg (dotProduct y) hy_eq
    rw [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      solve_sub_smul_one_eq hM hx_eq, mulVec_neg, dotProduct_neg, dotProduct_transpose_mulVec]
      at hdot; linarith
  have hMmax : hM.isHermitian.maxEigenvalue ≤ maxEig hAs - μ := maxEig_le_of_quad hM.isHermitian
    fun u ↦ by
      simpa only [M, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_mul] using
        sub_le_sub_right (dotProduct_le_maxEig_mul hAs u) (μ * (u ⬝ᵥ u))
  have hdenom : 0 < maxEig hAs - μ := by
    linarith [(minEig_pos_of_posDef hA).trans_le (minEig_le_maxEig hAs)]
  have hmul : μ * (maxEig hAs - μ) + minSing B ^ 2 ≤ 0 := by
    have hcomb : (μ + minSing B ^ 2 / (maxEig hAs - μ)) * (y ⬝ᵥ y) ≤ 0 := by
      linarith [inv_quad_ge_of_maxEig_le hM B hMmax hy0,
        show 0 ≤ y ⬝ᵥ D *ᵥ y by simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg y]
    simpa only [add_mul, div_mul_cancel₀ _ hdenom.ne', zero_mul] using
      mul_le_mul_of_nonneg_right (nonpos_of_mul_nonpos_left hcomb
        (dotProduct_self_pos_of_ne_zero hy0)) hdenom.le
  linarith [Real.sqrt_le_iff.mpr (show 0 ≤ maxEig hAs - 2 * μ ∧
    maxEig hAs ^ 2 + 4 * minSing B ^ 2 ≤ (maxEig hAs - 2 * μ) ^ 2 from
      ⟨by linarith, by nlinarith⟩)]

/-- Silvester–Wathen negative upper bound lifted to `saddleK` via Cauchy interlacing. -/
theorem thm1_neg_upper {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.PosSemidef)
    (hE : E.IsSymm) (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (saddleK A B C D E)) (hμ_neg : μ < 0) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    μ ≤ (maxEig hAs - Real.sqrt (maxEig hAs ^ 2 + 4 * minSing B ^ 2)) / 2 := by
  have hAs := isHermitian_iff_isSymm.mp hA.isHermitian
  have hDs := isHermitian_iff_isSymm.mp hD.isHermitian
  have hK := isHermitian_iff_isSymm.mpr (isSymm_saddleK hAs hDs hE B C)
  obtain ⟨i, hi⟩ := exists_eigenvaluesInc_eq_of_mem_spectrum hK hμ
  have hilt := (lem1_eigenvaluesInc_lt_zero_iff hA hDs hE hS₁ hS₂ i).mp (hi.symm ▸ hμ_neg)
  have hinter := Interlaces.submatrix hK (Function.Embedding.inl : ι₁ ⊕ ι₂ ↪ (ι₁ ⊕ ι₂) ⊕ ι₃)
  let j : Fin (Fintype.card (ι₁ ⊕ ι₂)) := ⟨i.1, by simp only [Fintype.card_sum]; omega⟩
  have hK₂ := isHermitian_iff_isSymm.mpr (isSymm_saddleK₂ hAs hDs B)
  obtain ⟨_, hK₂neg, hK₂null⟩ := saddleK₂_inertia hA hDs hS₁
  have hK₂_j_neg : hK₂.eigenvaluesInc j < 0 :=
    (eigenvaluesInc_lt_zero_iff_of_nullity_zero hK₂ hK₂null j).mpr (by dsimp [j]; linarith)
  have hj_le : μ ≤ hK₂.eigenvaluesInc j := by
    rw [← congrFun (IsHermitian.eigenvaluesInc_congr (by
      rw [saddleK_eq_fromBlocks_saddleK₂]; ext (a | a) (b | b) <;> rfl)
      (hK.submatrix Function.Embedding.inl) hK₂) j, ← hi,
      ← show Fin.castLE hinter.card_le j = i from Fin.ext rfl]
    exact hinter.le_eigenvaluesInc j
  exact hj_le.trans
    (silvester_wathen_neg_upper hA hD (eigenvaluesInc_mem_spectrum hK₂ j) hK₂_j_neg)

/-! ### 4. Lower Bound on Positive Eigenvalues -/

private lemma schur1_param_pos {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hD : D.PosSemidef) (hS₁ : (schur1 A B D).PosDef) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
    0 < maxEig hDs + maxSing B ^ 2 / minEig hAs := by
  intro hAs hDs; by_contra hle; push Not at hle
  obtain ⟨hd0, hb0⟩ := add_sq_div_nonpos_iff
    ((minEig_nonneg_of_posSemidef hD).trans (minEig_le_maxEig hDs)) (minEig_pos_of_posDef hA) hle
  obtain ⟨j⟩ := ‹Nonempty ι₂›
  have hpos : 0 < (fun _ : ι₂ ↦ (1 : ℝ)) ⬝ᵥ (schur1 A B D) *ᵥ (fun _ ↦ 1) := by
    simpa only [star_trivial] using
      hS₁.dotProduct_mulVec_pos (fun h ↦ by simpa using congrFun h j)
  rw [schur1_def, eq_zero_of_maxSing_eq_zero hb0, Matrix.zero_mul, Matrix.zero_mul,
    add_zero] at hpos
  have hle_D := dotProduct_le_maxEig_mul hDs (fun _ ↦ 1); rw [hd0, zero_mul] at hle_D; linarith

private lemma saddleKE0_pos_lower {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hD : D.PosSemidef) (hS₁ : (schur1 A B D).PosDef)
    (hc : 0 < minSing C) {lam : ℝ} (hlam_mem : lam ∈ spectrum ℝ (saddleK A B C D 0))
    (hlam : 0 < lam) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
    cubicMidRoot (minEig hAs) (maxSing B) (minSing C) (maxEig hDs) 0 ≤ lam := by
  intro hAs hDs; have ha := minEig_pos_of_posDef hA; have hs₁ := schur1_param_pos hA hD hS₁
  have hr0 := (cor1_cubicPoly_roots ha hs₁ (by
    rw [zero_add]; exact div_pos (sq_pos_of_pos hc) hs₁)).1.le
  by_cases hge : minEig hAs ≤ lam
  · exact (cubicPoly_pos_roots_mem_of_nonpos hr0 ha (by
      simp only [cubicPoly_eval]; nlinarith [mul_nonneg (sq_nonneg (maxSing B)) ha.le])).1.trans
      hge
  · have hlt := not_le.mp hge
    obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul).mp hlam_mem
    let x := fun i ↦ v (Sum.inl (Sum.inl i)); let y := fun j ↦ v (Sum.inl (Sum.inr j))
    let z := fun k ↦ v (Sum.inr k); have hv_eq : vec3 x y z = v := vec3_surjective v
    rw [← hv_eq, saddleK_mulVec_vec3, vec3_smul, vec3_ext_iff] at hv
    obtain ⟨hx_eq, hy_eq, hz_eq⟩ := hv; rw [zero_mulVec, add_zero] at hz_eq
    let A_lam := A - lam • 1; have hA_lam := posDef_sub_smul_one hA hlt
    have hx_sol := solve_sub_smul_one_eq hA_lam hx_eq
    let S_lam := lam • 1 + D + B * A_lam⁻¹ * Bᵀ
    have hS_lam_quad : ∀ u : ι₂ → ℝ, u ⬝ᵥ S_lam *ᵥ u =
        lam * (u ⬝ᵥ u) + u ⬝ᵥ D *ᵥ u + (Bᵀ *ᵥ u) ⬝ᵥ A_lam⁻¹ *ᵥ (Bᵀ *ᵥ u) := fun u ↦ by
      simp only [S_lam, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← mulVec_mulVec, ← dotProduct_transpose_mulVec]
    have hS_lam : S_lam.PosDef := ((PosDef.one.smul hlam).add_posSemidef hD).add_posSemidef <| by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hA_lam.inv.posSemidef.mul_mul_conjTranspose_same B
    have hy_sol : y = S_lam⁻¹ *ᵥ (Cᵀ *ᵥ z) := mulVec_eq_inv_mulVec_of_posDef hS_lam (by
      rw [hx_sol, mulVec_neg] at hy_eq; ext j; have hj := congrFun hy_eq j
      simp only [S_lam, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith)
    have hz0 : z ≠ 0 := fun hz ↦ hv0 (by
      simp only [hz, mulVec_zero] at hy_sol; simp only [hy_sol, mulVec_zero, neg_zero] at hx_sol
      rw [← hv_eq, hx_sol, hy_sol, hz, vec3_zero])
    have hCz_quad : (Cᵀ *ᵥ z) ⬝ᵥ S_lam⁻¹ *ᵥ (Cᵀ *ᵥ z) = lam * (z ⬝ᵥ z) := by
      have hdot := congrArg (dotProduct z) hz_eq; rw [hy_sol, dotProduct_transpose_mulVec] at hdot
      simpa only [dotProduct_smul, smul_eq_mul] using hdot
    have hA_lam_min : minEig hAs - lam ≤ hA_lam.isHermitian.minEigenvalue := by
      have h := maxEig_le_of_quad hA_lam.isHermitian.neg (c := -(minEig hAs - lam)) fun u ↦ by
        simpa only [A_lam, neg_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_neg,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, neg_mul, sub_mul] using
          neg_le_neg (sub_le_sub_right (minEig_mul_dotProduct_le hAs u) (lam * (u ⬝ᵥ u)))
      rw [hA_lam.isHermitian.maxEigenvalue_neg] at h; linarith
    have hgal : 0 < minEig hAs - lam := sub_pos.mpr hlt
    let U := lam + maxEig hDs + maxSing B ^ 2 / (minEig hAs - lam)
    have hU_bound : hS_lam.isHermitian.maxEigenvalue ≤ U :=
      maxEig_le_of_quad hS_lam.isHermitian fun u ↦ by
        have hnorm := norm_toEuclideanLin_le_maxSing Bᵀ (WithLp.toLp 2 u)
        rw [maxSing_def, singularValue_transpose, ← maxSing_def] at hnorm
        have h4 := (hA_lam.inv_dotProduct_bounds (Bᵀ *ᵥ u)).2.trans (mul_le_mul
          (inv_anti₀ hgal hA_lam_min) (by
            simpa only [mul_pow, dotProduct_self_eq_norm_sq, toLpLin_apply, WithLp.ofLp_toLp]
              using pow_le_pow_left₀ (norm_nonneg _) hnorm 2 :
            (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u) ≤ maxSing B ^ 2 * (u ⬝ᵥ u))
          (dotProduct_self_eq_norm_sq (Bᵀ *ᵥ u) ▸ sq_nonneg _) (inv_nonneg.mpr hgal.le))
        rw [← div_eq_inv_mul, mul_div_right_comm] at h4
        rw [hS_lam_quad u]; dsimp only [U]; linarith [dotProduct_le_maxEig_mul hDs u]
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ ((hS_lam.minEigenvalue_pos.trans_le
      hS_lam.isHermitian.minEigenvalue_le_maxEigenvalue).trans_le hU_bound)).mp
      (le_of_mul_le_mul_right (by linarith [hCz_quad,
          inv_quad_ge_of_maxEig_le hS_lam C hU_bound hz0] :
        (minSing C ^ 2 / U) * (z ⬝ᵥ z) ≤ lam * (z ⬝ᵥ z))
        (dotProduct_self_pos_of_ne_zero hz0))) hgal.le
    rw [mul_assoc, show U * (minEig hAs - lam) = (lam + maxEig hDs) * (minEig hAs - lam) +
      maxSing B ^ 2 by dsimp only [U]; field_simp [hgal.ne']] at h2
    exact (cubicPoly_pos_roots_mem_of_nonpos hr0 hlam (by simp only [cubicPoly_eval]; linarith)).1

/-- Lower bound on positive eigenvalues of `saddleK` via the smaller positive root `p⁺_min` of
`unprecPolyP`. -/
theorem thm1_pos_lower {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.PosSemidef)
    (hE : E.PosSemidef) (hS₁ : (schur1 A B D).PosDef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (saddleK A B C D E)) (hμ_pos : 0 < μ) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
    cubicMidRoot (minEig hAs) (maxSing B) (minSing C) (maxEig hDs) 0 ≤ μ := by
  intro hAs hDs
  rcases (minSing_nonneg C).eq_or_lt with hc0 | hcpos
  · rw [← hc0, cubicMidRoot_eq_zero_of_c_zero (minEig_pos_of_posDef hA)
      ((minEig_nonneg_of_posSemidef hD).trans (minEig_le_maxEig hDs))]
    exact hμ_pos.le
  · have hC := hasFullRowRank_of_minSing_pos hcpos
    have hEs := isHermitian_iff_isSymm.mp hE.isHermitian
    have hK := isHermitian_iff_isSymm.mpr (isSymm_saddleK hAs hDs hEs B C)
    have hK₀ := isHermitian_iff_isSymm.mpr (isSymm_saddleK hAs hDs isSymm_zero B C)
    obtain ⟨i, hi⟩ := exists_eigenvaluesInc_eq_of_mem_spectrum hK hμ
    have hmono : hK₀.eigenvaluesInc i ≤ μ := hi ▸ eigenvaluesInc_le_of_le hK₀ hK
      (Matrix.le_iff.mpr (posSemidef_iff_dotProduct_mulVec.mpr ⟨hK.sub hK₀, fun v ↦ by
        rw [star_trivial, ← vec3_surjective v, sub_mulVec, dotProduct_sub,
          dotProduct_vec3_saddleK_mulVec_vec3, dotProduct_vec3_saddleK_mulVec_vec3, zero_mulVec,
          dotProduct_zero, add_zero]
        linarith [show 0 ≤ (fun k ↦ v (Sum.inr k)) ⬝ᵥ E *ᵥ (fun k ↦ v (Sum.inr k)) by
          simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg _]⟩)) i
    have hK₀_pos := (lem1_eigenvaluesInc_pos_iff hA hDs isSymm_zero hS₁
      (posDef_schur2_of_hasFullRowRank hS₁ PosSemidef.zero hC) i).mpr
      ((lem1_eigenvaluesInc_pos_iff hA hDs hEs hS₁
        (posDef_schur2_of_hasFullRowRank hS₁ hE hC) i).mp (hi.symm ▸ hμ_pos))
    exact (saddleKE0_pos_lower hA hD hS₁ hcpos (eigenvaluesInc_mem_spectrum hK₀ i) hK₀_pos).trans
      hmono

/-! ### 5. Theorem 1, Corollary 2, and Tightness Witnesses -/

private lemma cubicNegRoot_c_zero_lt_zero {a b d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hs₁ : 0 < d + b ^ 2 / a) : cubicNegRoot a b 0 d 0 < 0 := by
  have hmid : cubicMidRoot a b 0 d 0 = 0 := cubicMidRoot_eq_zero_of_c_zero ha hd
  refine lt_of_le_of_ne ((cubicNegRoot_le_cubicMidRoot a b 0 d 0).trans_eq hmid) fun h0 ↦ ?_
  have hpoly := cubicPoly_eq_prod_roots a b 0 d 0; rw [h0, hmid, map_zero, sub_zero] at hpoly
  have h1 := congrArg (·.coeff 1) hpoly
  rw [show (X * X) * (X - C (cubicMaxRoot a b 0 d 0)) =
    X ^ 3 - C (cubicMaxRoot a b 0 d 0) * X ^ 2 by ring, cubicPoly_def] at h1
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1
  norm_num at h1; nlinarith [div_mul_cancel₀ (b ^ 2) ha.ne']

private lemma unprecPolyP_roots_spec {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype ι₃]
    {A : Matrix ι₁ ι₁ ℝ} (B : Matrix ι₂ ι₁ ℝ) (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (hS₁ : (schur1 A B D).PosDef) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
    let pPlusMin := cubicMidRoot (minEig hAs) (maxSing B) (minSing C) (maxEig hDs) 0
    (unprecPolyP hAs B C hDs).IsRoot pPlusMin ∧ 0 ≤ pPlusMin := by
  intro hAs hDs pPlusMin
  refine ⟨by rw [unprecPolyP_def, IsRoot, cubicPoly_eval_cubicMidRoot], ?_⟩
  rcases (minSing_nonneg C).eq_or_lt with hc0 | hcpos
  · dsimp only [pPlusMin]; rw [← hc0, cubicMidRoot_eq_zero_of_c_zero (minEig_pos_of_posDef hA)
      ((minEig_nonneg_of_posSemidef hD).trans (minEig_le_maxEig hDs))]
  · have hs₁ := schur1_param_pos hA hD hS₁
    exact (cor1_cubicPoly_roots (minEig_pos_of_posDef hA) hs₁ (by
      rw [zero_add]; exact div_pos (sq_pos_of_pos hcpos) hs₁)).2.1.le

section Thm1Dims

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]

private lemma unprecPolyQ_roots_spec {A : Matrix ι₁ ι₁ ℝ} (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (hE : E.PosSemidef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
    let hEs := isHermitian_iff_isSymm.mp hE.isHermitian
    let qPlusMax := cubicMaxRoot (maxEig hAs) (maxSing B) (maxSing C) (minEig hDs) (maxEig hEs)
    (unprecPolyQ hAs B C hDs hEs).IsRoot qPlusMax ∧ 0 < qPlusMax := by
  intro hAs hDs hEs qPlusMax
  have ha := (minEig_pos_of_posDef hA).trans_le (minEig_le_maxEig hAs)
  have hs₁ : 0 < minEig hDs + maxSing B ^ 2 / maxEig hAs := by
    by_contra hle; push Not at hle
    obtain ⟨hd0, hb0⟩ := add_sq_div_nonpos_iff (minEig_nonneg_of_posSemidef hD) ha hle
    exact (minEig_pos_of_posDef (by simpa only [schur1_def, eq_zero_of_maxSing_eq_zero hb0,
      Matrix.zero_mul, add_zero] using hS₁ : D.PosDef)).ne' hd0
  have hs₂ : 0 < maxEig hEs + maxSing C ^ 2 / (minEig hDs + maxSing B ^ 2 / maxEig hAs) := by
    by_contra hle; push Not at hle; obtain ⟨he0, hc0⟩ := add_sq_div_nonpos_iff
      ((minEig_nonneg_of_posSemidef hE).trans (minEig_le_maxEig hEs)) hs₁ hle
    exact ((minEig_pos_of_posDef (by simpa only [schur2_def, eq_zero_of_maxSing_eq_zero hc0,
      Matrix.zero_mul, add_zero] using hS₂ : E.PosDef)).trans_le (minEig_le_maxEig hEs)).ne' he0
  exact ⟨by rw [unprecPolyQ_def, IsRoot, cubicPoly_eval_cubicMaxRoot],
    (cor1_cubicPoly_roots ha hs₁ hs₂).2.1.trans_le (cor1_cubicPoly_roots ha hs₁ hs₂).2.2.1⟩

private lemma unprecPolyR_roots_spec {A : Matrix ι₁ ι₁ ℝ} (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (hE : E.PosSemidef) (hS₁ : (schur1 A B D).PosDef) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
    let hEs := isHermitian_iff_isSymm.mp hE.isHermitian
    let rMinus := cubicNegRoot (minEig hAs) (maxSing B) (maxSing C) (maxEig hDs) (minEig hEs)
    (unprecPolyR hAs B C hDs hEs).IsRoot rMinus ∧ rMinus < 0 := by
  intro hAs hDs hEs rMinus
  refine ⟨by rw [unprecPolyR_def, IsRoot, cubicPoly_eval_cubicNegRoot], ?_⟩
  have ha := minEig_pos_of_posDef hA; have hs₁ := schur1_param_pos hA hD hS₁
  by_cases hs₂ : 0 < minEig hEs + maxSing C ^ 2 / (maxEig hDs + maxSing B ^ 2 / minEig hAs)
  · exact (cor1_cubicPoly_roots ha hs₁ hs₂).1
  · push Not at hs₂
    obtain ⟨he0, hc0⟩ := add_sq_div_nonpos_iff (minEig_nonneg_of_posSemidef hE) hs₁ hs₂
    dsimp only [rMinus]; rw [he0, hc0]
    exact cubicNegRoot_c_zero_lt_zero ha
      ((minEig_nonneg_of_posSemidef hD).trans (minEig_le_maxEig hDs)) hs₁

/-- Eigenvalue bounds for the unpreconditioned double saddle-point matrix `saddleK`
(`\label{thm:bounds_unprec}`). -/
theorem thm_bounds_unprec {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.PosSemidef)
    (hE : E.PosSemidef) (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
    let hEs := isHermitian_iff_isSymm.mp hE.isHermitian
    let rMinus := cubicNegRoot (minEig hAs) (maxSing B) (maxSing C) (maxEig hDs) (minEig hEs)
    let pPlusMin := cubicMidRoot (minEig hAs) (maxSing B) (minSing C) (maxEig hDs) 0
    let qPlusMax := cubicMaxRoot (maxEig hAs) (maxSing B) (maxSing C) (minEig hDs) (maxEig hEs)
    (∀ μ ∈ spectrum ℝ (saddleK A B C D E),
      μ ∈ Set.Icc rMinus
          ((maxEig hAs - Real.sqrt (maxEig hAs ^ 2 + 4 * minSing B ^ 2)) / 2) ∨
        μ ∈ Set.Icc pPlusMin qPlusMax) ∧
    (unprecPolyR hAs B C hDs hEs).IsRoot rMinus ∧
    (unprecPolyP hAs B C hDs).IsRoot pPlusMin ∧
    (unprecPolyQ hAs B C hDs hEs).IsRoot qPlusMax ∧
    rMinus < 0 ∧ 0 ≤ pPlusMin ∧ 0 < qPlusMax := by
  intro hAs hDs hEs rMinus pPlusMin qPlusMax
  obtain ⟨hRr, hRneg⟩ := unprecPolyR_roots_spec B C hA hD hE hS₁
  obtain ⟨hPr, hPnn⟩ := unprecPolyP_roots_spec B C hA hD hS₁
  obtain ⟨hQr, hQpos⟩ := unprecPolyQ_roots_spec B C hA hD hE hS₁ hS₂
  refine ⟨fun μ hμ ↦ ?_, hRr, hPr, hQr, hRneg, hPnn, hQpos⟩
  have hne : μ ≠ 0 := fun h0 ↦ let ⟨u, hu⟩ := lem1_isUnit_saddleK hA hS₁ hS₂
    Units.zero_notMem_spectrum (R := ℝ) u (by rwa [hu, ← h0])
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inl ⟨thm1_neg_lower hAs hDs hEs hμ, thm1_neg_upper hA hD hEs hS₁ hS₂ hμ hneg⟩
  · exact Or.inr ⟨thm1_pos_lower hA hD hE hS₁ hμ hpos, thm1_pos_upper hAs hDs hEs hμ⟩

/-- Specialization of the unpreconditioned eigenvalue bounds to `saddleK0` (`D = 0, E = 0`,
`\label{cor:bounds_unprec2}`). -/
theorem cor_bounds_unprec2 {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    (hA : A.PosDef) (hS₁ : (schur1 A B 0).PosDef) (hS₂ : (schur2 A B C 0 0).PosDef) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let rHatMinus := cubicNegRoot (minEig hAs) (maxSing B) (maxSing C) 0 0
    let pHatPlusMin := cubicMidRoot (minEig hAs) (maxSing B) (minSing C) 0 0
    let qHatPlusMax := cubicMaxRoot (maxEig hAs) (maxSing B) (maxSing C) 0 0
    (∀ μ ∈ spectrum ℝ (saddleK0 A B C),
      μ ∈ Set.Icc rHatMinus
          ((maxEig hAs - Real.sqrt (maxEig hAs ^ 2 + 4 * minSing B ^ 2)) / 2) ∨
        μ ∈ Set.Icc pHatPlusMin qHatPlusMax) ∧
    (unprecZeroPolyR hAs B C).IsRoot rHatMinus ∧
    (unprecZeroPolyP hAs B C).IsRoot pHatPlusMin ∧
    (unprecZeroPolyQ hAs B C).IsRoot qHatPlusMax ∧
    rHatMinus < 0 ∧ 0 ≤ pHatPlusMin ∧ 0 < qHatPlusMax := by
  have h := thm_bounds_unprec hA (PosSemidef.zero : (0 : Matrix ι₂ ι₂ ℝ).PosSemidef)
    (PosSemidef.zero : (0 : Matrix ι₃ ι₃ ℝ).PosSemidef) hS₁ hS₂
  simpa only [saddleK0_def, unprecPolyP_def, unprecPolyQ_def, unprecPolyR_def,
    unprecZeroPolyP_def, unprecZeroPolyQ_def, unprecZeroPolyR_def, minEig_zero,
    maxEig_zero] using h

/-- Full-row-rank specialization of the eigenvalue bounds for `saddleK0`
(`\label{cor:bounds_unprec2}`), deriving `PosDef` for `schur1` and `schur2` and `0 < p̂⁺_min`. -/
theorem cor_bounds_unprec2_of_hasFullRowRank {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
    let rHatMinus := cubicNegRoot (minEig hAs) (maxSing B) (maxSing C) 0 0
    let pHatPlusMin := cubicMidRoot (minEig hAs) (maxSing B) (minSing C) 0 0
    let qHatPlusMax := cubicMaxRoot (maxEig hAs) (maxSing B) (maxSing C) 0 0
    (∀ μ ∈ spectrum ℝ (saddleK0 A B C),
      μ ∈ Set.Icc rHatMinus
          ((maxEig hAs - Real.sqrt (maxEig hAs ^ 2 + 4 * minSing B ^ 2)) / 2) ∨
        μ ∈ Set.Icc pHatPlusMin qHatPlusMax) ∧
    (unprecZeroPolyR hAs B C).IsRoot rHatMinus ∧
    (unprecZeroPolyP hAs B C).IsRoot pHatPlusMin ∧
    (unprecZeroPolyQ hAs B C).IsRoot qHatPlusMax ∧
    rHatMinus < 0 ∧ 0 < pHatPlusMin ∧ 0 < qHatPlusMax := by
  have hS₁ := posDef_schur1_of_hasFullRowRank hA PosSemidef.zero hB
  have h := cor_bounds_unprec2 hA hS₁ (posDef_schur2_of_hasFullRowRank hS₁ PosSemidef.zero hC)
  have hs₁ := schur1_param_pos hA (PosSemidef.zero : (0 : Matrix ι₂ ι₂ ℝ).PosSemidef) hS₁
  simp only [maxEig_zero] at hs₁
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    (cor1_cubicPoly_roots (minEig_pos_of_posDef hA) hs₁ (by
      rw [zero_add]; exact div_pos (sq_pos_of_pos (minSing_pos_of_hasFullRowRank hC)) hs₁)).2.1,
    h.2.2.2.2.2.2⟩

end Thm1Dims

/-! ### 6. Section 2.3 Tightness Witnesses -/

private lemma scalar_diag_eig {k : ℕ} [NeZero k] {M : Matrix (Fin k) (Fin k) ℝ} {a : ℝ}
    (hM : M = diagonal (fun _ ↦ a)) :
    let hMs : M.IsSymm := hM ▸ isSymm_diagonal _
    minEig hMs = a ∧ maxEig hMs = a := by
  intro hMs; have hH := isHermitian_iff_isSymm.mpr hMs
  have heig : ∀ i, hH.eigenvaluesInc i = a := fun i ↦ by
    rw [IsHermitian.eigenvaluesInc_congr hM hH (isHermitian_diagonal _)]
    simpa using (isHermitian_diagonal (fun _ : Fin k ↦ a)).eigenvaluesInc_diagonal
      (fun _ _ _ ↦ le_rfl) i
  exact ⟨by rw [minEig_def, IsHermitian.minEigenvalue_def]; exact heig _,
    by rw [maxEig_def, IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last]; exact heig _⟩

private lemma scalar_diag_sing {k : ℕ} [NeZero k] {M : Matrix (Fin k) (Fin k) ℝ} {s : ℝ}
    (hM : M = diagonal (fun _ ↦ s)) : minSing M = |s| ∧ maxSing M = |s| := by
  have hsv : ∀ j : Fin k, M.singularValue j = |s| := fun j ↦ by
    rw [hM, singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) ℝ) _
        (Equiv.refl (Fin k)) (fun _ _ _ ↦ le_rfl) j, Real.norm_eq_abs]
  exact ⟨by rw [minSing_def, Fintype.card_fin]; exact hsv ⟨k - 1,
      Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne k)) Nat.one_pos⟩,
    by rw [maxSing_def]; exact hsv 0⟩

private def equivFin3 : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 where
  toFun | Sum.inl (Sum.inl _) => 0 | Sum.inl (Sum.inr _) => 1 | Sum.inr _ => 2
  invFun | 0 => Sum.inl (Sum.inl 0) | 1 => Sum.inl (Sum.inr 0) | 2 => Sum.inr 0
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Tightness of extremal bounds for `1 × 1` blocks (`n = m = p = 1`): `charpoly K = q = r`, so
both `r⁻` and `q⁺_max` lie in `spectrum ℝ (saddleK A B C D E)`. -/
theorem tightness_unprec_one_by_one
    (A B C D E : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.IsSymm) (hD : D.IsSymm) (hE : E.IsSymm) :
    (saddleK A B C D E).charpoly = unprecPolyQ hA B C hD hE ∧
      (saddleK A B C D E).charpoly = unprecPolyR hA B C hD hE ∧
      cubicNegRoot (minEig hA) (maxSing B) (maxSing C) (maxEig hD) (minEig hE) ∈
        spectrum ℝ (saddleK A B C D E) ∧
      cubicMaxRoot (maxEig hA) (maxSing B) (maxSing C) (minEig hD) (maxEig hE) ∈
        spectrum ℝ (saddleK A B C D E) := by
  have hM1 (M : Matrix (Fin 1) (Fin 1) ℝ) : M = diagonal (fun _ ↦ M 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  obtain ⟨hAmin, hAmax⟩ := scalar_diag_eig (hM1 A)
  obtain ⟨hDmin, hDmax⟩ := scalar_diag_eig (hM1 D)
  obtain ⟨hEmin, hEmax⟩ := scalar_diag_eig (hM1 E)
  have hBs := (scalar_diag_sing (hM1 B)).2; have hCs := (scalar_diag_sing (hM1 C)).2
  have hchar : (saddleK A B C D E).charpoly =
      cubicPoly (A 0 0) (B 0 0) (C 0 0) (D 0 0) (E 0 0) := by
    rw [← charpoly_tripleMat, ← show (saddleK A B C D E).submatrix equivFin3.symm equivFin3.symm =
        tripleMat (A 0 0) (B 0 0) (C 0 0) (D 0 0) (E 0 0) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [equivFin3]]
    exact (Matrix.charpoly_reindex equivFin3 _).symm
  have habs (a b c d e : ℝ) : cubicPoly a |b| |c| d e = cubicPoly a b c d e :=
    Polynomial.funext fun _ ↦ by simp only [cubicPoly_eval, sq_abs]
  have hQ : unprecPolyQ hA B C hD hE = cubicPoly (A 0 0) (B 0 0) (C 0 0) (D 0 0) (E 0 0) := by
    rw [unprecPolyQ_def, hAmax, hBs, hCs, hDmin, hEmax, habs]
  have hR : unprecPolyR hA B C hD hE = cubicPoly (A 0 0) (B 0 0) (C 0 0) (D 0 0) (E 0 0) := by
    rw [unprecPolyR_def, hAmin, hBs, hCs, hDmax, hEmin, habs]
  refine ⟨hchar.trans hQ.symm, hchar.trans hR.symm, ?_, ?_⟩ <;>
    rw [mem_spectrum_iff_isRoot_charpoly, hchar]
  · rw [← hR, unprecPolyR_def, IsRoot, cubicPoly_eval_cubicNegRoot]
  · rw [← hQ, unprecPolyQ_def, IsRoot, cubicPoly_eval_cubicMaxRoot]

private lemma finTwo_diag_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_left_inv (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb])

private lemma finTwo_schur1_diag (a b : ℝ) (d : Fin 2 → ℝ) (ha : a ≠ 0) :
    schur1 (diagonal (fun _ : Fin 2 ↦ a)) (diagonal (fun _ : Fin 2 ↦ b)) (diagonal d) =
      diagonal ![d 0 + b ^ 2 / a, d 1 + b ^ 2 / a] := by
  rw [schur1_def, show (diagonal (fun _ : Fin 2 ↦ a)) = diagonal ![a, a] from by
    ext i j; fin_cases i <;> fin_cases j <;> simp, finTwo_diag_inv ha ha]
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring

private lemma finTwo_diag_posDef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagonal ![a, b]).PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> [exact ha; exact hb]

private lemma finTwo_diag_posSemidef {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal ![a, b]).PosSemidef :=
  PosSemidef.diagonal fun i ↦ by fin_cases i <;> [exact ha; exact hb]

/-- Explicit `(2, 2, 1)` witness attaining equality in the Silvester–Wathen upper bound on
negative eigenvalues (Section 2.3). -/
theorem tightness_unprec_neg_upper {μA σB σC μD μE : ℝ} (hμA : 0 < μA) (hσB : 0 < σB)
    (hμD : 0 ≤ μD) (hμE : 0 ≤ μE) (hC : 0 < μE + σC ^ 2 / (μD + σB ^ 2 / μA)) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (E : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef),
      D.PosSemidef ∧ E.PosSemidef ∧ (schur1 A B D).PosDef ∧ (schur2 A B C D E).PosDef ∧
      let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
      maxEig hAs = μA ∧ minSing B = σB ∧
      (maxEig hAs - Real.sqrt (maxEig hAs ^ 2 + 4 * minSing B ^ 2)) / 2 ∈
        spectrum ℝ (saddleK A B C D E) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ ↦ μA
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ ↦ σB
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ ↦ ![0, σC]
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, μD]
  let E : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![μE]
  have hs1 : 0 < μD + σB ^ 2 / μA := by positivity
  have hS1_eq : schur1 A B D = diagonal ![σB ^ 2 / μA, μD + σB ^ 2 / μA] := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] using
      finTwo_schur1_diag μA σB ![0, μD] hμA.ne'
  have hS₂ : (schur2 A B C D E).PosDef := by
    rw [show schur2 A B C D E = diagonal ![μE + σC ^ 2 / (μD + σB ^ 2 / μA)] by
      rw [schur2_def, hS1_eq, finTwo_diag_inv (div_pos (sq_pos_of_pos hσB) hμA).ne' hs1.ne']
      ext i j; fin_cases i; fin_cases j
      simp [E, C, Matrix.mul_apply, div_eq_mul_inv, Function.swap]; ring]
    exact PosDef.diagonal fun i ↦ by fin_cases i; exact hC
  let lam := (μA - Real.sqrt (μA ^ 2 + 4 * σB ^ 2)) / 2
  have hlam_sq : lam ^ 2 = μA * lam + σB ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ μA ^ 2 + 4 * σB ^ 2 by positivity); dsimp only [lam]; nlinarith
  let v : (Fin 2 ⊕ Fin 2) ⊕ Fin 1 → ℝ := vec3 ![lam, 0] ![σB, 0] 0
  have hv0 : v ≠ 0 := fun h ↦ hσB.ne' (by simpa [v] using congrFun h (Sum.inl (Sum.inr 0)))
  have hv : saddleK A B C D E *ᵥ v = lam • v := by
    dsimp only [v]; rw [saddleK_mulVec_vec3, vec3_smul, vec3_ext_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [A, B]; nlinarith [hlam_sq]
    · ext i
      simp only [B, D, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
        mulVec_zero, Pi.zero_apply, add_zero]
      fin_cases i <;> simp; ring
    · ext i; fin_cases i; simp [C]
  have hAe := (scalar_diag_eig (rfl : A = _)).2
  have hBs : minSing B = σB := (scalar_diag_sing (rfl : B = _)).1.trans (abs_of_nonneg hσB.le)
  refine ⟨A, B, C, D, E, PosDef.diagonal fun _ ↦ hμA, finTwo_diag_posSemidef le_rfl hμD,
    PosSemidef.diagonal fun i ↦ by fin_cases i; exact hμE,
    by rw [hS1_eq]; exact finTwo_diag_posDef (div_pos (sq_pos_of_pos hσB) hμA) hs1, hS₂,
    hAe, hBs, ?_⟩
  rw [hAe, hBs]; exact (mem_spectrum_iff_exists_mulVec_eq_smul).mpr ⟨v, hv0, hv⟩

/-- Explicit `(2, 2, 2)` witness attaining equality in the lower positive bound `p⁺_min` of
`unprecPolyP` (Section 2.3). -/
theorem tightness_unprec_pos_lower {μA σB σC μD μE : ℝ} (hμA : 0 < μA) (hσB : 0 ≤ σB)
    (hσC : 0 < σC) (hμD : 0 ≤ μD) (hμE : 0 ≤ μE) (hS : 0 < μD + σB ^ 2 / μA) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (E : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (hD : D.PosSemidef),
      E.PosSemidef ∧ (schur1 A B D).PosDef ∧ (schur2 A B C D E).PosDef ∧
      let hAs := isHermitian_iff_isSymm.mp hA.isHermitian
      let hDs := isHermitian_iff_isSymm.mp hD.isHermitian
      minEig hAs = μA ∧ maxSing B = σB ∧ minSing C = σC ∧ maxEig hDs = μD ∧
      cubicMidRoot (minEig hAs) (maxSing B) (minSing C) (maxEig hDs) 0 ∈
        spectrum ℝ (saddleK A B C D E) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ ↦ μA
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ ↦ σB
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ ↦ σC
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ ↦ μD
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, μE]; let s1 := μD + σB ^ 2 / μA
  have hS1_eq : schur1 A B D = diagonal ![s1, s1] := finTwo_schur1_diag μA σB _ hμA.ne'
  have hS₂ : (schur2 A B C D E).PosDef := by
    rw [show schur2 A B C D E = diagonal ![σC ^ 2 / s1, μE + σC ^ 2 / s1] by
      rw [schur2_def, hS1_eq, finTwo_diag_inv hS.ne' hS.ne']
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, C, div_eq_mul_inv] <;> ring]
    exact finTwo_diag_posDef (div_pos (sq_pos_of_pos hσC) hS)
      (add_pos_of_nonneg_of_pos hμE (div_pos (sq_pos_of_pos hσC) hS))
  let lam := cubicMidRoot μA σB σC μD 0
  obtain ⟨w, hw0, hw⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul).mp
    (show lam ∈ spectrum ℝ (tripleMat μA σB σC μD 0) by
      rw [mem_spectrum_iff_isRoot_charpoly, charpoly_tripleMat, IsRoot,
        cubicPoly_eval_cubicMidRoot])
  let v : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ := vec3 ![w 0, 0] ![w 1, 0] ![w 2, 0]
  have hv0 : v ≠ 0 := fun h0 ↦ hw0 <| funext fun
    | 0 => by simpa [v] using congrFun h0 (Sum.inl (Sum.inl 0))
    | 1 => by simpa [v] using congrFun h0 (Sum.inl (Sum.inr 0))
    | 2 => by simpa [v] using congrFun h0 (Sum.inr 0)
  have hw0' := congrFun hw 0; have hw1' := congrFun hw 1; have hw2' := congrFun hw 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, tripleMat_apply, Fin.isValue, Pi.smul_apply,
    smul_eq_mul] at hw0' hw1' hw2'
  have hv : saddleK A B C D E *ᵥ v = lam • v := by
    dsimp only [v]; rw [saddleK_mulVec_vec3, vec3_smul, vec3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [A, B, C, D, E, mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have hAe := (scalar_diag_eig (rfl : A = _)).1; have hDe := (scalar_diag_eig (rfl : D = _)).2
  have hBs : maxSing B = σB := (scalar_diag_sing (rfl : B = _)).2.trans (abs_of_nonneg hσB)
  have hCs : minSing C = σC := (scalar_diag_sing (rfl : C = _)).1.trans (abs_of_nonneg hσC.le)
  refine ⟨A, B, C, D, E, PosDef.diagonal fun _ ↦ hμA, PosSemidef.diagonal fun _ ↦ hμD,
    finTwo_diag_posSemidef le_rfl hμE, by rw [hS1_eq]; exact finTwo_diag_posDef hS hS,
    hS₂, hAe, hBs, hCs, hDe, ?_⟩
  rw [hAe, hBs, hCs, hDe]; exact (mem_spectrum_iff_exists_mulVec_eq_smul).mpr ⟨v, hv0, hv⟩

end Papers.arxiv_2110_13328
