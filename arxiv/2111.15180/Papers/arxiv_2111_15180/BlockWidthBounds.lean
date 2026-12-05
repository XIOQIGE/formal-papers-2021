module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee,
   "Eigenvalue inequalities for positive block matrices with the inradius of the numerical
   range", arXiv:2111.15180, https://arxiv.org/abs/2111.15180. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EllipticalRangeWidth
public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Sqrt
public import Mathlib.Data.Matrix.Block

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Positive Block Matrix Norm and Boundary Eigenvalue Bounds

This module formalizes the foundational block-matrix bounds from Section 1 and the $j = n - 1$
Weyl boundary case of Jean-Christophe Bourin and Eun-Young Lee, *Eigenvalue inequalities for
positive block matrices with the inradius of the numerical range* (`arXiv:2111.15180v1`):

1. **Bourin–Mhanna symmetric norm and operator norm inequalities** (Theorem 1.1): for every
   positive semidefinite $2 \times 2$ block matrix $M = \begin{bmatrix} A & X \\ X^* & B
   \end{bmatrix}$ with $A, X, B \in M_n(\mathbb{C})$ and numerical-range width $\omega = \omega(X)$,
   $$\|M\| \le \|A + B + \omega I_n\|$$
   for every unitarily invariant norm $\|\cdot\|$ (`bourin_mhanna_unitarilyInvariantSeminorm`) and
   in particular for the Euclidean operator norm (`bourin_mhanna_l2_opNorm`).
2. **Sharpness witness** (Section 1 display): for $a, b \ge 0$, the block matrix built from
   $A = \mathrm{diag}(a, b)$, $B = \mathrm{diag}(b, a)$, and $X = \begin{pmatrix} 0 & a \\ b & 0
   \end{pmatrix}$ is positive semidefinite and attains equality in the operator-norm Bourin–Mhanna
   inequality (`bourin_mhanna_equality_witness`).
3. **Bourin–Lee unitary decomposition and $j = n - 1$ Weyl bound** (Section 2): every positive
   semidefinite block matrix splits as
   $M = U \begin{bmatrix} A & 0 \\ 0 & 0 \end{bmatrix} U^* + V \begin{bmatrix} 0 & 0 \\ 0 & B
   \end{bmatrix} V^*$ for unitaries $U, V$ (`bourin_lee_block_unitary_decomp`), yielding
   $\lambda_{2n-1}(M) \le \lambda_n(A + B)$ (`eigenvalues₀_fromBlocks_last_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2111_15180

/-! ### Private Helpers: Square-Root Factorization and Directional Support -/

private def leftHalfMatrix {n : ℕ} (Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℂ :=
  fun i j ↦ Y i (Sum.inl j)

private def rightHalfMatrix {n : ℕ} (Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℂ :=
  fun i j ↦ Y i (Sum.inr j)

private lemma exists_sqrt_block_factors {n : ℕ} {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ (C D : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ),
      Cᴴ * C = A ∧ Dᴴ * D = B ∧ Cᴴ * D = X ∧ Dᴴ * C = Xᴴ ∧
      C * Cᴴ + D * Dᴴ = Matrix.fromBlocks A X Xᴴ B := by
  let M := Matrix.fromBlocks A X Xᴴ B
  let Y := CFC.sqrt M
  have hY_herm : Y.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hYY : Y * Y = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hYhY : Yᴴ * Y = M := by rwa [hY_herm.eq]
  have hYYh : Y * Yᴴ = M := by rwa [hY_herm.eq]
  refine ⟨leftHalfMatrix Y, rightHalfMatrix Y, ?_, ?_, ?_, ?_, ?_⟩
  · ext j₁ j₂
    have h := congr_fun (congr_fun hYhY (Sum.inl j₁)) (Sum.inl j₂)
    simpa [leftHalfMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
      Matrix.fromBlocks_apply₁₁] using h
  · ext j₁ j₂
    have h := congr_fun (congr_fun hYhY (Sum.inr j₁)) (Sum.inr j₂)
    simpa [rightHalfMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
      Matrix.fromBlocks_apply₂₂] using h
  · ext j₁ j₂
    have h := congr_fun (congr_fun hYhY (Sum.inl j₁)) (Sum.inr j₂)
    simpa [leftHalfMatrix, rightHalfMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
      Matrix.fromBlocks_apply₁₂] using h
  · ext j₁ j₂
    have h := congr_fun (congr_fun hYhY (Sum.inr j₁)) (Sum.inl j₂)
    simpa [leftHalfMatrix, rightHalfMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
      Matrix.fromBlocks_apply₂₁] using h
  · ext i₁ i₂
    have h := congr_fun (congr_fun hYYh i₁) i₂
    simpa [leftHalfMatrix, rightHalfMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type] using h

private lemma singularValues_adjoint_comp_self_eq_sq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (i : ℕ) :
    (LinearMap.adjoint T ∘ₗ T).singularValues i = T.singularValues i ^ 2 := by
  by_cases hi : i < Module.finrank 𝕜 E
  · let A := LinearMap.adjoint T ∘ₗ T
    have hAsym : A.IsSymmetric := T.isSymmetric_adjoint_comp_self
    have hsq : A.singularValues i ^ 2 = (T.singularValues i ^ 2) ^ 2 := by
      have h := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis T.rightSingularBasis
        (μ := fun j : Fin (Module.finrank 𝕜 E) ↦ (T.singularValues j ^ 2) ^ 2)
        (fun j₁ j₂ hj ↦ pow_le_pow_left₀ (sq_nonneg _)
          (T.sq_singularValues_antitone (Fin.val_fin_le.mpr hj)) 2)
        (fun j ↦ ?_) ⟨i, hi⟩
      · exact h
      · rw [hAsym.adjoint_eq, LinearMap.comp_apply, T.adjoint_comp_self_rightSingularBasis,
          map_smul, T.adjoint_comp_self_rightSingularBasis, smul_smul]
        norm_cast
        ring_nf
    exact (sq_eq_sq₀ (A.singularValues_nonneg _) (sq_nonneg _)).mp hsq
  · have h1 : (LinearMap.adjoint T ∘ₗ T).singularValues i = 0 :=
      LinearMap.singularValues_of_finrank_le _ (not_lt.mp hi)
    have h2 : T.singularValues i = 0 :=
      T.singularValues_of_finrank_le (not_lt.mp hi)
    simp [h1, h2]

private lemma kyFanSum_self_mul_conjTranspose_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Z : Matrix m n ℂ) (k : ℕ) :
    (Z * Zᴴ).toEuclideanLin.kyFanSum k = (Zᴴ * Z).toEuclideanLin.kyFanSum k := by
  simp only [LinearMap.kyFanSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := Z.toEuclideanLin
  have hadj : LinearMap.adjoint T = Zᴴ.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Z).symm
  have hZZh : (Z * Zᴴ).toEuclideanLin = LinearMap.adjoint (LinearMap.adjoint T) ∘ₗ
      LinearMap.adjoint T := by
    rw [LinearMap.adjoint_adjoint, hadj]
    ext x j
    simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hZhZ : (Zᴴ * Z).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    rw [hadj]
    ext x j
    simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hZZh, hZhZ, singularValues_adjoint_comp_self_eq_sq,
    singularValues_adjoint_comp_self_eq_sq, LinearMap.singularValues_adjoint]

private lemma star_dotProduct_mulVec_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ⟪v, A.toEuclideanLin v⟫_ℂ := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]

private lemma kyFanSum_le_of_posSemidef_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQP : (Q - P).PosSemidef) (k : ℕ) :
    P.toEuclideanLin.kyFanSum k ≤ Q.toEuclideanLin.kyFanSum k := by
  have hPpos : P.toEuclideanLin.IsPositive := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    refine ⟨hsym, fun x ↦ ?_⟩
    have hx := hP.dotProduct_mulVec_nonneg x.ofLp
    rw [star_dotProduct_mulVec_eq_inner, Complex.nonneg_iff, ← hsym x x] at hx
    exact hx.1
  let r := Module.finrank ℂ (LinearMap.range P.toEuclideanLin)
  have hr : min k r ≤ Module.finrank ℂ (EuclideanSpace ℂ ι) :=
    (min_le_right k r).trans (Submodule.finrank_le _)
  obtain ⟨v, hv, hsum⟩ := hPpos.exists_orthonormal_sum_re_inner_eq_kyFanSum hr
  rw [← P.toEuclideanLin.kyFanSum_min_finrank_range k, ← hsum]
  calc
    ∑ i : Fin (min k r), RCLike.re ⟪v i, P.toEuclideanLin (v i)⟫_ℂ
      ≤ ∑ i : Fin (min k r), RCLike.re ⟪v i, Q.toEuclideanLin (v i)⟫_ℂ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiff := hQP.dotProduct_mulVec_nonneg (v i).ofLp
        rw [star_dotProduct_mulVec_eq_inner, Complex.nonneg_iff] at hdiff
        have hre : 0 ≤ RCLike.re ⟪v i, (Q - P).toEuclideanLin (v i)⟫_ℂ := hdiff.1
        have hsub : (Q - P).toEuclideanLin (v i) =
            Q.toEuclideanLin (v i) - P.toEuclideanLin (v i) := by
          ext j
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [hsub, inner_sub_right, map_sub] at hre
        linarith
    _ ≤ Q.toEuclideanLin.kyFanSum (Fintype.card (Fin (min k r))) :=
        Q.toEuclideanLin.sum_re_inner_apply_le_kyFanSum v v hv hv
    _ ≤ Q.toEuclideanLin.kyFanSum k := by
        rw [Fintype.card_fin]
        exact Q.toEuclideanLin.kyFanSum_mono (min_le_left k r)

private lemma posSemidef_smul_one_sub_of_re_inner_le {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {M : ℝ}
    (hM : ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 → RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ ≤ M) :
    (((M : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).PosSemidef := by
  have hherm : (((M : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hH
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x ↦ ?_⟩
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hinner_eq :=
    star_dotProduct_mulVec_eq_inner (((M : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H) v
  rw [hinner_eq]
  have hreal : (⟪v, (((M : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).toEuclideanLin v⟫_ℂ).im =
      0 := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hherm
    have hconj := inner_conj_symm (𝕜 := ℂ)
      ((((M : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).toEuclideanLin v) v
    rw [hsym v v] at hconj
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_, hreal.symm⟩
  have hlin : (((M : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).toEuclideanLin v =
      ((M : ℝ) : ℂ) • v - H.toEuclideanLin v := by
    ext j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec]
  rw [hlin, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg, ge_iff_le]
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hnpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : EuclideanSpace ℂ (Fin n) := ‖v‖⁻¹ • v
    have hw1 : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
    have hwle : RCLike.re ⟪w, H.toEuclideanLin w⟫_ℂ ≤ M := hM w hw1
    have hscale : RCLike.re ⟪v, H.toEuclideanLin v⟫_ℂ =
        ‖v‖ ^ 2 * RCLike.re ⟪w, H.toEuclideanLin w⟫_ℂ := by
      have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hnpos.ne']
      conv_lhs => rw [hv_eq]
      rw [map_smul, inner_smul_left, inner_smul_right]
      simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hmul : ‖v‖ ^ 2 * RCLike.re ⟪w, H.toEuclideanLin w⟫_ℂ ≤ ‖v‖ ^ 2 * M :=
      mul_le_mul_of_nonneg_left hwle (sq_nonneg _)
    rw [RCLike.re_to_complex] at hscale
    rw [← Complex.ofReal_pow, Complex.ofReal_re, hscale, mul_comm M]
    exact hmul

private noncomputable def hermitianOrthonormalBasisFin {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card (Fin n))) ℂ (EuclideanSpace ℂ (Fin n)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace

private lemma hermitianOrthonormalBasisFin_apply {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card (Fin n))) :
    H.toEuclideanLin (hermitianOrthonormalBasisFin hH j) =
      ((hH.eigenvalues₀ j : ℝ) : ℂ) • hermitianOrthonormalBasisFin hH j := by
  simp only [hermitianOrthonormalBasisFin, Matrix.IsHermitian.eigenvalues₀]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis
    finrank_euclideanSpace j

private lemma singularValues_hermitian_add_smul_one {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {c : ℝ}
    (hHc : (H + ((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef) (i : ℕ) :
    (H + ((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin.singularValues i =
      if hi : i < Fintype.card (Fin n) then hH.eigenvalues₀ ⟨i, hi⟩ + c else 0 := by
  let S := H + ((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  by_cases hi : i < Fintype.card (Fin n)
  · simp only [hi, ↓reduceDIte]
    let e := hermitianOrthonormalBasisFin hH
    have heig (j : Fin (Fintype.card (Fin n))) : S.toEuclideanLin (e j) =
        (((hH.eigenvalues₀ j + c : ℝ)) : ℂ) • e j := by
      have hHj := hermitianOrthonormalBasisFin_apply hH j
      have hSlin : S.toEuclideanLin (e j) = H.toEuclideanLin (e j) + ((c : ℝ) : ℂ) • e j := by
        ext r
        simp [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec]
      rw [hSlin, hHj, ← add_smul]
      push_cast
      rfl
    have hnonneg (j : Fin (Fintype.card (Fin n))) : 0 ≤ hH.eigenvalues₀ j + c := by
      have hpos := hHc.dotProduct_mulVec_nonneg (e j).ofLp
      rw [star_dotProduct_mulVec_eq_inner, Complex.nonneg_iff] at hpos
      have hre : 0 ≤ RCLike.re ⟪e j, S.toEuclideanLin (e j)⟫_ℂ := hpos.1
      rw [heig j, inner_smul_right, inner_self_eq_norm_sq_to_K, e.norm_eq_one j] at hre
      simpa using hre
    have hanti : Antitone fun j : Fin (Fintype.card (Fin n)) ↦ hH.eigenvalues₀ j + c := by
      intro j₁ j₂ hj
      dsimp only
      gcongr
      exact hH.eigenvalues₀_antitone hj
    have hanti2 : Antitone fun j : Fin (Fintype.card (Fin n)) ↦ (hH.eigenvalues₀ j + c) ^ 2 :=
      fun j₁ j₂ hj ↦ pow_le_pow_left₀ (hnonneg j₂) (hanti hj) 2
    have hsq : S.toEuclideanLin.singularValues i ^ 2 =
        (hH.eigenvalues₀ ⟨i, hi⟩ + c) ^ 2 := by
      have h := S.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti2
        (fun j ↦ ?_) ⟨i, hi⟩
      · exact h
      · rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hHc.isHermitian).adjoint_eq,
          LinearMap.comp_apply, heig j, map_smul, heig j, smul_smul]
        norm_cast
        ring_nf
        exact (algebraMap_smul ℂ _ _).symm
    exact (sq_eq_sq₀ (S.toEuclideanLin.singularValues_nonneg _) (hnonneg ⟨i, hi⟩)).mp hsq
  · simp only [hi, ↓reduceDIte]
    exact S.toEuclideanLin.singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using not_lt.mp hi)

private def inlIsometry (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) where
  toFun w := WithLp.toLp 2 (Sum.elim w.ofLp 0)
  map_add' w₁ w₂ := by
    ext i
    cases i <;> simp
  map_smul' c w := by
    ext i
    cases i <;> simp
  norm_map' w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

private lemma kyFanSum_fromBlocks_zero_zero_zero {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (Matrix.fromBlocks S 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toEuclideanLin.kyFanSum
        k = S.toEuclideanLin.kyFanSum k := by
  let J := inlIsometry n
  have hadj (v : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
      LinearMap.adjoint J.toLinearMap v = WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i)) := by
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    simp [J, inlIsometry, PiLp.inner_apply, Fintype.sum_sum_type]
  have hcomp :
      (Matrix.fromBlocks S 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toEuclideanLin =
        (J.toLinearMap ∘ₗ S.toEuclideanLin) ∘ₗ LinearMap.adjoint J.toLinearMap := by
    ext v i
    cases i with
    | inl j =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hadj]
      simp only [J, inlIsometry, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.fromBlocks_mulVec, Sum.elim_inl,
        Pi.add_apply]
      simp only [Matrix.zero_mulVec, Pi.zero_apply, add_zero]
      rfl
    | inr j =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hadj]
      simp [J, inlIsometry, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.fromBlocks_mulVec]
  simp only [LinearMap.kyFanSum_def, hcomp, LinearMap.singularValues_comp_adjoint_linearIsometry,
    LinearMap.singularValues_linearIsometry_comp]

private lemma kyFanSum_le_directionalWidth {n : ℕ} {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    (Matrix.fromBlocks A X Xᴴ B).toEuclideanLin.kyFanSum k ≤
      (A + B + ((Set.complexDirectionalWidth X.numericalRange (star u) : ℝ) : ℂ) •
        (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin.kyFanSum k := by
  rcases isEmpty_or_nonempty (Fin n) with hemp | hne_fin
  · have h0 : (Matrix.fromBlocks A X Xᴴ B).toEuclideanLin = 0 := Subsingleton.elim _ _
    rw [h0, LinearMap.kyFanSum_zero_left]
    exact LinearMap.kyFanSum_nonneg _ _
  obtain ⟨C, D, hCC, hDD, hCD, hDC, hM_split⟩ := exists_sqrt_block_factors hM
  let r2inv : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hr2_sq : r2inv * r2inv = ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [r2inv]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hr2_star : star r2inv = r2inv := by
    simp [r2inv]
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
  have hstaru_mul : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
  let Z₁ : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := r2inv • (C + u • D)
  let Z₂ : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := r2inv • (C - u • D)
  have hZ₁_mul_h : Z₁ * Z₁ᴴ = ((1 / 2 : ℝ) : ℂ) •
      (C * Cᴴ + star u • (C * Dᴴ) + u • (D * Cᴴ) + D * Dᴴ) := by
    dsimp only [Z₁]
    rw [Matrix.conjTranspose_smul, hr2_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr2_sq,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hu_mul, one_smul]
    congr 1
    abel
  have hZ₂_mul_h : Z₂ * Z₂ᴴ = ((1 / 2 : ℝ) : ℂ) •
      (C * Cᴴ - star u • (C * Dᴴ) - u • (D * Cᴴ) + D * Dᴴ) := by
    dsimp only [Z₂]
    rw [Matrix.conjTranspose_smul, hr2_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr2_sq,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hu_mul, one_smul]
    congr 1
    abel
  have hM_Z : Matrix.fromBlocks A X Xᴴ B = Z₁ * Z₁ᴴ + Z₂ * Z₂ᴴ := by
    rw [hZ₁_mul_h, hZ₂_mul_h, ← smul_add, ← hM_split]
    have hsum : (C * Cᴴ + star u • (C * Dᴴ) + u • (D * Cᴴ) + D * Dᴴ) +
        (C * Cᴴ - star u • (C * Dᴴ) - u • (D * Cᴴ) + D * Dᴴ) =
        (2 : ℂ) • (C * Cᴴ + D * Dᴴ) := by
      rw [two_smul]
      abel
    rw [hsum, smul_smul]
    norm_num
  let H₀ : Matrix (Fin n) (Fin n) ℂ := ((1 / 2 : ℝ) : ℂ) • (A + B)
  let K : Matrix (Fin n) (Fin n) ℂ := u • X + star u • Xᴴ
  have hZ₁_h_mul : Z₁ᴴ * Z₁ = H₀ + ((1 / 2 : ℝ) : ℂ) • K := by
    dsimp only [Z₁, H₀, K]
    rw [Matrix.conjTranspose_smul, hr2_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr2_sq,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hstaru_mul, one_smul, hCC, hCD, hDC, hDD, ← smul_add]
    congr 1
    abel
  have hZ₂_h_mul : Z₂ᴴ * Z₂ = H₀ - ((1 / 2 : ℝ) : ℂ) • K := by
    dsimp only [Z₂, H₀, K]
    rw [Matrix.conjTranspose_smul, hr2_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr2_sq,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hstaru_mul, one_smul, hCC, hCD, hDC, hDD, ← smul_sub]
    congr 1
    abel
  let Msup : ℝ := sSup ((fun z : ℂ ↦ (u * z).re) '' X.numericalRange)
  let Minf : ℝ := sInf ((fun z : ℂ ↦ (u * z).re) '' X.numericalRange)
  have hW_ne : X.numericalRange.Nonempty := Matrix.numericalRange_nonempty_iff.mpr hne_fin
  have hW_bd : Bornology.IsBounded X.numericalRange := (Matrix.isCompact_numericalRange X).isBounded
  have hdir_eq : Set.complexDirectionalWidth X.numericalRange (star u) = Msup - Minf := by
    rw [Set.complexDirectionalWidth_of_nonempty_isBounded hW_ne hW_bd]
    simp [Msup, Minf]
  have hK_herm : K.IsHermitian := by
    dsimp only [K]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_star, add_comm]
  have hK_quad (x : EuclideanSpace ℂ (Fin n)) :
      RCLike.re ⟪x, K.toEuclideanLin x⟫_ℂ = 2 * (u * ⟪x, X.toEuclideanLin x⟫_ℂ).re := by
    have hKlin : K.toEuclideanLin x = u • X.toEuclideanLin x + star u • Xᴴ.toEuclideanLin x := by
      ext j
      simp [K, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hadj_x : ⟪x, Xᴴ.toEuclideanLin x⟫_ℂ = star ⟪x, X.toEuclideanLin x⟫_ℂ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      simp only [Complex.star_def, inner_conj_symm]
    rw [hKlin, inner_add_right, inner_smul_right, inner_smul_right, hadj_x,
      RCLike.re_to_complex, Complex.add_re]
    have hconj_re : (star u * star ⟪x, X.toEuclideanLin x⟫_ℂ).re =
        (u * ⟪x, X.toEuclideanLin x⟫_ℂ).re := by
      rw [mul_comm (star u), ← star_mul, Complex.star_def, Complex.conj_re]
    rw [hconj_re]
    ring
  have hmem_W (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) :
      ⟪x, X.toEuclideanLin x⟫_ℂ ∈ X.numericalRange := by
    rw [Matrix.mem_numericalRange_iff]
    exact ⟨x, hx, rfl⟩
  have hb_above : BddAbove ((fun z : ℂ ↦ (u * z).re) '' X.numericalRange) := by
    obtain ⟨R, hR⟩ := hW_bd.subset_closedBall (0 : ℂ)
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
    calc
      (u * z).re ≤ ‖u * z‖ := Complex.re_le_norm _
      _ = ‖z‖ := by rw [norm_mul, hu, one_mul]
      _ ≤ max R 0 := hzR
  have hb_below : BddBelow ((fun z : ℂ ↦ (u * z).re) '' X.numericalRange) := by
    obtain ⟨R, hR⟩ := hW_bd.subset_closedBall (0 : ℂ)
    refine ⟨-(max R 0), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
    have hnorm : ‖u * z‖ ≤ max R 0 := by rwa [norm_mul, hu, one_mul]
    exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)
  have hP₁_psd : (((1 / 2 : ℝ) : ℂ) •
      (((2 * Msup : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - K)).PosSemidef := by
    rw [Complex.coe_smul]
    refine Matrix.PosSemidef.smul ?_ (by positivity)
    refine posSemidef_smul_one_sub_of_re_inner_le hK_herm fun x hx ↦ ?_
    rw [hK_quad x]
    have hle : (u * ⟪x, X.toEuclideanLin x⟫_ℂ).re ≤ Msup :=
      le_csSup hb_above ⟨_, hmem_W x hx, rfl⟩
    linarith
  have hP₂_psd : (((1 / 2 : ℝ) : ℂ) •
      ((((-2 * Minf : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) - (-K))).PosSemidef := by
    rw [Complex.coe_smul]
    refine Matrix.PosSemidef.smul ?_ (by positivity)
    refine posSemidef_smul_one_sub_of_re_inner_le hK_herm.neg fun x hx ↦ ?_
    have hneg_lin : (-K).toEuclideanLin x = -K.toEuclideanLin x := by
      ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hneg_lin, inner_neg_right, map_neg, hK_quad x]
    have hge : Minf ≤ (u * ⟪x, X.toEuclideanLin x⟫_ℂ).re :=
      csInf_le hb_below ⟨_, hmem_W x hx, rfl⟩
    linarith
  let Q₁ : Matrix (Fin n) (Fin n) ℂ := H₀ + ((Msup : ℝ) : ℂ) • 1
  let Q₂ : Matrix (Fin n) (Fin n) ℂ := H₀ + ((-Minf : ℝ) : ℂ) • 1
  have hQ₁_sub : Q₁ - Z₁ᴴ * Z₁ =
      ((1 / 2 : ℝ) : ℂ) • (((2 * Msup : ℝ) : ℂ) • 1 - K) := by
    rw [hZ₁_h_mul]
    dsimp only [Q₁]
    have hsc : ((Msup : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        ((1 / 2 : ℝ) : ℂ) • (((2 * Msup : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rw [hsc]
    calc
      H₀ + ((1 / 2 : ℝ) : ℂ) • (((2 * Msup : ℝ) : ℂ) • 1) -
          (H₀ + ((1 / 2 : ℝ) : ℂ) • K)
        = ((1 / 2 : ℝ) : ℂ) • (((2 * Msup : ℝ) : ℂ) • 1) - ((1 / 2 : ℝ) : ℂ) • K := by abel
      _ = ((1 / 2 : ℝ) : ℂ) • (((2 * Msup : ℝ) : ℂ) • 1 - K) := (smul_sub _ _ _).symm
  have hQ₂_sub : Q₂ - Z₂ᴴ * Z₂ =
      ((1 / 2 : ℝ) : ℂ) • (((-2 * Minf : ℝ) : ℂ) • 1 - (-K)) := by
    rw [hZ₂_h_mul]
    dsimp only [Q₂]
    have hsc : ((-Minf : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        ((1 / 2 : ℝ) : ℂ) • (((-2 * Minf : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rw [hsc]
    calc
      H₀ + ((1 / 2 : ℝ) : ℂ) • (((-2 * Minf : ℝ) : ℂ) • 1) -
          (H₀ - ((1 / 2 : ℝ) : ℂ) • K)
        = ((1 / 2 : ℝ) : ℂ) • (((-2 * Minf : ℝ) : ℂ) • 1) -
            ((1 / 2 : ℝ) : ℂ) • (-K) := by
          rw [smul_neg]
          abel
      _ = ((1 / 2 : ℝ) : ℂ) • (((-2 * Minf : ℝ) : ℂ) • 1 - (-K)) := (smul_sub _ _ _).symm
  have hQ₁_psd : Q₁.PosSemidef := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self Z₁).add (hQ₁_sub ▸ hP₁_psd)
    simpa [add_sub_cancel] using h
  have hQ₂_psd : Q₂.PosSemidef := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self Z₂).add (hQ₂_sub ▸ hP₂_psd)
    simpa [add_sub_cancel] using h
  have hA_psd : A.PosSemidef := hCC ▸ Matrix.posSemidef_conjTranspose_mul_self C
  have hB_psd : B.PosSemidef := hDD ▸ Matrix.posSemidef_conjTranspose_mul_self D
  have hAB_herm : (A + B).IsHermitian := hA_psd.isHermitian.add hB_psd.isHermitian
  have hH₀_herm : H₀.IsHermitian := by
    dsimp only [H₀]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hAB_herm.eq]
  have hQ_sum_kyFan : Q₁.toEuclideanLin.kyFanSum k + Q₂.toEuclideanLin.kyFanSum k =
      (A + B + ((Msup - Minf : ℝ) : ℂ) • 1).toEuclideanLin.kyFanSum k := by
    have hAB_psd : (A + B + ((Msup - Minf : ℝ) : ℂ) • 1).PosSemidef := by
      refine (hA_psd.add hB_psd).add ?_
      rw [← hdir_eq, Complex.coe_smul]
      exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
        (Set.complexDirectionalWidth_nonneg _ _)
    simp only [LinearMap.kyFanSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [singularValues_hermitian_add_smul_one hH₀_herm hQ₁_psd i,
      singularValues_hermitian_add_smul_one hH₀_herm hQ₂_psd i,
      singularValues_hermitian_add_smul_one hAB_herm hAB_psd i]
    split_ifs with hi
    · have heig2 : hAB_herm.eigenvalues₀ ⟨i, hi⟩ = 2 * hH₀_herm.eigenvalues₀ ⟨i, hi⟩ := by
        let e := hermitianOrthonormalBasisFin hH₀_herm
        have hAB_eq : A + B = (2 : ℂ) • H₀ := by
          dsimp only [H₀]
          rw [smul_smul]
          norm_num
        have heig_AB (j : Fin (Fintype.card (Fin n))) : (A + B).toEuclideanLin (e j) =
            (((2 * hH₀_herm.eigenvalues₀ j : ℝ)) : ℂ) • e j := by
          have hH₀j := hermitianOrthonormalBasisFin_apply hH₀_herm j
          have hlin : (A + B).toEuclideanLin (e j) = (2 : ℂ) • H₀.toEuclideanLin (e j) := by
            ext r; simp [hAB_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          rw [hlin, hH₀j, smul_smul]
          push_cast
          rfl
        have hanti2 : Antitone fun j : Fin (Fintype.card (Fin n)) ↦ 2 * hH₀_herm.eigenvalues₀ j :=
          fun j₁ j₂ hj ↦ mul_le_mul_of_nonneg_left (hH₀_herm.eigenvalues₀_antitone hj) zero_le_two
        have hfun :=
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAB_herm).eigenvalues_eq_of_eigenbasis
            finrank_euclideanSpace e hanti2 heig_AB
        have hval := congr_fun hfun ⟨i, hi⟩
        simpa only [Matrix.IsHermitian.eigenvalues₀] using hval
      rw [heig2]
      ring
    · simp
  rw [hdir_eq, ← hQ_sum_kyFan, hM_Z, map_add]
  calc
    ((Z₁ * Z₁ᴴ).toEuclideanLin + (Z₂ * Z₂ᴴ).toEuclideanLin).kyFanSum k
      ≤ (Z₁ * Z₁ᴴ).toEuclideanLin.kyFanSum k + (Z₂ * Z₂ᴴ).toEuclideanLin.kyFanSum k :=
        LinearMap.kyFanSum_add_le _ _ k
    _ = (Z₁ᴴ * Z₁).toEuclideanLin.kyFanSum k + (Z₂ᴴ * Z₂).toEuclideanLin.kyFanSum k := by
        rw [kyFanSum_self_mul_conjTranspose_eq Z₁ k, kyFanSum_self_mul_conjTranspose_eq Z₂ k]
    _ ≤ Q₁.toEuclideanLin.kyFanSum k + Q₂.toEuclideanLin.kyFanSum k :=
        add_le_add (kyFanSum_le_of_posSemidef_sub (Matrix.posSemidef_conjTranspose_mul_self Z₁)
          (hQ₁_sub ▸ hP₁_psd) k)
          (kyFanSum_le_of_posSemidef_sub (Matrix.posSemidef_conjTranspose_mul_self Z₂)
          (hQ₂_sub ▸ hP₂_psd) k)

private lemma posSemidef_l2_opNorm_eq_kyFanSum_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    ‖P‖ = P.toEuclideanLin.kyFanSum 1 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hP0 : P = 0 := Subsingleton.elim _ _
    simp [hP0]
  · rw [hP.l2_opNorm_eq_eigenvalues₀_zero, LinearMap.kyFanSum_def, Finset.range_one,
      Finset.sum_singleton]
    let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian).eigenvectorBasis
      finrank_euclideanSpace
    have heig (j : Fin (Fintype.card ι)) : P.toEuclideanLin (e j) =
        ((hP.isHermitian.eigenvalues₀ j : ℝ) : ℂ) • e j := by
      dsimp only [e, Matrix.IsHermitian.eigenvalues₀]
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian).apply_eigenvectorBasis
        finrank_euclideanSpace j
    have hsq : P.toEuclideanLin.singularValues 0 ^ 2 =
        hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ^ 2 := by
      have h := P.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
        (fun j₁ j₂ hj ↦ pow_le_pow_left₀ (hP.eigenvalues₀_nonneg j₂)
          (hP.isHermitian.eigenvalues₀_antitone hj) 2)
        (fun j ↦ ?_) ⟨0, Fintype.card_pos⟩
      · exact h
      · rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian).adjoint_eq,
          LinearMap.comp_apply, heig j, map_smul, heig j, smul_smul]
        norm_cast
        ring_nf
        exact (algebraMap_smul ℂ _ _).symm
    exact (sq_eq_sq₀ (P.toEuclideanLin.singularValues_nonneg _)
      (hP.eigenvalues₀_nonneg _)).mp hsq |>.symm

/-! ### Section 1: Bourin–Mhanna Block Matrix Inequalities -/

/-- **Theorem 1.1 (Bourin–Mhanna, unitarily invariant norm form)**: for any positive semidefinite
block matrix `fromBlocks A X Xᴴ B` in `M_{2n}(ℂ)` with numerical-range width
`ω = X.numericalRangeWidth`, every unitarily invariant seminorm satisfies
`N (fromBlocks A X Xᴴ B) ≤ N (fromBlocks (A + B + ω • 1) 0 0 0)`. -/
theorem bourin_mhanna_unitarilyInvariantSeminorm {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n ⊕ Fin n)) (EuclideanSpace ℂ (Fin n ⊕ Fin n))) :
    N (Matrix.fromBlocks A X Xᴴ B).toEuclideanLin ≤
      N (Matrix.fromBlocks (A + B + X.numericalRangeWidth • (1 : Matrix (Fin n) (Fin n) ℂ))
        0 0 0).toEuclideanLin := by
  refine N.map_le_of_kyFanSum_le fun k ↦ ?_
  rw [kyFanSum_fromBlocks_zero_zero_zero]
  rcases isEmpty_or_nonempty (Fin n) with hemp | hne_fin
  · have h0 : (Matrix.fromBlocks A X Xᴴ B).toEuclideanLin = 0 := Subsingleton.elim _ _
    rw [h0, LinearMap.kyFanSum_zero_left]
    exact LinearMap.kyFanSum_nonneg _ _
  obtain ⟨C, D, hCC, hDD, -, -, -⟩ := exists_sqrt_block_factors hM
  have hAB_psd : (A + B).PosSemidef :=
    (hCC ▸ Matrix.posSemidef_conjTranspose_mul_self C).add
      (hDD ▸ Matrix.posSemidef_conjTranspose_mul_self D)
  have hAB_herm : (A + B).IsHermitian := hAB_psd.isHermitian
  let s : Finset ℕ := (Finset.range k).filter (· < Fintype.card (Fin n))
  have h_aff (w : ℝ) (hw : 0 ≤ w) :
      (A + B + ((w : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin.kyFanSum k =
        (∑ i ∈ s, if hi : i < Fintype.card (Fin n) then hAB_herm.eigenvalues₀ ⟨i, hi⟩ else 0) +
          (s.card : ℝ) * w := by
    have hpsd : (A + B + ((w : ℝ) : ℂ) • 1).PosSemidef :=
      hAB_psd.add (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by exact_mod_cast hw))
    rw [LinearMap.kyFanSum_def]
    have hfilt : ∑ i ∈ Finset.range k,
        (A + B + ((w : ℝ) : ℂ) • 1).toEuclideanLin.singularValues i =
        ∑ i ∈ s, (A + B + ((w : ℝ) : ℂ) • 1).toEuclideanLin.singularValues i := by
      symm
      refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
      by_contra! hge
      rw [singularValues_hermitian_add_smul_one hAB_herm hpsd i,
        dite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hge))] at hne
      exact absurd rfl hne
    rw [hfilt]
    have hterm : ∑ i ∈ s, (A + B + ((w : ℝ) : ℂ) • 1).toEuclideanLin.singularValues i =
        ∑ i ∈ s, ((if hi : i < Fintype.card (Fin n) then hAB_herm.eigenvalues₀ ⟨i, hi⟩ else 0) +
          w) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < Fintype.card (Fin n) := (Finset.mem_filter.mp hi).2
      rw [singularValues_hermitian_add_smul_one hAB_herm hpsd i]
      simp only [hlt, ↓reduceDIte]
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hW_ne : X.numericalRange.Nonempty := Matrix.numericalRange_nonempty_iff.mpr hne_fin
  have hW_bd : Bornology.IsBounded X.numericalRange := (Matrix.isCompact_numericalRange X).isBounded
  have hw_nonneg : 0 ≤ X.numericalRangeWidth := X.numericalRangeWidth_nonneg
  have hLHS_goal :
      (A + B + X.numericalRangeWidth • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin.kyFanSum k =
        (∑ i ∈ s, if hi : i < Fintype.card (Fin n) then hAB_herm.eigenvalues₀ ⟨i, hi⟩ else 0) +
          (s.card : ℝ) * X.numericalRangeWidth := by
    simpa [Complex.real_smul] using h_aff X.numericalRangeWidth hw_nonneg
  rw [hLHS_goal]
  rcases Nat.eq_zero_or_pos s.card with hcard0 | hcard_pos
  · have h1 := kyFanSum_le_directionalWidth hM (u := 1) norm_one k
    rw [h_aff _ (Set.complexDirectionalWidth_nonneg _ _), hcard0] at h1
    simpa [hcard0] using h1
  · set C₀ := ∑ i ∈ s, if hi : i < Fintype.card (Fin n) then hAB_herm.eigenvalues₀ ⟨i, hi⟩ else 0
    have hcard_pos_r : (0 : ℝ) < s.card := Nat.cast_pos.mpr hcard_pos
    rw [← sub_le_iff_le_add', ← div_le_iff₀' hcard_pos_r]
    rw [Matrix.numericalRangeWidth_def, Set.complexWidth_def]
    simp only [hW_ne, hW_bd, and_self, ↓reduceIte]
    refine le_csInf ⟨Set.complexDirectionalWidth X.numericalRange 1, 1, norm_one, rfl⟩ ?_
    rintro w ⟨v, hv, rfl⟩
    have hdir := kyFanSum_le_directionalWidth hM (u := star v) (by simpa using hv) k
    rw [star_star, h_aff _ (Set.complexDirectionalWidth_nonneg _ _)] at hdir
    exact (div_le_iff₀' hcard_pos_r).mpr (by linarith)

/-- **Theorem 1.1 (Bourin–Mhanna, operator norm form)**: for any positive semidefinite block
matrix `fromBlocks A X Xᴴ B` in `M_{2n}(ℂ)`,
`‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B + X.numericalRangeWidth • 1‖`. -/
theorem bourin_mhanna_l2_opNorm {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ‖Matrix.fromBlocks A X Xᴴ B‖ ≤
      ‖A + B + X.numericalRangeWidth • (1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
  obtain ⟨C, D, hCC, hDD, -, -, -⟩ := exists_sqrt_block_factors hM
  have hS_psd : (A + B + X.numericalRangeWidth • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
    ((hCC ▸ Matrix.posSemidef_conjTranspose_mul_self C).add
      (hDD ▸ Matrix.posSemidef_conjTranspose_mul_self D)).add
      (Matrix.PosSemidef.smul Matrix.PosSemidef.one X.numericalRangeWidth_nonneg)
  rw [posSemidef_l2_opNorm_eq_kyFanSum_one hM, posSemidef_l2_opNorm_eq_kyFanSum_one hS_psd]
  let N := TauCeti.UnitarilyInvariantSeminorm.opNorm ℂ
    (EuclideanSpace ℂ (Fin n ⊕ Fin n)) (EuclideanSpace ℂ (Fin n ⊕ Fin n))
  have h := bourin_mhanna_unitarilyInvariantSeminorm hM N
  have hLHS : N (Matrix.fromBlocks A X Xᴴ B).toEuclideanLin =
      (Matrix.fromBlocks A X Xᴴ B).toEuclideanLin.kyFanSum 1 := by
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
    exact posSemidef_l2_opNorm_eq_kyFanSum_one hM
  have hRHS : N (Matrix.fromBlocks
      (A + B + X.numericalRangeWidth • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 0 0).toEuclideanLin =
      (Matrix.fromBlocks (A + B + X.numericalRangeWidth • (1 : Matrix (Fin n) (Fin n) ℂ))
        0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toEuclideanLin.kyFanSum 1 := by
    have hblk_psd : (Matrix.fromBlocks
        (A + B + X.numericalRangeWidth • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 0 0 :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
      · exact Matrix.IsHermitian.fromBlocks hS_psd.isHermitian (by simp) Matrix.isHermitian_zero
      · have hdot : star x ⬝ᵥ
            (Matrix.fromBlocks (A + B + X.numericalRangeWidth • 1) 0 0 0 *ᵥ x) =
            star (x ∘ Sum.inl) ⬝ᵥ ((A + B + X.numericalRangeWidth • 1) *ᵥ (x ∘ Sum.inl)) := by
          simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hdot]
        exact hS_psd.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
    exact posSemidef_l2_opNorm_eq_kyFanSum_one hblk_psd
  rw [hLHS, hRHS] at h
  rw [kyFanSum_fromBlocks_zero_zero_zero] at h
  exact h

/-! ### Section 1: Operator-Norm Equality Witness -/

private lemma norm_toEuclideanLin_apply_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm v

/-- **Equality witness in Theorem 1.1**: for nonnegative reals `a, b ≥ 0`, the block matrix built
from `A = diag(a, b)`, `B = diag(b, a)`, and `X = !![0, a; b, 0]` is positive semidefinite and
attains equality in the operator-norm Bourin–Mhanna inequality (both sides equal
`a + b + |a - b|`). -/
theorem bourin_mhanna_equality_witness (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(b : ℂ), (a : ℂ)]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), (a : ℂ); (b : ℂ), 0]
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
    ‖Matrix.fromBlocks A X Xᴴ B‖ =
      ‖A + B + X.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(b : ℂ), (a : ℂ)]
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), (a : ℂ); (b : ℂ), 0]
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks A X Xᴴ B
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ := fun i j ↦ match i, j with
    | Sum.inl 0, 0 => ((Real.sqrt a : ℝ) : ℂ)
    | Sum.inl 1, 1 => ((Real.sqrt b : ℝ) : ℂ)
    | Sum.inr 0, 1 => ((Real.sqrt b : ℝ) : ℂ)
    | Sum.inr 1, 0 => ((Real.sqrt a : ℝ) : ℂ)
    | _, _ => 0
  have hM_fac : M = L * Lᴴ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [M, L, A, B, X, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
  have hM_psd : M.PosSemidef := hM_fac ▸ Matrix.posSemidef_self_mul_conjTranspose L
  refine ⟨hM_psd, ?_⟩
  have hWidth : X.numericalRangeWidth = |a - b| := by
    have h1 := Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_fin_two X
    have h2 := Matrix.numericalRangeInradius_def X
    have h3 : X.numericalRangeInradius = |‖(b : ℂ)‖ - ‖(a : ℂ)‖| / 2 :=
      Matrix.numericalRangeInradius_fin_two_const_diag 0 (b : ℂ) (a : ℂ)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha,
      abs_sub_comm] at h3
    linarith
  let c : ℝ := a + b + |a - b|
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hRHS_mat : A + B + X.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hWidth]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, c, Complex.real_smul]; ring
  have hRHS_norm : ‖((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = c := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun v ↦ ?_
      have hlin : (((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin v =
          ((c : ℝ) : ℂ) • v := by
        ext j
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec]
      change ‖(((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin v‖ ≤ c * ‖v‖
      rw [hlin, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    · let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
      have he₀ : ‖e₀‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hvec := norm_toEuclideanLin_apply_le
        (((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) e₀
      have hlin : (((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin e₀ =
          ((c : ℝ) : ℂ) • e₀ := by
        ext j
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec]
      simp [norm_smul, Real.norm_of_nonneg hc_nn]
  rw [hRHS_mat, hRHS_norm]
  refine le_antisymm ?_ ?_
  · have hup := bourin_mhanna_l2_opNorm hM_psd
    rwa [hRHS_mat, hRHS_norm] at hup
  · let r2inv : ℝ := (Real.sqrt 2)⁻¹
    have hr2_sq : ‖r2inv‖ ^ 2 + ‖r2inv‖ ^ 2 = 1 := by
      dsimp only [r2inv]
      rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rcases le_total b a with hba | hab
    · have hc_eq : c = 2 * a := by
        dsimp only [c]
        rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        ring
      let v : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
        WithLp.toLp 2 (Sum.elim ![((r2inv : ℝ) : ℂ), 0] ![0, ((r2inv : ℝ) : ℂ)])
      have hv1 : ‖v‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        simp only [v, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.norm_real, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, zero_add, one_pow]
        exact hr2_sq
      have hMv : M.toEuclideanLin v = ((2 * a : ℝ) : ℂ) • v := by
        ext i
        fin_cases i <;>
          simp [M, A, B, X, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have hvec := norm_toEuclideanLin_apply_le M v
      rw [hMv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hv1,
        mul_one] at hvec
      linarith
    · have hc_eq : c = 2 * b := by
        dsimp only [c]
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      let v : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
        WithLp.toLp 2 (Sum.elim ![0, ((r2inv : ℝ) : ℂ)] ![((r2inv : ℝ) : ℂ), 0])
      have hv1 : ‖v‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        simp only [v, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.norm_real, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, zero_add, one_pow]
        exact hr2_sq
      have hMv : M.toEuclideanLin v = ((2 * b : ℝ) : ℂ) • v := by
        ext i
        fin_cases i <;>
          simp [M, A, B, X, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have hvec := norm_toEuclideanLin_apply_le M v
      rw [hMv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hv1,
        mul_one] at hvec
      linarith

/-! ### Section 2: Bourin–Lee Unitary Decomposition and Weyl `j = n - 1` Bound -/

private lemma exists_unitary_mul_fromBlocks_conjTranspose_mul_self {n : ℕ}
    (C : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ,
      C * Cᴴ = (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        Matrix.fromBlocks (Cᴴ * C) 0 0 0 *
        (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let b₂ := EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℂ
  let f : OrthonormalBasis (Fin (n + n)) ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) :=
    b₂.reindex finSumFinEquiv
  obtain ⟨U_lin, V_lin, hSVD⟩ := C.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U₀ : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ :=
    ⟨LinearMap.toMatrix b₂.toBasis b₂.toBasis U_lin.toLinearEquiv.toLinearMap,
      U_lin.toMatrix_mem_unitaryGroup b₂ b₂⟩
  let V₀ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨LinearMap.toMatrix e.toBasis e.toBasis V_lin.toLinearEquiv.toLinearMap,
      V_lin.toMatrix_mem_unitaryGroup e e⟩
  let σ : Fin n → ℂ := fun i ↦ (C.toEuclideanLin.singularValues i : ℂ)
  let S_blk : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := fun i j ↦ match i with
    | Sum.inl k => if k = j then σ j else 0
    | Sum.inr _ => 0
  have hC_fac : C = (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * S_blk *
      (V₀ : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin n ⊕ Fin n) ↦ v i)
      (congr_fun (congr_arg DFunLike.coe hSVD) (e j))
    have hV_ej : V_lin (e j) =
        ∑ k : Fin n, (V₀ : Matrix (Fin n) (Fin n) ℂ) k j • e k := by
      rw [← e.toBasis.sum_repr (V_lin (e j))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [V₀, LinearMap.toMatrix_apply]
    have hD_ek (k : Fin n) :
        Matrix.toLin e.toBasis f.toBasis
          (Matrix.of fun r (c : Fin n) ↦
            if (r : ℕ) = c then (C.toEuclideanLin.singularValues c : ℂ) else 0) (e k) =
          ∑ r : Fin n ⊕ Fin n, S_blk r k • b₂ r := by
      rw [Matrix.toLin_of_ite_val_eq_apply (d := fun c ↦ (C.toEuclideanLin.singularValues c : ℂ))]
      have hlt : (k : ℕ) < n + n := by omega
      simp only [hlt, ↓reduceDIte]
      have hfin : finSumFinEquiv.symm ⟨(k : ℕ), hlt⟩ = Sum.inl k := by
        apply finSumFinEquiv.injective
        ext
        simp
      simp only [f, OrthonormalBasis.coe_reindex, Function.comp_apply, hfin]
      rw [Finset.sum_eq_single (Sum.inl k)]
      · simp [S_blk, σ]
      · intro r _ hr
        cases r with
        | inl m =>
          have hmk : m ≠ k := fun h ↦ hr (congrArg Sum.inl h)
          simp [S_blk, hmk]
        | inr m => simp [S_blk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hU_br (r : Fin n ⊕ Fin n) :
        U_lin (b₂ r) =
          ∑ m : Fin n ⊕ Fin n, (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) m r • b₂ m := by
      rw [← b₂.toBasis.sum_repr (U_lin (b₂ r))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [U₀, LinearMap.toMatrix_apply]
    have hLHS : C.toEuclideanLin (e j) i = C i j := by
      change ∑ k : Fin n, C i k * (e j).ofLp k = C i j
      rw [Finset.sum_eq_single j]
      · simp [e, EuclideanSpace.basisFun_apply]
      · intro k _ hk
        simp [e, EuclideanSpace.basisFun_apply, hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hb₂_apply (m r : Fin n ⊕ Fin n) : (b₂ m).ofLp r = if m = r then 1 else 0 := by
      simp [b₂, EuclideanSpace.basisFun_apply, eq_comm]
    rw [hLHS] at h1
    change C i j = (U_lin (Matrix.toLin e.toBasis f.toBasis
      (Matrix.of fun r (c : Fin n) ↦
        if (r : ℕ) = c then (C.toEuclideanLin.singularValues c : ℂ) else 0)
      (V_lin (e j)))).ofLp i at h1
    rw [h1, hV_ej, map_sum]
    simp only [map_smul, hD_ek]
    have hU_sum_outer (g : Fin n → EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
        U_lin (∑ x : Fin n, g x) = ∑ x : Fin n, U_lin (g x) := by
      change U_lin.toLinearEquiv.toLinearMap (∑ x : Fin n, g x) =
        ∑ x : Fin n, U_lin.toLinearEquiv.toLinearMap (g x)
      rw [map_sum]
    have hU_smul (c : ℂ) (y : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
        U_lin (c • y) = c • U_lin y := by
      change U_lin.toLinearEquiv.toLinearMap (c • y) =
        c • U_lin.toLinearEquiv.toLinearMap y
      rw [map_smul]
    have hU_sum (x : Fin n) :
        U_lin (∑ r : Fin n ⊕ Fin n, S_blk r x • b₂ r) =
          ∑ r : Fin n ⊕ Fin n, S_blk r x • U_lin (b₂ r) := by
      change U_lin.toLinearEquiv.toLinearMap (∑ r : Fin n ⊕ Fin n, S_blk r x • b₂ r) =
        ∑ r : Fin n ⊕ Fin n, S_blk r x • U_lin.toLinearEquiv.toLinearMap (b₂ r)
      rw [map_sum]
      simp only [map_smul]
    simp only [hU_sum_outer, hU_smul, hU_sum, hU_br, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb₂_apply, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm (β := ℂ)]
    conv_rhs => rw [Finset.sum_comm (β := ℂ)]
    refine Finset.sum_congr (M := ℂ) (s₁ := (Finset.univ : Finset (Fin n ⊕ Fin n)))
      (s₂ := (Finset.univ : Finset (Fin n ⊕ Fin n))) rfl fun r _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) (s₁ := (Finset.univ : Finset (Fin n)))
      (s₂ := (Finset.univ : Finset (Fin n))) rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp only [hm, ↓reduceIte, mul_zero])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp only [↓reduceIte, mul_one]
    ring
  have hU₀_mul : (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U₀.2
  have hV₀_mul : (V₀ : Matrix (Fin n) (Fin n) ℂ) * V₀ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V₀.2
  let D_sq : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j ↦ star (σ j) * σ j
  have hS_left : S_blkᴴ * S_blk = D_sq := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.conjTranspose_apply]
    dsimp only [S_blk, D_sq]
    simp only [Matrix.diagonal_apply]
    rcases eq_or_ne j₁ j₂ with rfl | hne
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single j₁ (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = j₁
      · subst hk; simp [hne]
      · simp [hk]
  have hS_right : S_blk * S_blkᴴ = Matrix.fromBlocks D_sq 0 0 0 := by
    ext i₁ i₂
    cases i₁ with
    | inl k₁ =>
      cases i₂ with
      | inl k₂ =>
        rw [Matrix.mul_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.conjTranspose_apply]
        dsimp only [S_blk, D_sq]
        simp only [Matrix.diagonal_apply]
        rcases eq_or_ne k₁ k₂ with rfl | hne
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single k₁ (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
          simp [mul_comm]
        · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : k₁ = j
          · subst hj; simp [hne.symm]
          · simp [hj]
      | inr k₂ =>
        rw [Matrix.mul_apply]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.conjTranspose_apply]
        dsimp only [S_blk]
        simp
    | inr k₁ =>
      cases i₂ with
      | inl k₂ =>
        rw [Matrix.mul_apply]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply]
        dsimp only [S_blk]
        simp
      | inr k₂ =>
        rw [Matrix.mul_apply]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply]
        dsimp only [S_blk]
        simp
  have hChC : Cᴴ * C = (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * D_sq *
      (V₀ : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hC_fac]
    calc
      ((U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * S_blk *
          (V₀ : Matrix (Fin n) (Fin n) ℂ))ᴴ *
          ((U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * S_blk *
            (V₀ : Matrix (Fin n) (Fin n) ℂ))
        = (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            (S_blkᴴ * ((U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ *
              (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) * S_blk) *
            (V₀ : Matrix (Fin n) (Fin n) ℂ) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * D_sq * (V₀ : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hU₀_mul, Matrix.mul_one, hS_left]
  have hCCh : C * Cᴴ = (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      Matrix.fromBlocks D_sq 0 0 0 * (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
    rw [hC_fac]
    calc
      ((U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * S_blk *
          (V₀ : Matrix (Fin n) (Fin n) ℂ)) *
          ((U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * S_blk *
            (V₀ : Matrix (Fin n) (Fin n) ℂ))ᴴ
        = (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
            (S_blk * ((V₀ : Matrix (Fin n) (Fin n) ℂ) *
              (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) * S_blkᴴ) *
            (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.fromBlocks D_sq 0 0 0 *
            (U₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
            rw [hV₀_mul, Matrix.mul_one, hS_right]
  let W_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (V₀ : Matrix (Fin n) (Fin n) ℂ) 0 0 1
  have hW_mem : W_mat ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [W_mat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hV₀_mul, Matrix.fromBlocks_one]
  let W_V : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := ⟨W_mat, hW_mem⟩
  refine ⟨U₀ * W_V, ?_⟩
  have hW_conj : (W_V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      Matrix.fromBlocks (Cᴴ * C) 0 0 0 *
      (W_V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ = Matrix.fromBlocks D_sq 0 0 0 := by
    rw [hChC]
    change W_mat * Matrix.fromBlocks
        ((V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * D_sq * (V₀ : Matrix (Fin n) (Fin n) ℂ)) 0 0 0 *
      W_matᴴ = _
    dsimp only [W_mat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one]
    congr 1
    calc
      (V₀ : Matrix (Fin n) (Fin n) ℂ) *
          ((V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * D_sq * (V₀ : Matrix (Fin n) (Fin n) ℂ)) *
          (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ
        = ((V₀ : Matrix (Fin n) (Fin n) ℂ) * (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) * D_sq *
            ((V₀ : Matrix (Fin n) (Fin n) ℂ) * (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = D_sq := by rw [hV₀_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hCCh, ← hW_conj]
  simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Bourin–Lee unitary decomposition** (Section 2 display): every positive semidefinite
block matrix `fromBlocks A X Xᴴ B` in `M_{2n}(ℂ)` decomposes as
`U * fromBlocks A 0 0 0 * Uᴴ + V * fromBlocks 0 0 0 B * Vᴴ` for some unitary matrices `U, V`. -/
theorem bourin_lee_block_unitary_decomp {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ U V : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ,
      Matrix.fromBlocks A X Xᴴ B =
        (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.fromBlocks A 0 0 0 *
          (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ +
        (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.fromBlocks 0 0 0 B *
          (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
  obtain ⟨C, D, hCC, hDD, -, -, hM_split⟩ := exists_sqrt_block_factors hM
  obtain ⟨U, hU⟩ := exists_unitary_mul_fromBlocks_conjTranspose_mul_self C
  obtain ⟨V₁, hV₁⟩ := exists_unitary_mul_fromBlocks_conjTranspose_mul_self D
  let J_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 0 1 1 0
  have hJ_mem : J_mat ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [J_mat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  let J : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := ⟨J_mat, hJ_mem⟩
  have hJ_conj : J_mat * (Matrix.fromBlocks 0 0 0 B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      J_matᴴ = Matrix.fromBlocks B 0 0 0 := by
    dsimp only [J_mat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hJ_conj' : ((J : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) : Matrix _ _ ℂ) *
      (Matrix.fromBlocks 0 0 0 B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      ((J : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) : Matrix _ _ ℂ)ᴴ =
      Matrix.fromBlocks B 0 0 0 := hJ_conj
  refine ⟨U, V₁ * J, ?_⟩
  rw [← hM_split, hU, hCC, hV₁, hDD, ← hJ_conj']
  simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma eigenvalues₀_unitary_mul_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (U : Matrix.unitaryGroup ι ℂ)
    (hUHU : ((U : Matrix ι ι ℂ) * H * Uᴴ).IsHermitian) (k : Fin (Fintype.card ι)) :
    hUHU.eigenvalues₀ k = hH.eigenvalues₀ k := by
  let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace
  have h1 : (U : Matrix ι ι ℂ)ᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have h2 : (U : Matrix ι ι ℂ) * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  let eU : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := (U : Matrix ι ι ℂ).toEuclideanLin
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := (U : Matrix ι ι ℂ)ᴴ.toEuclideanLin
      left_inv := fun v ↦ by
        have hlin : ((U : Matrix ι ι ℂ)ᴴ * U).toEuclideanLin v = v := by simp [h1]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
      right_inv := fun v ↦ by
        have hlin : ((U : Matrix ι ι ℂ) * Uᴴ).toEuclideanLin v = v := by simp [h2]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hinner : ⟪(U : Matrix ι ι ℂ).toEuclideanLin v,
            (U : Matrix ι ι ℂ).toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
          rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          have hlin : ((U : Matrix ι ι ℂ)ᴴ * U).toEuclideanLin v = v := by simp [h1]
          have hcomp : (U : Matrix ι ι ℂ)ᴴ.toEuclideanLin
              ((U : Matrix ι ι ℂ).toEuclideanLin v) = v := by
            simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
          rw [hcomp]
        change ‖(U : Matrix ι ι ℂ).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner] }
  let e' : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) := e.map eU
  have heig (j : Fin (Fintype.card ι)) :
      ((U : Matrix ι ι ℂ) * H * Uᴴ).toEuclideanLin (e' j) =
        ((hH.eigenvalues₀ j : ℝ) : ℂ) • e' j := by
    have hHj : H.toEuclideanLin (e j) = ((hH.eigenvalues₀ j : ℝ) : ℂ) • e j :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis
        finrank_euclideanSpace j
    have he'_j : e' j = eU (e j) := e.map_apply eU j
    rw [he'_j]
    have hcomp : ((U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ).toEuclideanLin (eU (e j)) =
        eU (H.toEuclideanLin (e j)) := by
      change ((U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ).toEuclideanLin
          ((U : Matrix ι ι ℂ).toEuclideanLin (e j)) =
        (U : Matrix ι ι ℂ).toEuclideanLin (H.toEuclideanLin (e j))
      have hmul : ((U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ) * (U : Matrix ι ι ℂ) =
          (U : Matrix ι ι ℂ) * H := by
        calc
          ((U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ) * (U : Matrix ι ι ℂ)
            = (U : Matrix ι ι ℂ) * H * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by
                simp only [Matrix.mul_assoc]
          _ = (U : Matrix ι ι ℂ) * H := by rw [h1, Matrix.mul_one]
      have hlin :
          (((U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ) * (U : Matrix ι ι ℂ)).toEuclideanLin
            (e j) = ((U : Matrix ι ι ℂ) * H).toEuclideanLin (e j) := by rw [hmul]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
    rw [hcomp, hHj, map_smul]
  have hfun := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hUHU).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace e' hH.eigenvalues₀_antitone heig
  have hval := congr_fun hfun k
  simpa only [Matrix.IsHermitian.eigenvalues₀] using hval

private lemma eigenvalues₀_fromBlocks_left_of_posSemidef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef)
    (hS_blk : (Matrix.fromBlocks S 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).IsHermitian)
    (k : Fin (Fintype.card (Fin n))) :
    hS_blk.eigenvalues₀ ⟨k.1, by
      have h := k.isLt; simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢; omega⟩ =
      hS.isHermitian.eigenvalues₀ k := by
  have hk_lt : k.1 < n := by
    simpa [Fintype.card_fin] using k.isLt
  let eS := hermitianOrthonormalBasisFin hS.isHermitian
  let eStd := EuclideanSpace.basisFun (Fin n) ℂ
  let v : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n ⊕ Fin n) := fun i ↦ match i with
    | Sum.inl j => WithLp.toLp 2 (Sum.elim (eS (Fin.cast (Fintype.card_fin n).symm j)).ofLp 0)
    | Sum.inr j => WithLp.toLp 2 (Sum.elim 0 (eStd j).ofLp)
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    cases i₁ with
    | inl j₁ =>
      cases i₂ with
      | inl j₂ =>
        rcases eq_or_ne j₁ j₂ with rfl | hj
        · have h := orthonormal_iff_ite.mp eS.orthonormal
            (Fin.cast (Fintype.card_fin n).symm j₁) (Fin.cast (Fintype.card_fin n).symm j₁)
          simp only [↓reduceIte] at h
          simpa only [v, PiLp.inner_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, add_zero, ↓reduceIte] using h
        · have hj' : Fin.cast (Fintype.card_fin n).symm j₁ ≠
              Fin.cast (Fintype.card_fin n).symm j₂ := fun h' ↦ hj (Fin.cast_inj _ |>.mp h')
          have h := orthonormal_iff_ite.mp eS.orthonormal
            (Fin.cast (Fintype.card_fin n).symm j₁) (Fin.cast (Fintype.card_fin n).symm j₂)
          simp only [hj', ↓reduceIte] at h
          simpa only [v, hj, Sum.inl.injEq, PiLp.inner_apply, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero,
            add_zero, ↓reduceIte] using h
      | inr j₂ =>
        simp [v, PiLp.inner_apply, Fintype.sum_sum_type]
    | inr j₁ =>
      cases i₂ with
      | inl j₂ =>
        simp [v, PiLp.inner_apply, Fintype.sum_sum_type]
      | inr j₂ =>
        have h := orthonormal_iff_ite.mp eStd.orthonormal j₁ j₂
        simpa [v, PiLp.inner_apply, Fintype.sum_sum_type] using h
  have hfin_nn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) = n + n := by
    simp [finrank_euclideanSpace]
  let b : OrthonormalBasis (Fin (n + n)) ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) :=
    (OrthonormalBasis.mk hv_ortho (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [hfin_nn])).ge).reindex finSumFinEquiv
  let μ : Fin (n + n) → ℝ := fun r ↦ match finSumFinEquiv.symm r with
    | Sum.inl j => hS.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
    | Sum.inr _ => 0
  have hμ_anti : Antitone μ := by
    intro r₁ r₂ hr
    dsimp only [μ]
    rcases lt_or_ge r₁.1 n with h1 | h1 <;> rcases lt_or_ge r₂.1 n with h2 | h2
    · have he1 : finSumFinEquiv.symm r₁ = Sum.inl ⟨r₁.1, h1⟩ := by
        apply finSumFinEquiv.injective; ext; simp
      have he2 : finSumFinEquiv.symm r₂ = Sum.inl ⟨r₂.1, h2⟩ := by
        apply finSumFinEquiv.injective; ext; simp
      rw [he1, he2]
      exact hS.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hr)
    · have he1 : finSumFinEquiv.symm r₁ = Sum.inl ⟨r₁.1, h1⟩ := by
        apply finSumFinEquiv.injective; ext; simp
      have he2 : finSumFinEquiv.symm r₂ = Sum.inr ⟨r₂.1 - n, by omega⟩ := by
        apply finSumFinEquiv.injective; ext; rw [Equiv.apply_symm_apply]
        change r₂.1 = n + (r₂.1 - n); omega
      rw [he1, he2]
      exact hS.eigenvalues₀_nonneg _
    · omega
    · have he1 : finSumFinEquiv.symm r₁ = Sum.inr ⟨r₁.1 - n, by omega⟩ := by
        apply finSumFinEquiv.injective; ext; rw [Equiv.apply_symm_apply]
        change r₁.1 = n + (r₁.1 - n); omega
      have he2 : finSumFinEquiv.symm r₂ = Sum.inr ⟨r₂.1 - n, by omega⟩ := by
        apply finSumFinEquiv.injective; ext; rw [Equiv.apply_symm_apply]
        change r₂.1 = n + (r₂.1 - n); omega
      rw [he1, he2]
  have heig (r : Fin (n + n)) :
      (Matrix.fromBlocks S 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toEuclideanLin
        (b r) = ((μ r : ℝ) : ℂ) • b r := by
    have hb_apply : b r = v (finSumFinEquiv.symm r) := by
      simp [b]
    dsimp only [μ]
    rw [hb_apply]
    cases h : finSumFinEquiv.symm r with
    | inl j =>
      have hSj := hermitianOrthonormalBasisFin_apply hS.isHermitian
        (Fin.cast (Fintype.card_fin n).symm j)
      ext i
      cases i with
      | inl m =>
        have hm := congr_arg (fun w : EuclideanSpace ℂ (Fin n) ↦ w m) hSj
        simpa [eS, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec] using
          hm
      | inr m =>
        simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
    | inr j =>
      ext i
      cases i <;> simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
  have hfun := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_blk).eigenvalues_eq_of_eigenbasis
    hfin_nn b hμ_anti heig
  have hcast := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_blk).eigenvalues_cast
    finrank_euclideanSpace hfin_nn (by simp)
    ⟨k.1, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  have hval := congr_fun hfun ⟨k.1, by omega⟩
  have hidx : finSumFinEquiv.symm (⟨k.1, by omega⟩ : Fin (n + n)) =
      Sum.inl ⟨k.1, hk_lt⟩ := by
    apply finSumFinEquiv.injective
    ext
    simp
  have h_eq : hS_blk.eigenvalues₀
      ⟨k.1, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ = μ ⟨k.1, by omega⟩ := by
    simpa only [Matrix.IsHermitian.eigenvalues₀] using hcast.trans hval
  rw [h_eq]
  dsimp only [μ]
  rw [hidx]
  congr 1

/-- **Weyl boundary case `j = n - 1`** (Section 2 display): for `n ≥ 1` and a positive
semidefinite block matrix `fromBlocks A X Xᴴ B`, the `(2n - 1)`-st largest eigenvalue (0-indexed
`2 * (n - 1)`) is bounded above by the smallest eigenvalue of `A + B` (0-indexed `n - 1`). -/
theorem eigenvalues₀_fromBlocks_last_le {n : ℕ} (hn : 1 ≤ n)
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hAB : (A + B).IsHermitian) :
    hM.isHermitian.eigenvalues₀
        ⟨2 * (n - 1), by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ ≤
      hAB.eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ := by
  obtain ⟨C, D, hCC, hDD, -, -, -⟩ := exists_sqrt_block_factors hM
  have hA : A.PosSemidef := by
    rw [← hCC]
    exact Matrix.posSemidef_conjTranspose_mul_self C
  have hB : B.PosSemidef := by
    rw [← hDD]
    exact Matrix.posSemidef_conjTranspose_mul_self D
  obtain ⟨U, V, hdecomp⟩ := bourin_lee_block_unitary_decomp hM
  generalize hM₁_def :
    (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.fromBlocks A 0 0 0 *
      (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ = M₁
  generalize hM₂_def :
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.fromBlocks 0 0 0 B *
      (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ = M₂
  rw [hM₁_def, hM₂_def] at hdecomp
  have hA0_herm :
      (Matrix.fromBlocks A 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) Matrix.isHermitian_zero
  have h0B_herm :
      (Matrix.fromBlocks 0 0 0 B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero (by simp) hB.isHermitian
  have hM₁_herm : M₁.IsHermitian := by
    rw [← hM₁_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA0_herm.eq, Matrix.mul_assoc]
  have hM₂_herm : M₂.IsHermitian := by
    rw [← hM₂_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h0B_herm.eq, Matrix.mul_assoc]
  have hsum_herm : (M₁ + M₂).IsHermitian := hM₁_herm.add hM₂_herm
  have heig_congr : hM.isHermitian.eigenvalues₀
      ⟨2 * (n - 1), by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ =
      hsum_herm.eigenvalues₀
        ⟨2 * (n - 1), by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ := by
    simp only [Matrix.IsHermitian.eigenvalues₀]
    exact congr_fun ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvalues_congr
      (congrArg Matrix.toEuclideanLin hdecomp)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hsum_herm)
      finrank_euclideanSpace)
      ⟨2 * (n - 1), by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  let J_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 0 1 1 0
  have hJ_mem : J_mat ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [J_mat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  let J : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := ⟨J_mat, hJ_mem⟩
  have hB0_eq : (Matrix.fromBlocks 0 0 0 B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
      (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * Matrix.fromBlocks B 0 0 0 *
        (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ := by
    change Matrix.fromBlocks 0 0 0 B = J_mat * Matrix.fromBlocks B 0 0 0 * J_matᴴ
    dsimp only [J_mat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hB0_herm :
      (Matrix.fromBlocks B 0 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hB.isHermitian (by simp) Matrix.isHermitian_zero
  have h0B_herm' : ((J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      Matrix.fromBlocks B 0 0 0 *
      (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᴴ).IsHermitian := by
    rw [← hB0_eq]
    exact h0B_herm
  let idx_n : Fin (Fintype.card (Fin n ⊕ Fin n)) :=
    ⟨n - 1, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  let idx_2n : Fin (Fintype.card (Fin n ⊕ Fin n)) :=
    ⟨2 * (n - 1), by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  calc
    hM.isHermitian.eigenvalues₀ idx_2n
      = hsum_herm.eigenvalues₀ idx_2n := heig_congr
    _ ≤ hM₁_herm.eigenvalues₀ idx_n + hM₂_herm.eigenvalues₀ idx_n :=
        hM₁_herm.eigenvalues₀_add_le hM₂_herm (by dsimp only [idx_n, idx_2n]; omega)
    _ = hA0_herm.eigenvalues₀ idx_n + h0B_herm.eigenvalues₀ idx_n := by
        have hM₁_eig : hM₁_herm.eigenvalues₀ idx_n = hA0_herm.eigenvalues₀ idx_n := by
          subst hM₁_def
          exact eigenvalues₀_unitary_mul_mul_conjTranspose hA0_herm U hM₁_herm idx_n
        have hM₂_eig : hM₂_herm.eigenvalues₀ idx_n = h0B_herm.eigenvalues₀ idx_n := by
          subst hM₂_def
          exact eigenvalues₀_unitary_mul_mul_conjTranspose h0B_herm V hM₂_herm idx_n
        rw [hM₁_eig, hM₂_eig]
    _ = hA.isHermitian.eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ +
          hB.isHermitian.eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ := by
        have h0B_eq_eig : h0B_herm.eigenvalues₀ idx_n = h0B_herm'.eigenvalues₀ idx_n := by
          simp only [Matrix.IsHermitian.eigenvalues₀]
          exact congr_fun ((Matrix.isSymmetric_toEuclideanLin_iff.mpr h0B_herm).eigenvalues_congr
            (congrArg Matrix.toEuclideanLin hB0_eq)
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr h0B_herm')
            finrank_euclideanSpace) idx_n
        rw [h0B_eq_eig, eigenvalues₀_unitary_mul_mul_conjTranspose hB0_herm J h0B_herm' idx_n,
          eigenvalues₀_fromBlocks_left_of_posSemidef hA hA0_herm
            ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩,
          eigenvalues₀_fromBlocks_left_of_posSemidef hB hB0_herm
            ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩]
    _ ≤ (hA.isHermitian.add hB.isHermitian).eigenvalues₀
          ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ :=
        hA.isHermitian.le_eigenvalues₀_add hB.isHermitian
          (by simp only [Fintype.card_fin]; omega)
    _ = hAB.eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ :=
        congrArg (fun h : (A + B).IsHermitian ↦
          h.eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩)
          (Subsingleton.elim _ _)

end Papers.arxiv_2111_15180
