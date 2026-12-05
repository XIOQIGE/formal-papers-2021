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

public import Papers.arxiv_2111_15180.BlockWidthBounds
public import PaperLib.Analysis.Matrix.EllipticalRangeWidth
public import PaperLib.Analysis.Matrix.Interlacing
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalue Inequalities for Positive Block Matrices via Elliptical Width

This module formalizes Section 2 of Jean-Christophe Bourin and Eun-Young Lee, *Eigenvalue
inequalities for positive block matrices with the inradius of the numerical range*
(`arXiv:2111.15180v1`):

1. **Main eigenvalue inequality** (Theorem 2.1): for every positive semidefinite $2 \times 2$
   block matrix $M = \begin{bmatrix} A & X \\ X^* & B \end{bmatrix}$ in $M_{2n}(\mathbb{C})$ and
   every $j \in \{0, \dots, n - 1\}$,
   $$\lambda_{1 + 2j}(M) \le \lambda_{1 + j}(A + B) + \delta_2(X)$$
   (`eigenvalues₀_fromBlocks_le_add_ellipticalWidth`), together with its ascending-order form
   $\lambda_{2k}^{\uparrow}(M) \le \lambda_k^{\uparrow}(A + B) + \delta_2(X)$ for
   $k \in \{1, \dots, n\}$ (`eigenvaluesInc_fromBlocks_le_add_ellipticalWidth`).
2. **Distance to scalar matrices and contractions** (Corollary 2.2 and preceding remark):
   $\lambda_{1 + 2j}(M) \le \lambda_{1 + j}(A + B) + \mathrm{dist}(X, \mathbb{C}I)$
   (`eigenvalues₀_fromBlocks_le_add_infDist_scalar`), and in particular the bound $+ 1$ when $X$
   is a scalar perturbation of a contraction (`infDist_scalar_le_one_of_eq_smul_one_add`,
   `eigenvalues₀_fromBlocks_le_add_one_of_eq_smul_one_add`).
3. **Sum-of-squares eigenvalue inequality** (Corollary 2.3): for $A, B \in M_n(\mathbb{C})$ and
   $2j < n$,
   $$\lambda_{1 + 2j}(A^* A + B^* B) \le \lambda_{1 + j}(A A^* + B B^*) + \delta_2(A B^*)$$
   (`eigenvalues₀_conjTranspose_mul_self_add_le`).
4. **Normal off-diagonal block with spectrum in a disk** (Corollary 2.4): if $N \in M_n(\mathbb{C})$
   is normal with spectrum contained in a closed disk of radius $r \ge 0$, then
   $$\lambda_{1 + 2j}\begin{bmatrix} A & N \\ N^* & B \end{bmatrix} \le \lambda_{1 + j}(A + B) + r$$
   (`eigenvalues₀_fromBlocks_le_add_of_isStarNormal_spectrum_subset_closedBall`).
5. **Sharpness question implication** (Question 2.5): an affirmative answer at $j = 0$ implies an
   affirmative answer for general eigenvalue indices $j$
   (`sharpnessZeroQuestion_imp_sharpnessQuestion`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2111_15180

/-! ### Private Helpers: Positive Block Matrices and Subspace Compressions -/

private lemma star_dotProduct_mulVec_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ⟪v, A.toEuclideanLin v⟫_ℂ := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]

private lemma posSemidef_block_left {n : ℕ} {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have h := congr_fun (congr_fun hM.isHermitian.eq (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁] using h
  · have h := hM.dotProduct_mulVec_nonneg (Sum.elim x 0)
    simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using h

private lemma posSemidef_block_right {n : ℕ} {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : B.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have h := congr_fun (congr_fun hM.isHermitian.eq (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂] using h
  · have h := hM.dotProduct_mulVec_nonneg (Sum.elim 0 x)
    simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using h

private lemma l2_opNorm_left_le_add_of_posSemidef {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖A‖ ≤ ‖A + B‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : A = 0 := Subsingleton.elim _ _
    simp [hA0]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [hA.l2_opNorm_eq_eigenvalues₀_zero, (hA.add hB).l2_opNorm_eq_eigenvalues₀_zero]
    let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
    let iLast : Fin (Fintype.card (Fin n)) :=
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hweyl := hA.isHermitian.le_eigenvalues₀_add hB.isHermitian (i := i₀) (j := iLast) (k := i₀)
      (by dsimp only [i₀, iLast]; omega)
    linarith [hB.eigenvalues₀_nonneg iLast]

private noncomputable def compressMat {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C).compressionMatrixOfFinrank S hk

private lemma inner_compressMat {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    (C : Matrix (Fin n) (Fin n) ℂ) (y₁ y₂ : EuclideanSpace ℂ (Fin k)) :
    ⟪y₁, (compressMat S hk C).toEuclideanLin y₂⟫_ℂ =
      ⟪S.euclideanIsometryOfFinrank hk y₁,
        C.toEuclideanLin (S.euclideanIsometryOfFinrank hk y₂)⟫_ℂ := by
  change ⟪y₁, (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (compressMat S hk C)) y₂⟫_ℂ = _
  dsimp only [compressMat]
  rw [ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank,
    ContinuousLinearMap.compression_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma inner_conjTranspose_compressMat {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    (X : Matrix (Fin n) (Fin n) ℂ) (y₁ y₂ : EuclideanSpace ℂ (Fin k)) :
    ⟪y₂, (compressMat S hk X)ᴴ.toEuclideanLin y₁⟫_ℂ =
      ⟪S.euclideanIsometryOfFinrank hk y₂,
        Xᴴ.toEuclideanLin (S.euclideanIsometryOfFinrank hk y₁)⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_compressMat, inner_conj_symm,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma compressMat_isHermitian {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (compressMat S hk A).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro y₁ y₂
  rw [← inner_conj_symm, inner_compressMat, ← inner_conj_symm,
    starRingEnd_self_apply,
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
      ((S.euclideanIsometryOfFinrank hk) y₁) ((S.euclideanIsometryOfFinrank hk) y₂),
    inner_compressMat]

private lemma compressMat_add {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    compressMat S hk (A + B) = compressMat S hk A + compressMat S hk B := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun y₂ ↦ ext_inner_left ℂ fun y₁ ↦ ?_
  rw [inner_compressMat, map_add, LinearMap.add_apply, inner_add_right,
    ← inner_compressMat, ← inner_compressMat, map_add, LinearMap.add_apply, inner_add_right]

private noncomputable def blockIsometry {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k) :
    EuclideanSpace ℂ (Fin k ⊕ Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) where
  toFun z :=
    let V := S.euclideanIsometryOfFinrank hk
    WithLp.toLp 2 (Sum.elim
      (V (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)))).ofLp
      (V (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i)))).ofLp)
  map_add' z₁ z₂ := by
    ext i
    cases i with
    | inl r =>
      have h1 : (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inl j) + z₂.ofLp (Sum.inl j)) =
          (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inl j)) +
          (WithLp.toLp 2 fun j ↦ z₂.ofLp (Sum.inl j)) := by
        ext j
        rfl
      change ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inl j) + z₂.ofLp (Sum.inl j))).ofLp r =
        ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inl j))).ofLp r +
        ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z₂.ofLp (Sum.inl j))).ofLp r
      rw [h1, map_add]
      rfl
    | inr r =>
      have h2 : (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inr j) + z₂.ofLp (Sum.inr j)) =
          (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inr j)) +
          (WithLp.toLp 2 fun j ↦ z₂.ofLp (Sum.inr j)) := by
        ext j
        rfl
      change ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inr j) + z₂.ofLp (Sum.inr j))).ofLp r =
        ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z₁.ofLp (Sum.inr j))).ofLp r +
        ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z₂.ofLp (Sum.inr j))).ofLp r
      rw [h2, map_add]
      rfl
  map_smul' c z := by
    ext i
    cases i with
    | inl r =>
      have h1 : (WithLp.toLp 2 fun j ↦ c * z.ofLp (Sum.inl j)) =
          c • (WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inl j)) := by
        ext j
        rfl
      change ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ c * z.ofLp (Sum.inl j))).ofLp r =
        c * ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inl j))).ofLp r
      rw [h1, map_smul]
      rfl
    | inr r =>
      have h2 : (WithLp.toLp 2 fun j ↦ c * z.ofLp (Sum.inr j)) =
          c • (WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr j)) := by
        ext j
        rfl
      change ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ c * z.ofLp (Sum.inr j))).ofLp r =
        c * ((S.euclideanIsometryOfFinrank hk)
          (WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr j))).ofLp r
      rw [h2, map_smul]
      rfl
  norm_map' z := by
    let V := S.euclideanIsometryOfFinrank hk
    let z₁ : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))
    let z₂ : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i))
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ i : Fin n, ‖(V z₁).ofLp i‖ ^ 2 = ∑ i : Fin k, ‖z₁.ofLp i‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, V.norm_map]
    have h2 : ∑ i : Fin n, ‖(V z₂).ofLp i‖ ^ 2 = ∑ i : Fin k, ‖z₂.ofLp i‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, V.norm_map]
    rw [h1, h2]

private lemma inner_sum_elim {m : ℕ} (a₁ a₂ b₁ b₂ : EuclideanSpace ℂ (Fin m)) :
    ⟪(WithLp.toLp 2 (Sum.elim a₁.ofLp a₂.ofLp) : EuclideanSpace ℂ (Fin m ⊕ Fin m)),
      WithLp.toLp 2 (Sum.elim b₁.ofLp b₂.ofLp)⟫_ℂ =
      ⟪a₁, b₁⟫_ℂ + ⟪a₂, b₂⟫_ℂ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type]

private lemma fromBlocks_toEuclideanLin_eq_sum_elim {m : ℕ}
    (A X Y B : Matrix (Fin m) (Fin m) ℂ) (y₁ y₂ : EuclideanSpace ℂ (Fin m)) :
    (Matrix.fromBlocks A X Y B).toEuclideanLin
        (WithLp.toLp 2 (Sum.elim y₁.ofLp y₂.ofLp)) =
      WithLp.toLp 2 (Sum.elim
        (A.toEuclideanLin y₁ + X.toEuclideanLin y₂).ofLp
        (Y.toEuclideanLin y₁ + B.toEuclideanLin y₂).ofLp) := by
  ext i
  cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, Matrix.mulVec,
      dotProduct]

private lemma inner_fromBlocks_compressMat {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    (A X B : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin k ⊕ Fin k)) :
    ⟪z, (Matrix.fromBlocks (compressMat S hk A) (compressMat S hk X)
        (compressMat S hk X)ᴴ (compressMat S hk B)).toEuclideanLin z⟫_ℂ =
      ⟪blockIsometry S hk z,
        (Matrix.fromBlocks A X Xᴴ B).toEuclideanLin (blockIsometry S hk z)⟫_ℂ := by
  let V := S.euclideanIsometryOfFinrank hk
  let y₁ : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))
  let y₂ : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i))
  have hz_eq : z = WithLp.toLp 2 (Sum.elim y₁.ofLp y₂.ofLp) := by
    ext i
    cases i <;> rfl
  have hWz_eq : blockIsometry S hk z = WithLp.toLp 2 (Sum.elim (V y₁).ofLp (V y₂).ofLp) := by
    ext i
    cases i <;> rfl
  conv_lhs => rw [hz_eq]
  rw [fromBlocks_toEuclideanLin_eq_sum_elim, inner_sum_elim, inner_add_right,
    inner_add_right, hWz_eq, fromBlocks_toEuclideanLin_eq_sum_elim, inner_sum_elim,
    inner_add_right, inner_add_right]
  rw [inner_compressMat, inner_compressMat, inner_conjTranspose_compressMat, inner_compressMat]

private lemma fromBlocks_compressMat_posSemidef {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    (Matrix.fromBlocks (compressMat S hk A) (compressMat S hk X)
      (compressMat S hk X)ᴴ (compressMat S hk B)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · exact Matrix.IsHermitian.fromBlocks
      (compressMat_isHermitian S hk (posSemidef_block_left hM).isHermitian)
      (by simp)
      (compressMat_isHermitian S hk (posSemidef_block_right hM).isHermitian)
  · let z : EuclideanSpace ℂ (Fin k ⊕ Fin k) := WithLp.toLp 2 x
    rw [star_dotProduct_mulVec_eq_inner, inner_fromBlocks_compressMat,
      ← star_dotProduct_mulVec_eq_inner]
    exact hM.dotProduct_mulVec_nonneg (blockIsometry S hk z).ofLp

private lemma fromBlocks_compressMat_interlaces {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    Matrix.Interlaces
      (fromBlocks_compressMat_posSemidef S hk hM).isHermitian
      hM.isHermitian := by
  refine Matrix.Interlaces.of_isometry
    (fromBlocks_compressMat_posSemidef S hk hM).isHermitian
    hM.isHermitian
    (blockIsometry S hk) fun z ↦ ?_
  rw [← inner_conj_symm, inner_fromBlocks_compressMat, inner_conj_symm]

private lemma l2_opNorm_compressMat_le {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    ‖compressMat S hk C‖ ≤ ‖C‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun w ↦ ?_
  let V := S.euclideanIsometryOfFinrank hk
  change ‖(Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (compressMat S hk C)) w‖ ≤ ‖C‖ * ‖w‖
  dsimp only [compressMat]
  rw [ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank,
    ContinuousLinearMap.compression_apply]
  have hadj : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (V (V.toContinuousLinearMap.adjoint z)) z
    rw [V.norm_map] at hcs
    have habs : ‖⟪V.toContinuousLinearMap (V.toContinuousLinearMap.adjoint z), z⟫_ℂ‖ =
        ‖V.toContinuousLinearMap.adjoint z‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    change ‖⟪V.toContinuousLinearMap (V.toContinuousLinearMap.adjoint z), z⟫_ℂ‖ ≤
      ‖V.toContinuousLinearMap.adjoint z‖ * ‖z‖ at hcs
    rw [habs] at hcs
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_self_eq_norm_sq (𝕜 := ℂ)]
    nlinarith [norm_nonneg (V.toContinuousLinearMap.adjoint z), norm_nonneg z]
  change ‖V.toContinuousLinearMap.adjoint (C.toEuclideanLin (V w))‖ ≤ ‖C‖ * ‖w‖
  calc ‖V.toContinuousLinearMap.adjoint (C.toEuclideanLin (V w))‖
      ≤ ‖V.toContinuousLinearMap.adjoint‖ * ‖C.toEuclideanLin (V w)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖C‖ * ‖V w‖) :=
        mul_le_mul hadj (Matrix.l2_opNorm_mulVec C (V w)) (norm_nonneg _) zero_le_one
    _ = ‖C‖ * ‖w‖ := by rw [V.norm_map, one_mul]

private lemma ellipticalWidth_compressMat_le {n k : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (compressMat S hk X).ellipticalWidth ≤ X.ellipticalWidth := by
  rw [Matrix.ellipticalWidth_def]
  split_ifs with hk2
  · simp only [Fintype.card_fin] at hk2
    have hn2 : 2 ≤ Fintype.card (Fin n) := by
      have hle : Module.finrank ℂ S ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) :=
        Submodule.finrank_le S
      rw [finrank_euclideanSpace, Fintype.card_fin, hk] at hle
      simpa using hk2.trans hle
    have hne_sub : ∃ T₀ : Submodule ℂ (EuclideanSpace ℂ (Fin k)), Module.finrank ℂ T₀ = 2 := by
      let v : Fin 2 → EuclideanSpace ℂ (Fin k) :=
        ![WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1), WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ 1)]
      have hv : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 := congr_arg (fun w : EuclideanSpace ℂ (Fin k) ↦ w ⟨0, by omega⟩) hg
        have h1 := congr_arg (fun w : EuclideanSpace ℂ (Fin k) ↦ w ⟨1, by omega⟩) hg
        simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
          PiLp.smul_apply, Pi.single_apply, smul_eq_mul, PiLp.zero_apply, Fin.mk.injEq,
          zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one] at h0 h1
        intro j
        fin_cases j
        · exact h0
        · exact h1
      refine ⟨Submodule.span ℂ (Set.range v), ?_⟩
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    obtain ⟨T₀, hT₀⟩ := hne_sub
    refine csSup_le ⟨_, ⟨T₀, hT₀, rfl⟩⟩ ?_
    rintro _ ⟨T, hT, rfl⟩
    let V := S.euclideanIsometryOfFinrank hk
    let T' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := T.map V.toLinearMap
    have hT' : Module.finrank ℂ T' = 2 := by
      rw [← (Submodule.equivMapOfInjective V.toLinearMap V.injective T).finrank_eq, hT]
    let Y₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (compressMat S hk X)).compressionMatrixOfFinrank
        T hT
    let Y₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X).compressionMatrixOfFinrank T' hT'
    let eT : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] T := T.euclideanEquivOfFinrank hT
    let eT' : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] T' := T'.euclideanEquivOfFinrank hT'
    let eMap : T ≃ₗᵢ[ℂ] T' :=
      { toFun := fun x ↦ ⟨V x, Submodule.mem_map_of_mem x.2⟩
        map_add' := fun x y ↦ Subtype.ext (V.map_add x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (V.map_smul c x.1)
        invFun := fun y ↦
          ⟨Classical.choose (Submodule.mem_map.mp y.2),
            (Classical.choose_spec (Submodule.mem_map.mp y.2)).1⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          apply V.injective
          exact (Classical.choose_spec
            (Submodule.mem_map.mp (⟨V x, Submodule.mem_map_of_mem x.2⟩ : T').2)).2
        right_inv := fun y ↦ by
          apply Subtype.ext
          exact (Classical.choose_spec (Submodule.mem_map.mp y.2)).2
        norm_map' := fun x ↦ V.norm_map x.1 }
    let ψ : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (eT.trans eMap).trans eT'.symm
    let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    let U : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨LinearMap.toMatrix b₂.toBasis b₂.toBasis ψ.toLinearEquiv.toLinearMap,
        ψ.toMatrix_mem_unitaryGroup b₂ b₂⟩
    have hU_lin (y : EuclideanSpace ℂ (Fin 2)) :
        (U : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin y = ψ y := by
      rw [← b₂.toBasis.sum_repr y, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul]
      congr 1
      ext i
      have hLHS : ((U : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin (b₂.toBasis j)).ofLp i =
          (U : Matrix (Fin 2) (Fin 2) ℂ) i j := by
        change ∑ k : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℂ) i k * (b₂.toBasis j).ofLp k = _
        simp [b₂, EuclideanSpace.basisFun_apply]
      rw [hLHS]
      exact LinearMap.toMatrix_apply b₂.toBasis b₂.toBasis ψ.toLinearEquiv.toLinearMap i j
    have hV_conj (y : EuclideanSpace ℂ (Fin 2)) :
        T'.euclideanIsometryOfFinrank hT' ((U : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin y) =
          V (T.euclideanIsometryOfFinrank hT y) := by
      rw [hU_lin]
      simp only [ψ, LinearIsometryEquiv.trans_apply, Submodule.euclideanIsometryOfFinrank_apply,
        eT', LinearIsometryEquiv.apply_symm_apply]
      rfl
    have hY_eq : Y₁ = (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Y₂ *
        (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      apply Matrix.toEuclideanLin.injective
      refine LinearMap.ext fun y₂ ↦ ext_inner_left ℂ fun y₁ ↦ ?_
      have h1 : ⟪y₁, Y₁.toEuclideanLin y₂⟫_ℂ =
          ⟪T.euclideanIsometryOfFinrank hT y₁,
            (compressMat S hk X).toEuclideanLin (T.euclideanIsometryOfFinrank hT y₂)⟫_ℂ :=
        inner_compressMat T hT (compressMat S hk X) y₁ y₂
      have h2 : ⟪y₁, ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Y₂ *
          (U : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin y₂⟫_ℂ =
          ⟪(U : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin y₁,
            Y₂.toEuclideanLin ((U : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin y₂)⟫_ℂ := by
        have hmul : ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Y₂ *
            (U : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin y₂ =
            (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.toEuclideanLin
              (Y₂.toEuclideanLin ((U : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin y₂)) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      have hY₂_eq : Y₂ = compressMat T' hT' X := rfl
      rw [h1, h2, inner_compressMat S hk X, hY₂_eq, inner_compressMat T' hT' X, hV_conj y₁,
        hV_conj y₂]
    calc Y₁.numericalRangeIndiameter
        = ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Y₂ *
            (U : Matrix (Fin 2) (Fin 2) ℂ)).numericalRangeIndiameter := by rw [hY_eq]
      _ = Y₂.numericalRangeIndiameter :=
          Matrix.numericalRangeIndiameter_conjTranspose_mul_mul_unitary U.2 Y₂
      _ ≤ X.ellipticalWidth := X.le_ellipticalWidth_of_finrank_eq_two T' hT'
  · exact X.ellipticalWidth_nonneg

/-! ### Section 2: Theorem 2.1 (Decreasing and Increasing Eigenvalue Inequalities) -/

private lemma exists_sup_submodule_finrank_two {n : ℕ} (hn : 2 ≤ n)
    (h₁ h₂ : EuclideanSpace ℂ (Fin n)) :
    ∃ S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin n)),
      h₁ ∈ S₂ ∧ h₂ ∈ S₂ ∧ Module.finrank ℂ S₂ = 2 := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    Submodule.span ℂ ({h₁, h₂} : Set (EuclideanSpace ℂ (Fin n)))
  have hrange : Submodule.span ℂ (Set.range ![h₁, h₂]) = S := by
    dsimp only [S]
    congr 1
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hS_le : Module.finrank ℂ S ≤ 2 := by
    rw [← hrange]
    have hcard : Fintype.card (Set.range ![h₁, h₂]) ≤ 2 :=
      (Fintype.card_range_le ![h₁, h₂]).trans (by simp : Fintype.card (Fin 2) ≤ 2)
    simpa [Set.toFinset_card] using
      (finrank_span_le_card (R := ℂ) (Set.range ![h₁, h₂])).trans (by simpa using hcard)
  have horth_sum : Module.finrank ℂ S + Module.finrank ℂ Sᗮ = n := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_add_finrank_orthogonal S
  have hrem_le : 2 - Module.finrank ℂ S ≤ Module.finrank ℂ Sᗮ := by omega
  let b := Module.finBasis ℂ Sᗮ
  let v : Fin (2 - Module.finrank ℂ S) → Sᗮ := fun i ↦ b ⟨i.1, by omega⟩
  have hv : LinearIndependent ℂ v :=
    b.linearIndependent.comp _ fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)
  let T : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    Submodule.span ℂ (Set.range (Sᗮ.subtype ∘ v))
  have hv' : LinearIndependent ℂ (Sᗮ.subtype ∘ v) :=
    hv.map' Sᗮ.subtype (Submodule.ker_subtype _)
  have hT_dim : Module.finrank ℂ T = 2 - Module.finrank ℂ S := by
    rw [finrank_span_eq_card hv', Fintype.card_fin]
  have hT_le : T ≤ Sᗮ :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v i).2)
  have hdisj : Disjoint S T := Disjoint.mono_right hT_le S.orthogonal_disjoint
  have hinf : S ⊓ T = ⊥ := disjoint_iff.mp hdisj
  have hsup_dim : Module.finrank ℂ ↥(S ⊔ T) = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hinf, finrank_bot, add_zero, hT_dim] at hsum
    omega
  have hh₁ : h₁ ∈ S :=
    Submodule.subset_span (R := ℂ) (Set.mem_insert h₁ ({h₂} : Set (EuclideanSpace ℂ (Fin n))))
  have hh₂ : h₂ ∈ S :=
    Submodule.subset_span (R := ℂ)
      (Set.mem_insert_of_mem h₁
        (Set.mem_singleton h₂ : h₂ ∈ ({h₂} : Set (EuclideanSpace ℂ (Fin n)))))
  exact ⟨S ⊔ T, Submodule.mem_sup_left hh₁, Submodule.mem_sup_left hh₂, hsup_dim⟩

private lemma eigenvalues₀_fromBlocks_zero_le {n : ℕ} (hn : 1 ≤ n)
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hAB : (A + B).IsHermitian) :
    hM.isHermitian.eigenvalues₀ ⟨0, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ ≤
      hAB.eigenvalues₀ ⟨0, by simp only [Fintype.card_fin]; omega⟩ + X.ellipticalWidth := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks A X Xᴴ B
  have hA : A.PosSemidef := posSemidef_block_left hM
  have hB : B.PosSemidef := posSemidef_block_right hM
  have hAB_psd : (A + B).PosSemidef := hA.add hB
  have hM_norm : hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = ‖M‖ :=
    hM.l2_opNorm_eq_eigenvalues₀_zero.symm
  have hAB_norm : hAB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = ‖A + B‖ := by
    have heq : hAB = hAB_psd.isHermitian := Subsingleton.elim _ _
    rw [heq]
    exact hAB_psd.l2_opNorm_eq_eigenvalues₀_zero.symm
  rw [hM_norm, hAB_norm]
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hX_scal : X = (X 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    have hX_width : X.numericalRangeWidth = 0 := by
      have hrew : X = (0 : ℂ) • (0 : Matrix (Fin 1) (Fin 1) ℂ) +
          (X 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        simpa using hX_scal
      rw [hrew, Matrix.numericalRangeWidth_smul_add_smul_one, norm_zero, zero_mul]
    have hbm := bourin_mhanna_l2_opNorm hM
    rw [hX_width, zero_smul, add_zero] at hbm
    linarith [X.ellipticalWidth_nonneg]
  · push Not at hn2
    by_cases hle_blocks : ‖M‖ ≤ max ‖A‖ ‖B‖
    · have hmax_le : max ‖A‖ ‖B‖ ≤ ‖A + B‖ := by
        refine max_le (l2_opNorm_left_le_add_of_posSemidef hA hB) ?_
        simpa [add_comm] using l2_opNorm_left_le_add_of_posSemidef hB hA
      linarith [X.ellipticalWidth_nonneg]
    · push Not at hle_blocks
      let eM := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvectorBasis
        finrank_euclideanSpace
      let w : EuclideanSpace ℂ (Fin n ⊕ Fin n) := eM ⟨0, Fintype.card_pos⟩
      have hw1 : ‖w‖ = 1 := eM.norm_eq_one _
      have hMw : M.toEuclideanLin w = ((‖M‖ : ℝ) : ℂ) • w := by
        have h1 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).apply_eigenvectorBasis
          finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
        change M.toEuclideanLin w =
          ((hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : ℂ) • w at h1
        rw [h1, hM_norm]
      let h₁ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inl i))
      let h₂ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inr i))
      obtain ⟨S₂, hh₁S, hh₂S, hS₂⟩ := exists_sup_submodule_finrank_two hn2 h₁ h₂
      let V := S₂.euclideanIsometryOfFinrank hS₂
      have hrange := S₂.range_euclideanIsometryOfFinrank hS₂
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ : EuclideanSpace ℂ (Fin 2), V u₁ = h₁ := by
        have hm : h₁ ∈ LinearMap.range V.toLinearMap := hrange.symm ▸ hh₁S
        exact LinearMap.mem_range.mp hm
      obtain ⟨u₂, hu₂⟩ : ∃ u₂ : EuclideanSpace ℂ (Fin 2), V u₂ = h₂ := by
        have hm : h₂ ∈ LinearMap.range V.toLinearMap := hrange.symm ▸ hh₂S
        exact LinearMap.mem_range.mp hm
      let u : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
        WithLp.toLp 2 (Sum.elim u₁.ofLp u₂.ofLp)
      have hWu : blockIsometry S₂ hS₂ u = w := by
        ext i
        cases i with
        | inl j =>
          have h1 :
              (WithLp.toLp 2 (fun r ↦ u.ofLp (Sum.inl r)) : EuclideanSpace ℂ (Fin 2)) = u₁ := by
            ext r; simp [u]
          simp only [blockIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.ofLp_toLp, Sum.elim_inl, V, h1, hu₁, h₁]
        | inr j =>
          have h2 :
              (WithLp.toLp 2 (fun r ↦ u.ofLp (Sum.inr r)) : EuclideanSpace ℂ (Fin 2)) = u₂ := by
            ext r; simp [u]
          simp only [blockIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.ofLp_toLp, Sum.elim_inr, V, h2, hu₂, h₂]
      have hu1_norm : ‖u‖ = 1 := by
        rw [← (blockIsometry S₂ hS₂).norm_map, hWu, hw1]
      let A_S := compressMat S₂ hS₂ A
      let X_S := compressMat S₂ hS₂ X
      let B_S := compressMat S₂ hS₂ B
      let M_S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks A_S X_S X_Sᴴ B_S
      have hM_S_psd : M_S.PosSemidef := fromBlocks_compressMat_posSemidef S₂ hS₂ hM
      have hM_le_MS : ‖M‖ ≤ ‖M_S‖ := by
        have hquad : ⟪w, M.toEuclideanLin w⟫_ℂ = ((‖M‖ : ℝ) : ℂ) := by
          rw [hMw, inner_smul_right, inner_self_eq_norm_sq_to_K, hw1]
          simp
        have hquad_u : ⟪u, M_S.toEuclideanLin u⟫_ℂ = ((‖M‖ : ℝ) : ℂ) := by
          change ⟪u, (Matrix.fromBlocks A_S X_S X_Sᴴ B_S).toEuclideanLin u⟫_ℂ = ((‖M‖ : ℝ) : ℂ)
          rw [inner_fromBlocks_compressMat, hWu, hquad]
        have hvec : ‖M_S.toEuclideanLin u‖ ≤ ‖M_S‖ * ‖u‖ := Matrix.l2_opNorm_mulVec M_S u
        rw [hu1_norm] at hvec
        calc ‖M‖ = ‖((‖M‖ : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg M)]
          _ = ‖⟪u, M_S.toEuclideanLin u⟫_ℂ‖ := by rw [hquad_u]
          _ ≤ ‖u‖ * ‖M_S.toEuclideanLin u‖ := norm_inner_le_norm _ _
          _ ≤ 1 * (‖M_S‖ * 1) := by
              rw [hu1_norm]
              exact mul_le_mul_of_nonneg_left hvec zero_le_one
          _ = ‖M_S‖ := by ring
      have hbm_S : ‖M_S‖ ≤ ‖A_S + B_S + X_S.numericalRangeWidth •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
        bourin_mhanna_l2_opNorm hM_S_psd
      have htri_S : ‖A_S + B_S + X_S.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
          ‖A_S + B_S‖ + X_S.numericalRangeWidth := by
        refine (norm_add_le _ _).trans ?_
        have hsc : ‖X_S.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
            X_S.numericalRangeWidth := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ X_S.numericalRangeWidth_nonneg fun v ↦ ?_
          have hlin : (X_S.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin v =
              ((X_S.numericalRangeWidth : ℝ) : ℂ) • v := by
            ext j
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
              Complex.real_smul]
          change ‖(X_S.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin v‖ ≤
            X_S.numericalRangeWidth * ‖v‖
          rw [hlin, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg X_S.numericalRangeWidth_nonneg]
        linarith
      have hX_S_le : X_S.numericalRangeWidth ≤ X.ellipticalWidth := by
        rw [Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_fin_two]
        exact X.le_ellipticalWidth_of_finrank_eq_two S₂ hS₂
      have hAB_S_le : ‖A_S + B_S‖ ≤ ‖A + B‖ := by
        rw [← compressMat_add S₂ hS₂ A B]
        exact l2_opNorm_compressMat_le S₂ hS₂ (A + B)
      linarith

/-- **Theorem 2.1 (Bourin–Lee, decreasing eigenvalue order)**: for any positive semidefinite
block matrix `M = fromBlocks A X Xᴴ B` in `M_{2n}(ℂ)` and every `j : Fin n`,
`λ_{1 + 2j}(M) ≤ λ_{1 + j}(A + B) + δ₂(X)`. -/
theorem eigenvalues₀_fromBlocks_le_add_ellipticalWidth {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hAB : (A + B).IsHermitian) (j : Fin n) :
    have h2j : 2 * j.1 < Fintype.card (Fin n ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    hM.isHermitian.eigenvalues₀ ⟨2 * j.1, h2j⟩ ≤
      hAB.eigenvalues₀ ⟨j.1, by simp⟩ + X.ellipticalWidth := by
  intro h2j
  let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAB).eigenvectorBasis finrank_euclideanSpace
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    Submodule.span ℂ (Set.range fun i : Fin j.1 ↦ e ⟨i.1, by simp only [Fintype.card_fin]; omega⟩)
  have hK_ortho : Orthonormal ℂ
      (fun i : Fin j.1 ↦ e ⟨i.1, by simp only [Fintype.card_fin]; omega⟩) :=
    e.orthonormal.comp _ fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)
  have hK_dim : Module.finrank ℂ K = j.1 := by
    rw [finrank_span_eq_card hK_ortho.linearIndependent, Fintype.card_fin]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Kᗮ
  let k : ℕ := n - j.1
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hS : Module.finrank ℂ S = k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace, Fintype.card_fin, hK_dim] at hsum
    dsimp only [S, k]
    omega
  let A_S := compressMat S hS A
  let X_S := compressMat S hS X
  let B_S := compressMat S hS B
  let M_S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks A_S X_S X_Sᴴ B_S
  have hM_S_psd : M_S.PosSemidef := fromBlocks_compressMat_posSemidef S hS hM
  have hinter : Matrix.Interlaces hM_S_psd.isHermitian hM.isHermitian :=
    fromBlocks_compressMat_interlaces S hS hM
  let r : Fin (Fintype.card (Fin k ⊕ Fin k)) :=
    ⟨2 * k - 1, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  have hr_rev : r.rev = ⟨0, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ := by
    ext
    simp only [Fin.val_rev, r, Fintype.card_sum, Fintype.card_fin]
    omega
  have hcast_rev : (Fin.castLE hinter.card_le r).rev = ⟨2 * j.1, h2j⟩ := by
    ext
    simp only [Fin.val_rev, Fin.val_castLE, r, Fintype.card_sum, Fintype.card_fin, k]
    omega
  have hstep1 : hM.isHermitian.eigenvalues₀ ⟨2 * j.1, h2j⟩ ≤
      hM_S_psd.isHermitian.eigenvalues₀
        ⟨0, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ := by
    have hlow := hinter.le_eigenvaluesInc r
    rw [Matrix.IsHermitian.eigenvaluesInc_def, hcast_rev,
      Matrix.IsHermitian.eigenvaluesInc_def, hr_rev] at hlow
    exact hlow
  have hABS : (A_S + B_S).IsHermitian :=
    (compressMat_isHermitian S hS (posSemidef_block_left hM).isHermitian).add
      (compressMat_isHermitian S hS (posSemidef_block_right hM).isHermitian)
  have hstep2 : hM_S_psd.isHermitian.eigenvalues₀
      ⟨0, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩ ≤
      hABS.eigenvalues₀ ⟨0, by simp only [Fintype.card_fin]; omega⟩ + X_S.ellipticalWidth :=
    eigenvalues₀_fromBlocks_zero_le hk_pos hM_S_psd hABS
  have hABS_le : hABS.eigenvalues₀ ⟨0, by simp only [Fintype.card_fin]; omega⟩ ≤
      hAB.eigenvalues₀ ⟨j.1, by simp⟩ := by
    let eS := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hABS).eigenvectorBasis
      finrank_euclideanSpace
    let u₀ : EuclideanSpace ℂ (Fin k) := eS ⟨0, by simp only [Fintype.card_fin]; omega⟩
    have hu₀1 : ‖u₀‖ = 1 := eS.norm_eq_one _
    let V := S.euclideanIsometryOfFinrank hS
    let v₀ : EuclideanSpace ℂ (Fin n) := V u₀
    have hv₀1 : ‖v₀‖ = 1 := by rw [V.norm_map, hu₀1]
    have hv₀S : v₀ ∈ S := by
      rw [← S.range_euclideanIsometryOfFinrank hS]
      exact LinearMap.mem_range_self V.toLinearMap u₀
    have heig_u₀ : hABS.eigenvalues₀ ⟨0, by simp only [Fintype.card_fin]; omega⟩ =
        RCLike.re ⟪(A_S + B_S).toEuclideanLin u₀, u₀⟫_ℂ := by
      have h1 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hABS).apply_eigenvectorBasis
        finrank_euclideanSpace ⟨0, by simp only [Fintype.card_fin]; omega⟩
      rw [h1, inner_smul_left, inner_self_eq_norm_sq_to_K, hu₀1]
      simp [Matrix.IsHermitian.eigenvalues₀]
    have hinner_eq : RCLike.re ⟪(A_S + B_S).toEuclideanLin u₀, u₀⟫_ℂ =
        RCLike.re ⟪(A + B).toEuclideanLin v₀, v₀⟫_ℂ := by
      have h1 : ⟪(A_S + B_S).toEuclideanLin u₀, u₀⟫_ℂ =
          star ⟪u₀, (A_S + B_S).toEuclideanLin u₀⟫_ℂ := (inner_conj_symm _ _).symm
      have h2 : ⟪(A + B).toEuclideanLin v₀, v₀⟫_ℂ =
          star ⟪v₀, (A + B).toEuclideanLin v₀⟫_ℂ := (inner_conj_symm _ _).symm
      rw [h1, h2]
      have hcomp : ⟪u₀, (A_S + B_S).toEuclideanLin u₀⟫_ℂ = ⟪v₀, (A + B).toEuclideanLin v₀⟫_ℂ := by
        change ⟪u₀, (compressMat S hS A + compressMat S hS B).toEuclideanLin u₀⟫_ℂ =
          ⟪V u₀, (A + B).toEuclideanLin (V u₀)⟫_ℂ
        rw [← compressMat_add S hS A B, inner_compressMat]
      rw [hcomp]
    rw [heig_u₀, hinner_eq,
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAB).re_inner_apply_self_eq_sum_eigenvalues_mul_sq
        finrank_euclideanSpace v₀]
    have hsum1 : ∑ m : Fin (Fintype.card (Fin n)), ‖e.repr v₀ m‖ ^ 2 = 1 := by
      have hsq := e.sum_sq_norm_inner_right v₀
      simp_rw [← e.repr_apply_apply] at hsq
      rw [hsq, hv₀1, one_pow]
    calc ∑ m : Fin (Fintype.card (Fin n)), hAB.eigenvalues₀ m * ‖e.repr v₀ m‖ ^ 2
        ≤ ∑ m : Fin (Fintype.card (Fin n)),
            hAB.eigenvalues₀ ⟨j.1, by simp⟩ * ‖e.repr v₀ m‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          by_cases hmj : m.1 < j.1
          · have hemK : e m ∈ K := by
              refine Submodule.subset_span ?_
              refine ⟨⟨m.1, hmj⟩, ?_⟩
              congr 1
            have horth_m : ⟪e m, v₀⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hemK hv₀S
            have hrepr0 : e.repr v₀ m = 0 := by
              rw [e.repr_apply_apply, horth_m]
            simp [hrepr0]
          · push Not at hmj
            exact mul_le_mul_of_nonneg_right
              (hAB.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hmj)) (sq_nonneg _)
      _ = hAB.eigenvalues₀ ⟨j.1, by simp⟩ *
            ∑ m : Fin (Fintype.card (Fin n)), ‖e.repr v₀ m‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = hAB.eigenvalues₀ ⟨j.1, by simp⟩ := by rw [hsum1, mul_one]
  linarith [ellipticalWidth_compressMat_le S hS X]

/-- **Theorem 2.1 (Bourin–Lee, increasing eigenvalue order)**: for any positive semidefinite
block matrix `M = fromBlocks A X Xᴴ B` in `M_{2n}(ℂ)` and every `k : Fin n` (representing
`1 ≤ k + 1 ≤ n`, index `2k + 1` in 0-indexed ascending order),
`λ_{2(k + 1)}^↑(M) ≤ λ_{k + 1}^↑(A + B) + δ₂(X)`. -/
theorem eigenvaluesInc_fromBlocks_le_add_ellipticalWidth {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hAB : (A + B).IsHermitian) (k : Fin n) :
    have h2k1 : 2 * k.1 + 1 < Fintype.card (Fin n ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    hM.isHermitian.eigenvaluesInc ⟨2 * k.1 + 1, h2k1⟩ ≤
      hAB.eigenvaluesInc ⟨k.1, by simp⟩ + X.ellipticalWidth := by
  intro h2k1
  let j : Fin n := ⟨n - 1 - k.1, by omega⟩
  have h2j : 2 * j.1 < Fintype.card (Fin n ⊕ Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin, j]; omega
  have hrev1 : (⟨2 * k.1 + 1, h2k1⟩ : Fin (Fintype.card (Fin n ⊕ Fin n))).rev =
      ⟨2 * j.1, h2j⟩ := by
    ext
    simp only [Fin.val_rev, Fintype.card_sum, Fintype.card_fin, j]
    omega
  have hrev2 : (⟨k.1, by simp⟩ : Fin (Fintype.card (Fin n))).rev =
      ⟨j.1, by simp⟩ := by
    ext
    simp only [Fin.val_rev, Fintype.card_fin, j]
    omega
  rw [Matrix.IsHermitian.eigenvaluesInc_def, hrev1,
    Matrix.IsHermitian.eigenvaluesInc_def, hrev2]
  exact eigenvalues₀_fromBlocks_le_add_ellipticalWidth hM hAB j

/-! ### Section 2: Corollaries 2.2, 2.3, 2.4, and Question 2.5 -/

/-- **Corollary 2.2 (Bourin–Lee)**: for any positive semidefinite block matrix
`M = fromBlocks A X Xᴴ B` in `M_{2n}(ℂ)` and every `j : Fin n`,
`λ_{1 + 2j}(M) ≤ λ_{1 + j}(A + B) + dist(X, ℂ I)`. -/
theorem eigenvalues₀_fromBlocks_le_add_infDist_scalar {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hAB : (A + B).IsHermitian) (j : Fin n) :
    have h2j : 2 * j.1 < Fintype.card (Fin n ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    hM.isHermitian.eigenvalues₀ ⟨2 * j.1, h2j⟩ ≤
      hAB.eigenvalues₀ ⟨j.1, by simp⟩ +
        Metric.infDist X (Set.range fun lam : ℂ ↦ lam • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  intro h2j
  exact (eigenvalues₀_fromBlocks_le_add_ellipticalWidth hM hAB j).trans
    (add_le_add_right X.ellipticalWidth_le_infDist_scalar _)

/-- **Scalar perturbation of a contraction remark** (Section 2): if `X = lam • 1 + C` with
`‖C‖ ≤ 1`, then `dist(X, ℂ I) ≤ 1`. -/
theorem infDist_scalar_le_one_of_eq_smul_one_add {n : ℕ}
    {X C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hX : X = lam • (1 : Matrix (Fin n) (Fin n) ℂ) + C) (hC : ‖C‖ ≤ 1) :
    Metric.infDist X (Set.range fun μ : ℂ ↦ μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ≤ 1 := by
  have hle := Metric.infDist_le_dist_of_mem
    (s := Set.range fun μ : ℂ ↦ μ • (1 : Matrix (Fin n) (Fin n) ℂ)) (x := X) ⟨lam, rfl⟩
  rw [dist_eq_norm, hX, add_sub_cancel_left] at hle
  rw [hX]
  exact hle.trans hC

/-- **Scalar perturbation of a contraction corollary** (Section 2): if `X = lam • 1 + C` with
`‖C‖ ≤ 1`, then `λ_{1 + 2j}(fromBlocks A X Xᴴ B) ≤ λ_{1 + j}(A + B) + 1`. -/
theorem eigenvalues₀_fromBlocks_le_add_one_of_eq_smul_one_add {n : ℕ}
    {A X B C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hX : X = lam • (1 : Matrix (Fin n) (Fin n) ℂ) + C) (hC : ‖C‖ ≤ 1)
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hAB : (A + B).IsHermitian) (j : Fin n) :
    have h2j : 2 * j.1 < Fintype.card (Fin n ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    hM.isHermitian.eigenvalues₀ ⟨2 * j.1, h2j⟩ ≤
      hAB.eigenvalues₀ ⟨j.1, by simp⟩ + 1 := by
  intro h2j
  exact (eigenvalues₀_fromBlocks_le_add_infDist_scalar hM hAB j).trans
    (add_le_add_right (infDist_scalar_le_one_of_eq_smul_one_add hX hC) _)

private lemma singularValues_adjoint_comp_self_sq {𝕜 E F : Type*} [RCLike 𝕜]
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

private lemma posSemidef_singularValues_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (k : Fin (Fintype.card ι)) :
    P.toEuclideanLin.singularValues k.1 = hP.isHermitian.eigenvalues₀ k := by
  let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have heig (j : Fin (Fintype.card ι)) : P.toEuclideanLin (e j) =
      ((hP.isHermitian.eigenvalues₀ j : ℝ) : ℂ) • e j := by
    dsimp only [e, Matrix.IsHermitian.eigenvalues₀]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian).apply_eigenvectorBasis
      finrank_euclideanSpace j
  have hsq : P.toEuclideanLin.singularValues k.1 ^ 2 =
      hP.isHermitian.eigenvalues₀ k ^ 2 := by
    have h := P.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
      (fun j₁ j₂ hj ↦ pow_le_pow_left₀ (hP.eigenvalues₀_nonneg j₂)
        (hP.isHermitian.eigenvalues₀_antitone hj) 2)
      (fun j ↦ ?_) k
    · exact h
    · rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian).adjoint_eq,
        LinearMap.comp_apply, heig j, map_smul, heig j, smul_smul]
      norm_cast
      ring_nf
      exact (algebraMap_smul ℂ _ _).symm
  exact (sq_eq_sq₀ (P.toEuclideanLin.singularValues_nonneg _) (hP.eigenvalues₀_nonneg k)).mp hsq

private lemma eigenvalues₀_conjTranspose_mul_self_eq_self_mul_conjTranspose {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (T : Matrix m n ℂ)
    (hThT : (Tᴴ * T).IsHermitian) (hTTh : (T * Tᴴ).IsHermitian)
    {k : ℕ} (hkm : k < Fintype.card m) (hkn : k < Fintype.card n) :
    hThT.eigenvalues₀ ⟨k, hkn⟩ = hTTh.eigenvalues₀ ⟨k, hkm⟩ := by
  have hpsd1 : (Tᴴ * T).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self T
  have hpsd2 : (T * Tᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose T
  have heq1 : hThT = hpsd1.isHermitian := Subsingleton.elim _ _
  have heq2 : hTTh = hpsd2.isHermitian := Subsingleton.elim _ _
  rw [heq1, heq2, ← posSemidef_singularValues_eq_eigenvalues₀ hpsd1 ⟨k, hkn⟩,
    ← posSemidef_singularValues_eq_eigenvalues₀ hpsd2 ⟨k, hkm⟩]
  let L : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := T.toEuclideanLin
  have hadj : LinearMap.adjoint L = Tᴴ.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint T).symm
  have h1 : (Tᴴ * T).toEuclideanLin = LinearMap.adjoint L ∘ₗ L := by
    rw [hadj]
    ext x j
    simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have h2 : (T * Tᴴ).toEuclideanLin = LinearMap.adjoint (LinearMap.adjoint L) ∘ₗ
      LinearMap.adjoint L := by
    rw [LinearMap.adjoint_adjoint, hadj]
    ext x j
    simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [h1, h2, singularValues_adjoint_comp_self_sq, singularValues_adjoint_comp_self_sq,
    LinearMap.singularValues_adjoint]

/-- **Corollary 2.3 (Bourin–Lee)**: for any `A, B : Matrix (Fin n) (Fin n) ℂ` and `j : ℕ` with
`2 * j < n`,
`λ_{1 + 2j}(Aᴴ * A + Bᴴ * B) ≤ λ_{1 + j}(A * Aᴴ + B * Bᴴ) + δ₂(A * Bᴴ)`. -/
theorem eigenvalues₀_conjTranspose_mul_self_add_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (h1 : (Aᴴ * A + Bᴴ * B).IsHermitian)
    (h2 : (A * Aᴴ + B * Bᴴ).IsHermitian)
    {j : ℕ} (hj : 2 * j < n) :
    h1.eigenvalues₀ ⟨2 * j, by simp [hj]⟩ ≤
      h2.eigenvalues₀ ⟨j, by simp only [Fintype.card_fin]; omega⟩ + (A * Bᴴ).ellipticalWidth := by
  set T : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := fun i j ↦ match i with
    | Sum.inl r => A r j
    | Sum.inr r => B r j
  have hT_inl (r c : Fin n) : T (Sum.inl r) c = A r c := rfl
  have hT_inr (r c : Fin n) : T (Sum.inr r) c = B r c := rfl
  have hThT_eq : Tᴴ * T = Aᴴ * A + Bᴴ * B := by
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hT_inl, hT_inr]
  have hTTh_eq : T * Tᴴ = Matrix.fromBlocks (A * Aᴴ) (A * Bᴴ) (A * Bᴴ)ᴴ (B * Bᴴ) := by
    ext i₁ i₂
    cases i₁ <;> cases i₂ <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        hT_inl, hT_inr]
  have hTTh_psd : (Matrix.fromBlocks (A * Aᴴ) (A * Bᴴ) (A * Bᴴ)ᴴ (B * Bᴴ)).PosSemidef := by
    rw [← hTTh_eq]
    exact Matrix.posSemidef_self_mul_conjTranspose T
  have hThT_herm : (Tᴴ * T).IsHermitian := by
    rw [hThT_eq]
    exact h1
  have hTTh_herm : (T * Tᴴ).IsHermitian := by
    rw [hTTh_eq]
    exact hTTh_psd.isHermitian
  have h2j_sum : 2 * j < Fintype.card (Fin n ⊕ Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h2j_fin : 2 * j < Fintype.card (Fin n) := by
    simp [hj]
  have heig_eq : h1.eigenvalues₀ ⟨2 * j, h2j_fin⟩ =
      hTTh_psd.isHermitian.eigenvalues₀ ⟨2 * j, h2j_sum⟩ := by
    have hcongr1 : h1.eigenvalues₀ ⟨2 * j, h2j_fin⟩ = hThT_herm.eigenvalues₀ ⟨2 * j, h2j_fin⟩ := by
      simp only [Matrix.IsHermitian.eigenvalues₀]
      exact congr_fun ((Matrix.isSymmetric_toEuclideanLin_iff.mpr h1).eigenvalues_congr
        (congrArg Matrix.toEuclideanLin hThT_eq.symm)
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hThT_herm)
        finrank_euclideanSpace) ⟨2 * j, h2j_fin⟩
    have hcongr2 : hTTh_herm.eigenvalues₀ ⟨2 * j, h2j_sum⟩ =
        hTTh_psd.isHermitian.eigenvalues₀ ⟨2 * j, h2j_sum⟩ := by
      simp only [Matrix.IsHermitian.eigenvalues₀]
      exact congr_fun ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hTTh_herm).eigenvalues_congr
        (congrArg Matrix.toEuclideanLin hTTh_eq)
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hTTh_psd.isHermitian)
        finrank_euclideanSpace) ⟨2 * j, h2j_sum⟩
    rw [hcongr1,
      eigenvalues₀_conjTranspose_mul_self_eq_self_mul_conjTranspose T hThT_herm hTTh_herm
        h2j_sum h2j_fin,
      hcongr2]
  rw [heig_eq]
  exact eigenvalues₀_fromBlocks_le_add_ellipticalWidth hTTh_psd h2 ⟨j, by omega⟩

private lemma l2_opNorm_sub_smul_one_le_of_isStarNormal {n : ℕ}
    {N : Matrix (Fin n) (Fin n) ℂ} [IsStarNormal N]
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hspec : ∀ μ ∈ spectrum ℂ N, μ ∈ Metric.closedBall c r) :
    ‖N - c • (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ r := by
  let R : Matrix (Fin n) (Fin n) ℂ := N - c • (1 : Matrix (Fin n) (Fin n) ℂ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hR0 : R = 0 := Subsingleton.elim _ _
    simpa [R, hR0] using hr
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hcomm : Rᴴ * R = R * Rᴴ := by
      have hN : Nᴴ * N = N * Nᴴ := by
        simpa [Matrix.star_eq_conjTranspose] using star_comm_self' N
      dsimp only [R]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_add, smul_neg, smul_smul,
        mul_one, hN, mul_comm c (star c)]
      abel
    obtain ⟨v, hv1, hv_eig, -⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self R
    let lam : ℂ := ((‖R‖ ^ 2 : ℝ) : ℂ)
    let E : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
      Module.End.eigenspace (Rᴴ * R).toEuclideanLin lam
    have hvE : v ∈ E := by
      rw [Module.End.mem_eigenspace_iff]
      exact hv_eig
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hE_ne : E ≠ ⊥ := fun hbot ↦ hv0 (by rw [hbot] at hvE; exact hvE)
    have hRE : ∀ x ∈ E, R.toEuclideanLin x ∈ E := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hlin_comm : (Rᴴ * R).toEuclideanLin (R.toEuclideanLin x) =
          R.toEuclideanLin ((Rᴴ * R).toEuclideanLin x) := by
        have hmat : (Rᴴ * R) * R = R * (Rᴴ * R) := by
          rw [hcomm, Matrix.mul_assoc, hcomm]
        have hlin := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.toEuclideanLin x) hmat
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
      rw [hlin_comm, hx, map_smul]
    let RE : Module.End ℂ E := R.toEuclideanLin.restrict hRE
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue RE
    obtain ⟨u, hu_mem, hu0⟩ := hμ₀.exists_hasEigenvector
    have hu_vec :
        R.toEuclideanLin (u : EuclideanSpace ℂ (Fin n)) = μ₀ • (u : EuclideanSpace ℂ (Fin n)) := by
      have h1 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu_mem)
      simpa [RE] using h1
    have hu_ne : (u : EuclideanSpace ℂ (Fin n)) ≠ 0 := Subtype.coe_ne_coe.mpr hu0
    have hμ₀_specR : μ₀ ∈ spectrum ℂ R := by
      rw [← Matrix.spectrum_toLpLin (𝕜 := ℂ) 2]
      have hev : Module.End.HasEigenvalue (Matrix.toLpLin 2 2 R) μ₀ :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨by
          rw [Module.End.mem_eigenspace_iff]
          exact hu_vec, hu_ne⟩
      exact hev.mem_spectrum
    have hnorm_sq_eq : ‖R‖ ^ 2 = ‖μ₀‖ ^ 2 := by
      have huE : (u : EuclideanSpace ℂ (Fin n)) ∈ E := u.2
      rw [Module.End.mem_eigenspace_iff] at huE
      have h1 : ⟪(u : EuclideanSpace ℂ (Fin n)),
          (Rᴴ * R).toEuclideanLin (u : EuclideanSpace ℂ (Fin n))⟫_ℂ =
          lam * ⟪(u : EuclideanSpace ℂ (Fin n)), (u : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
        rw [huE, inner_smul_right]
      have h2 : ⟪(u : EuclideanSpace ℂ (Fin n)),
          (Rᴴ * R).toEuclideanLin (u : EuclideanSpace ℂ (Fin n))⟫_ℂ =
          (star μ₀ * μ₀) * ⟪(u : EuclideanSpace ℂ (Fin n)), (u : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
        have hmul : (Rᴴ * R).toEuclideanLin (u : EuclideanSpace ℂ (Fin n)) =
            Rᴴ.toEuclideanLin (R.toEuclideanLin (u : EuclideanSpace ℂ (Fin n))) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          hu_vec, inner_smul_left, inner_smul_right, mul_assoc]
        rfl
      have hinner_ne : ⟪(u : EuclideanSpace ℂ (Fin n)), (u : EuclideanSpace ℂ (Fin n))⟫_ℂ ≠ 0 :=
        inner_self_ne_zero.mpr hu_ne
      have hlam_eq : lam = star μ₀ * μ₀ := mul_right_cancel₀ hinner_ne (h1.symm.trans h2)
      have hre := congrArg Complex.re hlam_eq
      have hstar : (star μ₀ * μ₀).re = ‖μ₀‖ ^ 2 := by
        simp only [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hstar] at hre
      simpa [lam, ← Complex.ofReal_pow] using hre
    have hnorm_eq : ‖R‖ = ‖μ₀‖ :=
      (sq_eq_sq₀ (norm_nonneg R) (norm_nonneg μ₀)).mp hnorm_sq_eq
    have hμc_specN : μ₀ + c ∈ spectrum ℂ N := by
      rw [spectrum.mem_iff] at hμ₀_specR ⊢
      have heq : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (μ₀ + c) - N =
          algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ₀ - R := by
        dsimp only [R]
        simp only [map_add, Algebra.algebraMap_eq_smul_one]
        abel
      rwa [heq]
    have hball := hspec (μ₀ + c) hμc_specN
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right] at hball
    linarith

/-- **Corollary 2.4 (Bourin–Lee)**: if `N : Matrix (Fin n) (Fin n) ℂ` is normal with spectrum
contained in `Metric.closedBall c r` (`0 ≤ r`), and `M = fromBlocks A N Nᴴ B` is positive
semidefinite, then `λ_{1 + 2j}(M) ≤ λ_{1 + j}(A + B) + r` for every `j : Fin n`. -/
theorem eigenvalues₀_fromBlocks_le_add_of_isStarNormal_spectrum_subset_closedBall {n : ℕ}
    {A N B : Matrix (Fin n) (Fin n) ℂ} [IsStarNormal N]
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hspec : ∀ μ ∈ spectrum ℂ N, μ ∈ Metric.closedBall c r)
    (hM : (Matrix.fromBlocks A N Nᴴ B).PosSemidef)
    (hAB : (A + B).IsHermitian) (j : Fin n) :
    have h2j : 2 * j.1 < Fintype.card (Fin n ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    hM.isHermitian.eigenvalues₀ ⟨2 * j.1, h2j⟩ ≤
      hAB.eigenvalues₀ ⟨j.1, by simp⟩ + r := by
  intro h2j
  have hdist :
      Metric.infDist N (Set.range fun lam : ℂ ↦ lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ≤ r := by
    have hle := Metric.infDist_le_dist_of_mem
      (s := Set.range fun lam : ℂ ↦ lam • (1 : Matrix (Fin n) (Fin n) ℂ)) (x := N) ⟨c, rfl⟩
    rw [dist_eq_norm] at hle
    exact hle.trans (l2_opNorm_sub_smul_one_le_of_isStarNormal hr hspec)
  exact (eigenvalues₀_fromBlocks_le_add_infDist_scalar hM hAB j).trans
    (add_le_add_right hdist _)

/-- **Question 2.5 (Bourin–Lee)**: an affirmative answer to the sharpness question at `j = 0`
implies an affirmative answer for general eigenvalue indices `j`. -/
theorem sharpnessZeroQuestion_imp_sharpnessQuestion :
    Matrix.BourinLeeSharpnessZeroQuestion → Matrix.BourinLeeSharpnessQuestion := by
  intro h0 r ε hr hε
  obtain ⟨n, N, c, hN, hspec, A, B, hM, hnorm⟩ := h0 r ε hr hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hM0 : Matrix.fromBlocks A N Nᴴ B = 0 := Subsingleton.elim _ _
    have hAB0 : A + B = 0 := Subsingleton.elim _ _
    rw [hM0, hAB0, norm_zero, norm_zero, zero_add] at hnorm
    let Z1 : Matrix (Fin 1) (Fin 1) ℂ := 0
    have hblk0 : (Matrix.fromBlocks Z1 Z1 Z1ᴴ Z1).PosSemidef := by
      have heq : Matrix.fromBlocks Z1 Z1 Z1ᴴ Z1 = 0 := by simp [Z1]
      rw [heq]
      exact Matrix.PosSemidef.zero
    refine ⟨1, Z1, 0, inferInstance, ?_, Z1, Z1, hblk0, by simp [Z1], ⟨0, Nat.one_pos⟩, ?_⟩
    · intro μ hμ
      by_cases hμ0 : μ = 0
      · subst hμ0
        simpa [Metric.mem_closedBall] using hr.le
      · exfalso
        dsimp only [Z1] at hμ
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_zero] at hμ
        have hunit : IsUnit (μ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
          ⟨⟨μ • 1, μ⁻¹ • 1,
            by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
              smul_smul, mul_inv_cancel₀ hμ0, one_smul],
            by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
              smul_smul, inv_mul_cancel₀ hμ0, one_smul]⟩, rfl⟩
        exact hμ hunit
    · dsimp only
      have h0_eig : (by simp [Z1] : (Z1 + Z1).IsHermitian).eigenvalues₀ ⟨0, by simp⟩ = 0 := by
        have hpsd : (Z1 + Z1).PosSemidef := by
          have heq : Z1 + Z1 = 0 := by simp [Z1]
          rw [heq]
          exact Matrix.PosSemidef.zero
        have heq : (by simp [Z1] : (Z1 + Z1).IsHermitian) = hpsd.isHermitian :=
          Subsingleton.elim _ _
        rw [heq, ← hpsd.l2_opNorm_eq_eigenvalues₀_zero]
        simp [Z1]
      have hM0_eig : hblk0.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 0 := by
        rw [← hblk0.l2_opNorm_eq_eigenvalues₀_zero]
        simp [Z1]
      rw [h0_eig, hM0_eig]
      linarith
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
    have hAB_psd : (A + B).PosSemidef :=
      (posSemidef_block_left hM).add (posSemidef_block_right hM)
    refine ⟨n, N, c, hN, hspec, A, B, hM, hAB_psd.isHermitian, ⟨0, hn⟩, ?_⟩
    dsimp only
    rw [← hAB_psd.l2_opNorm_eq_eigenvalues₀_zero, ← hM.l2_opNorm_eq_eigenvalues₀_zero]
    exact hnorm

end Papers.arxiv_2111_15180
