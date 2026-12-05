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
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.Analysis.InnerProductSpace.BlockPositivity
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import TauCeti.Analysis.InnerProductSpace.Compression
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Operator Norm, Frobenius Norm, and Essential Hermitian Bounds

This module formalizes the operator-norm and Frobenius-norm results of Section 3 (together with
the $j = 0$ elliptical-width specialization of Theorem 2.1) of Jean-Christophe Bourin and
Eun-Young Lee, *Eigenvalue inequalities for positive block matrices with the inradius of the
numerical range* (`arXiv:2111.15180v1`):

1. **Operator norm bound via elliptical width** (Theorem 2.1 at $j = 0$): for any positive
   semidefinite block matrix $\begin{bmatrix} A & X \\ X^* & B \end{bmatrix}$ in
   $M_{2n}(\mathbb{C})$, $\|M\|_\infty \le \|A + B\|_\infty + \delta_2(X)$
   (`l2_opNorm_fromBlocks_le_add_ellipticalWidth`, and Corollary 2.3 at $j = 0$
   `l2_opNorm_conjTranspose_mul_self_add_le`).
2. **Normal off-diagonal block with spectrum in a disc** (Corollary 3.1): if $N$ is normal and its
   spectrum lies in a closed disc of radius $r$, then $\|M\|_\infty \le \|A + B\|_\infty + r$
   (`l2_opNorm_fromBlocks_le_add_of_isStarNormal_spectrum_subset_closedBall`).
3. **Essential Hermitian conjecture** (Conjecture 3.3): every essentially Hermitian $X$ satisfies
   $\|M\|_\infty \le \|A + B\|_\infty$
   (`essentiallyHermitian_implies_forall_posSemidef_l2_opNorm_le`) and equivalence with
   `Matrix.BourinLeeEssentialHermitianConjecture` (`bourinLeeEssentialHermitianConjecture_iff`).
4. **Frobenius-norm characterization and trace inequality** (Proposition 3.4):
   $\|M\|_2 \le \|A + B\|_2$ holds for all positive block extensions of $X$ if and only if $X$ is
   normal (`forall_posSemidef_fromBlocks_frobenius_norm_le_iff_isStarNormal`), via the trace
   inequality $\mathrm{Re}\,\mathrm{Tr}(X^*X) \le \mathrm{Re}\,\mathrm{Tr}(AB)$
   (`re_trace_conjTranspose_mul_self_le_re_trace_mul_of_isStarNormal`).
5. **Hermitian conjugation norm bound** (Corollary 3.5): for Hermitian $H, K, X$ with $X$ invertible
   and $HK$ within distance $1$ of a scalar multiple of $I$,
   $\|XH^2X + X^{-1}K^2X^{-1}\|_\infty \le \|HX^2H + KX^{-2}K\|_\infty + 1$
   (`l2_opNorm_hermitian_conjugate_sum_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2111_15180

private lemma posSemidef_fromBlocks_diag {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    A.PosSemidef ∧ B.PosSemidef :=
  ⟨(by ext i j; rfl : (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inl Sum.inl = A) ▸
      hM.submatrix Sum.inl,
    (by ext i j; rfl : (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inr Sum.inr = B) ▸
      hM.submatrix Sum.inr⟩

section L2Op

open scoped Matrix.Norms.L2Operator

/-! ### Private Helpers: 2D Compression and Operator Norm Utilities -/

private def toCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A

private lemma star_dotProduct_mulVec_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ⟪v, A.toEuclideanLin v⟫_ℂ := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]

private lemma exists_two_dim_submodule_sup_pair {n : ℕ} (hn : 2 ≤ n)
    (h₁ h₂ : EuclideanSpace ℂ (Fin n)) :
    ∃ S : Submodule ℂ (EuclideanSpace ℂ (Fin n)),
      h₁ ∈ S ∧ h₂ ∈ S ∧ Module.finrank ℂ S = 2 := by
  let S₀ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ ({h₁, h₂} : Set _)
  have hfin_le : Module.finrank ℂ S₀ ≤ 2 := by
    calc
      Module.finrank ℂ S₀ ≤ ({h₁, h₂} : Set (EuclideanSpace ℂ (Fin n))).toFinset.card :=
        finrank_span_le_card _
      _ ≤ ({h₁, h₂} : Finset (EuclideanSpace ℂ (Fin n))).card :=
        Finset.card_le_card (fun _ ↦ by simp)
      _ ≤ 2 := (Finset.card_insert_le h₁ {h₂}).trans (by simp)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S₀
  have hsum : Module.finrank ℂ S₀ + Module.finrank ℂ C = n := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S₀ C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_euclideanSpace, Fintype.card_fin] at hmod
    exact hmod.symm
  let k : ℕ := 2 - Module.finrank ℂ S₀
  let bC := Module.finBasis ℂ C
  let f : Fin k → EuclideanSpace ℂ (Fin n) := fun i ↦ (bC ⟨i.1, by omega⟩ : _)
  have hf_li : LinearIndependent ℂ f :=
    (bC.linearIndependent.comp (fun i : Fin k ↦ ⟨i.1, by omega⟩)
      fun i j h ↦ Fin.ext (Fin.mk.inj h)).map' C.subtype (Submodule.ker_subtype C)
  let T : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range f)
  have hdisj : Disjoint S₀ T :=
    hC.disjoint.mono_right (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bC _).2))
  refine ⟨S₀ ⊔ T, Submodule.mem_sup_left (Submodule.subset_span (by simp)),
    Submodule.mem_sup_left (Submodule.subset_span (by simp)), ?_⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S₀ T
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_eq_card hf_li, Fintype.card_fin] at hmod
  omega

private lemma compressionMatrixOfFinrank_add {n k : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hk : Module.finrank ℂ S = k) :
    (toCLM (A + B)).compressionMatrixOfFinrank S hk =
      (toCLM A).compressionMatrixOfFinrank S hk +
        (toCLM B).compressionMatrixOfFinrank S hk := by
  refine (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).injective ?_
  rw [map_add]
  have h_eq (M : Matrix (Fin k) (Fin k) ℂ) :
      (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).toRingEquiv M =
        Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M := rfl
  rw [h_eq, h_eq, h_eq, ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank,
    ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank,
    ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank,
    show toCLM (A + B) = toCLM A + toCLM B from map_add _ A B,
    ContinuousLinearMap.compression_add]

private lemma l2_opNorm_compressionMatrixOfFinrank_le {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hk : Module.finrank ℂ S = k) :
    ‖(toCLM A).compressionMatrixOfFinrank S hk‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,
    ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank,
    ContinuousLinearMap.compression_def, ← Matrix.l2_opNorm_toEuclideanCLM A]
  let V := S.euclideanIsometryOfFinrank hk
  have hV1 : ‖V.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [LinearIsometry.coe_toContinuousLinearMap, V.norm_map, one_mul]
  calc
    ‖ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L toCLM A ∘L V.toContinuousLinearMap‖
      ≤ ‖ContinuousLinearMap.adjoint V.toContinuousLinearMap‖ *
          (‖toCLM A‖ * ‖V.toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖toCLM A‖ * 1) := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul hV1 (mul_le_mul_of_nonneg_left hV1 (norm_nonneg _))
          (by positivity) zero_le_one
    _ = ‖toCLM A‖ := by ring

/-! ### Section 2 (`j = 0`): Elliptical-Width Operator Norm Bound -/

/-- **Theorem 2.1 (`j = 0`, operator norm via elliptical width)**: for any positive semidefinite
block matrix `fromBlocks A X Xᴴ B` in `M_{2n}(ℂ)`,
`‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖ + X.ellipticalWidth`. -/
theorem l2_opNorm_fromBlocks_le_add_ellipticalWidth {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖ + X.ellipticalWidth := by
  by_cases hn2 : 2 ≤ n
  · let M := Matrix.fromBlocks A X Xᴴ B
    have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
    let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvectorBasis
      finrank_euclideanSpace
    have hcard_pos : 0 < Fintype.card (Fin n ⊕ Fin n) := Fintype.card_pos
    let v : EuclideanSpace ℂ (Fin n ⊕ Fin n) := e ⟨0, hcard_pos⟩
    have hv1 : ‖v‖ = 1 := e.norm_eq_one ⟨0, hcard_pos⟩
    have hMv : M.toEuclideanLin v = ((‖M‖ : ℝ) : ℂ) • v := by
      rw [hM.l2_opNorm_eq_eigenvalues₀_zero]
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).apply_eigenvectorBasis
        finrank_euclideanSpace ⟨0, hcard_pos⟩
    let h₁ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i))
    let h₂ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inr i))
    obtain ⟨S, hh₁, hh₂, hS⟩ := exists_two_dim_submodule_sup_pair hn2 h₁ h₂
    let V : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
      S.euclideanIsometryOfFinrank hS
    have hrangeV := Submodule.range_euclideanIsometryOfFinrank S hS
    obtain ⟨u₁, hu₁⟩ := hrangeV.ge hh₁
    obtain ⟨u₂, hu₂⟩ := hrangeV.ge hh₂
    let u : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim u₁.ofLp u₂.ofLp)
    have hu1 : ‖u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hv_sq : ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 = ‖v‖ ^ 2 := by
        simp [h₁, h₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hu_sq : ‖u‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
        simp [u, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hVu1 : ‖V u₁‖ = ‖h₁‖ := congrArg norm hu₁
      have hVu2 : ‖V u₂‖ = ‖h₂‖ := congrArg norm hu₂
      rw [hu_sq, ← V.norm_map u₁, ← V.norm_map u₂, hVu1, hVu2, hv_sq, hv1, one_pow]
    let A_S := (toCLM A).compressionMatrixOfFinrank S hS
    let B_S := (toCLM B).compressionMatrixOfFinrank S hS
    let X_S := (toCLM X).compressionMatrixOfFinrank S hS
    let M_S := Matrix.fromBlocks A_S X_S X_Sᴴ B_S
    have hquad (w₁ w₂ : EuclideanSpace ℂ (Fin 2)) :
        star (Sum.elim w₁.ofLp w₂.ofLp) ⬝ᵥ (M_S *ᵥ Sum.elim w₁.ofLp w₂.ofLp) =
          star (Sum.elim (V w₁).ofLp (V w₂).ofLp) ⬝ᵥ
            (M *ᵥ Sum.elim (V w₁).ofLp (V w₂).ofLp) := by
      have hcomp (T : Matrix (Fin n) (Fin n) ℂ) (x y : EuclideanSpace ℂ (Fin 2)) :
          ⟪x, ((toCLM T).compressionMatrixOfFinrank S hS).toEuclideanLin y⟫_ℂ =
            ⟪V x, T.toEuclideanLin (V y)⟫_ℂ := by
        rw [← Matrix.toEuclideanCLM_apply,
          ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank,
          ContinuousLinearMap.inner_compression_apply]; rfl
      have hX_adj (x y : EuclideanSpace ℂ (Fin 2)) :
          ⟪x, X_Sᴴ.toEuclideanLin y⟫_ℂ = ⟪V x, Xᴴ.toEuclideanLin (V y)⟫_ℂ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          ← inner_conj_symm (𝕜 := ℂ) (X_S.toEuclideanLin x) y,
          ← inner_conj_symm (𝕜 := ℂ) (X.toEuclideanLin (V x)) (V y)]
        exact congrArg (starRingEnd ℂ) (hcomp X y x)
      have hLHS : star (Sum.elim w₁.ofLp w₂.ofLp) ⬝ᵥ (M_S *ᵥ Sum.elim w₁.ofLp w₂.ofLp) =
          ⟪w₁, A_S.toEuclideanLin w₁⟫_ℂ + ⟪w₁, X_S.toEuclideanLin w₂⟫_ℂ +
            ⟪w₂, X_Sᴴ.toEuclideanLin w₁⟫_ℂ + ⟪w₂, B_S.toEuclideanLin w₂⟫_ℂ := by
        simp only [M_S, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.star_apply,
          Complex.star_def, mul_add, Finset.sum_add_distrib, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply]
        simp only [mul_comm, add_assoc]
      have hRHS : star (Sum.elim (V w₁).ofLp (V w₂).ofLp) ⬝ᵥ
            (M *ᵥ Sum.elim (V w₁).ofLp (V w₂).ofLp) =
          ⟪V w₁, A.toEuclideanLin (V w₁)⟫_ℂ + ⟪V w₁, X.toEuclideanLin (V w₂)⟫_ℂ +
            ⟪V w₂, Xᴴ.toEuclideanLin (V w₁)⟫_ℂ + ⟪V w₂, B.toEuclideanLin (V w₂)⟫_ℂ := by
        simp only [M, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.star_apply,
          Complex.star_def, mul_add, Finset.sum_add_distrib, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply]
        simp only [mul_comm, add_assoc]
      rw [hLHS, hRHS, hcomp A w₁ w₁, hcomp X w₁ w₂, hX_adj w₂ w₁, hcomp B w₂ w₂]
    have hM_S_psd : M_S.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w ↦ ?_⟩
      · have hsymm (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian) :
            ((toCLM P).compressionMatrixOfFinrank S hS).IsHermitian := by
          rw [← Matrix.isSymmetric_toEuclideanLin_iff]
          change ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            ((toCLM P).compressionMatrixOfFinrank S hS) :
              EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).toLinearMap).IsSymmetric
          rw [ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank]
          exact ContinuousLinearMap.isSymmetric_compression V.toContinuousLinearMap
            (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP)
        obtain ⟨hA, hB⟩ := posSemidef_fromBlocks_diag hM
        exact Matrix.IsHermitian.fromBlocks (hsymm A hA.isHermitian) rfl (hsymm B hB.isHermitian)
      · let w₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i ↦ w (Sum.inl i))
        let w₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i ↦ w (Sum.inr i))
        rw [show w = Sum.elim w₁.ofLp w₂.ofLp by ext i; cases i <;> rfl, hquad w₁ w₂]
        exact hM.dotProduct_mulVec_nonneg _
    have hM_le_MS : ‖M‖ ≤ ‖M_S‖ := by
      have hv_eq : v.ofLp = Sum.elim (V u₁).ofLp (V u₂).ofLp := by
        ext i; cases i with
        | inl j => exact congr_arg (fun z : EuclideanSpace ℂ (Fin n) ↦ z.ofLp j) hu₁.symm
        | inr j => exact congr_arg (fun z : EuclideanSpace ℂ (Fin n) ↦ z.ofLp j) hu₂.symm
      have hre : ‖M‖ = RCLike.re ⟪u, M_S.toEuclideanLin u⟫_ℂ := by
        rw [← star_dotProduct_mulVec_eq_inner, hquad u₁ u₂, ← hv_eq,
          star_dotProduct_mulVec_eq_inner, hMv, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hv1]
        simp
      rw [hre]
      refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hu1, one_mul]
      change ‖WithLp.toLp 2 (M_S *ᵥ u.ofLp)‖ ≤ ‖M_S‖
      simpa [hu1] using Matrix.l2_opNorm_mulVec M_S u
    have hBM := bourin_mhanna_l2_opNorm hM_S_psd
    have hXS_w : X_S.numericalRangeWidth ≤ X.ellipticalWidth := by
      rw [Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_fin_two]
      exact Matrix.le_ellipticalWidth_of_finrank_eq_two X S hS
    have hAS_BS : ‖A_S + B_S‖ ≤ ‖A + B‖ := by
      rw [← compressionMatrixOfFinrank_add]
      exact l2_opNorm_compressionMatrixOfFinrank_le (A + B) S hS
    have hsmul1 : ‖X_S.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
        X_S.numericalRangeWidth := by
      rw [norm_smul, Real.norm_of_nonneg X_S.numericalRangeWidth_nonneg]
      exact mul_le_of_le_one_right X_S.numericalRangeWidth_nonneg Matrix.l2_opNorm_one_le
    calc
      ‖M‖ ≤ ‖M_S‖ := hM_le_MS
      _ ≤ ‖A_S + B_S + X_S.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := hBM
      _ ≤ ‖A_S + B_S‖ + ‖X_S.numericalRangeWidth • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
          norm_add_le _ _
      _ ≤ ‖A + B‖ + X.ellipticalWidth := add_le_add hAS_BS (hsmul1.trans hXS_w)
  · have hlt : Fintype.card (Fin n) < 2 := by simp; omega
    have hell0 : X.ellipticalWidth = 0 := by
      rw [Matrix.ellipticalWidth_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))]
    have hXess : X.IsEssentiallyHermitian := by
      rw [Matrix.isEssentiallyHermitian_iff]
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · exact ⟨0, 0, 0, Matrix.isHermitian_zero, by ext i; exact Fin.elim0 i⟩
      · obtain rfl : n = 1 := by omega
        exact ⟨0, X 0 0, 0, Matrix.isHermitian_zero,
          by ext i j; fin_cases i; fin_cases j; simp⟩
    have hBM := bourin_mhanna_l2_opNorm hM
    rw [hXess.numericalRangeWidth_eq_zero, zero_smul, add_zero] at hBM
    rwa [hell0, add_zero]

/-- **Corollary 2.3 (`j = 0`)**: for any `A, B : Matrix (Fin n) (Fin n) ℂ`,
`‖Aᴴ * A + Bᴴ * B‖ ≤ ‖A * Aᴴ + B * Bᴴ‖ + (A * Bᴴ).ellipticalWidth`. -/
theorem l2_opNorm_conjTranspose_mul_self_add_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖Aᴴ * A + Bᴴ * B‖ ≤ ‖A * Aᴴ + B * Bᴴ‖ + (A * Bᴴ).ellipticalWidth := by
  let T : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := Matrix.fromRows A B
  have hThT : Tᴴ * T = Aᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  have hTTh : T * Tᴴ = Matrix.fromBlocks (A * Aᴴ) (A * Bᴴ) (A * Bᴴ)ᴴ (B * Bᴴ) := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromRows_mul_fromCols,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hnorm_eq : ‖Tᴴ * T‖ = ‖T * Tᴴ‖ := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    have hTh : ‖T * Tᴴ‖ = ‖Tᴴ‖ * ‖Tᴴ‖ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
    rw [hTh, Matrix.l2_opNorm_conjTranspose]
  rw [← hThT, hnorm_eq, hTTh]
  exact l2_opNorm_fromBlocks_le_add_ellipticalWidth
    (hTTh ▸ Matrix.posSemidef_self_mul_conjTranspose T)

/-! ### Section 3: Corollary 3.1, Conjecture 3.3, and Corollary 3.5 -/

private lemma l2_opNorm_unitary_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U‖ ≤ 1 := by
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hsq : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : Uᴴ.toEuclideanLin (U.toEuclideanLin v) = v := by
      ext i
      change (Uᴴ *ᵥ (U *ᵥ v.ofLp)) i = v.ofLp i
      rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
    rw [hcomp]
  change ‖U.toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [one_mul]; nlinarith [norm_nonneg (U.toEuclideanLin v), norm_nonneg v]

private lemma l2_opNorm_conj_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖Uᴴ * M * U‖ = ‖M‖ := by
  have hle {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
      (A : Matrix (Fin n) (Fin n) ℂ) : ‖Vᴴ * A * V‖ ≤ ‖A‖ := by
    have hV1 : ‖V‖ ≤ 1 := l2_opNorm_unitary_le_one hV
    have hVh1 : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    calc ‖Vᴴ * A * V‖ ≤ (‖Vᴴ‖ * ‖A‖) * ‖V‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * ‖A‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hVh1 (norm_nonneg _)) hV1
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖A‖ := by ring
  refine le_antisymm (hle hU M) ?_
  have hUh : Uᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hM : M = (Uᴴ)ᴴ * (Uᴴ * M * U) * Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUUh, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hM]
  exact hle hUh (Uᴴ * M * U)

private lemma l2_opNorm_diagonal_le {n : ℕ} (w : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ i, ‖w i‖ ≤ r) : ‖Matrix.diagonal w‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, mul_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖((Matrix.diagonal w) *ᵥ v.ofLp) i‖ ^ 2 ≤ r ^ 2 * ‖v.ofLp i‖ ^ 2
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2) (sq_nonneg _)

/-- **Corollary 3.1**: if `N` is normal and its spectrum is contained in the closed disc
`Metric.closedBall c r` (`r ≥ 0`), then every positive semidefinite block matrix
`fromBlocks A N Nᴴ B` satisfies `‖fromBlocks A N Nᴴ B‖ ≤ ‖A + B‖ + r`. -/
theorem l2_opNorm_fromBlocks_le_add_of_isStarNormal_spectrum_subset_closedBall {n : ℕ}
    {A N B : Matrix (Fin n) (Fin n) ℂ} [IsStarNormal N]
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hspec : ∀ μ ∈ spectrum ℂ N, μ ∈ Metric.closedBall c r)
    (hM : (Matrix.fromBlocks A N Nᴴ B).PosSemidef) :
    ‖Matrix.fromBlocks A N Nᴴ B‖ ≤ ‖A + B‖ + r := by
  obtain ⟨U, hU, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal N
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hN_eq : N = U * Matrix.diagonal d * star U := by
    calc N = (U * star U) * N * (U * star U) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * N * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hdiag]
  have hd_mem (i : Fin n) : d i ∈ spectrum ℂ N := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hconj : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (d i) - N =
        U * Matrix.diagonal (fun j ↦ d i - d j) * star U := by
      have hsub : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (d i) - Matrix.diagonal d =
          Matrix.diagonal (fun j ↦ d i - d j) := by
        ext a b; by_cases hab : a = b <;> simp [Matrix.algebraMap_eq_diagonal, hab]
      rw [← hsub, hN_eq, Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero, zero_mul]
  have hNc_norm : ‖N - c • (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ r := by
    have hNc_eq : N - c • (1 : Matrix (Fin n) (Fin n) ℂ) =
        (star U)ᴴ * Matrix.diagonal (fun i ↦ d i - c) * star U := by
      have hsub : Matrix.diagonal d - c • (1 : Matrix (Fin n) (Fin n) ℂ) =
          Matrix.diagonal (fun i ↦ d i - c) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [← hsub, hN_eq, ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hNc_eq, l2_opNorm_conj_unitary (Unitary.star_mem hU)]
    exact l2_opNorm_diagonal_le _ hr fun i ↦ mem_closedBall_iff_norm.mp (hspec (d i) (hd_mem i))
  have h1 := l2_opNorm_fromBlocks_le_add_ellipticalWidth hM
  have h2 := Matrix.ellipticalWidth_le_l2_opNorm_sub_smul_one N c
  linarith

/-- **Conjecture 3.3 (easy direction)**: every essentially Hermitian matrix `X` satisfies
`‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖` for all positive semidefinite block extensions. -/
theorem essentiallyHermitian_implies_forall_posSemidef_l2_opNorm_le {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsEssentiallyHermitian) :
    ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef →
      ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖ := by
  intro A B hM
  have hBM := bourin_mhanna_l2_opNorm hM
  rwa [hX.numericalRangeWidth_eq_zero, zero_smul, add_zero] at hBM

/-- **Conjecture 3.3 (iff characterization)**: `Matrix.BourinLeeEssentialHermitianConjecture` is
equivalent to the biconditional characterization of essentially Hermitian matrices via
`‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖`. -/
theorem bourinLeeEssentialHermitianConjecture_iff :
    Matrix.BourinLeeEssentialHermitianConjecture ↔
      ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
        ((∀ A B : Matrix (Fin n) (Fin n) ℂ,
            (Matrix.fromBlocks A X Xᴴ B).PosSemidef →
            ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖) ↔
          X.IsEssentiallyHermitian) := by
  rw [Matrix.bourinLeeEssentialHermitianConjecture_def]
  exact ⟨fun h n X ↦ ⟨h n X, essentiallyHermitian_implies_forall_posSemidef_l2_opNorm_le⟩,
    fun h n X hX ↦ (h n X).mp hX⟩

private lemma hermitian_mul_conjTranspose_mul_self {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B)ᴴ * (A * B) = B * A ^ 2 * B := by
  rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, sq,
    Matrix.mul_assoc B A (A * B), ← Matrix.mul_assoc A A B, ← Matrix.mul_assoc B (A * A) B]

private lemma hermitian_mul_self_mul_conjTranspose {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B) * (A * B)ᴴ = A * B ^ 2 * A := by
  rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, sq,
    Matrix.mul_assoc A B (B * A), ← Matrix.mul_assoc B B A, ← Matrix.mul_assoc A (B * B) A]

/-- **Corollary 3.5**: if `H, K, X ∈ M_n(ℂ)` are Hermitian with `X` invertible and `H * K` is within
operator-norm distance `1` of a scalar multiple of `1`, then
`‖X * H ^ 2 * X + X⁻¹ * K ^ 2 * X⁻¹‖ ≤ ‖H * X ^ 2 * H + K * X⁻¹ ^ 2 * K‖ + 1`. -/
theorem l2_opNorm_hermitian_conjugate_sum_le {n : ℕ}
    {H K X : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hX_herm : X.IsHermitian)
    (hX_unit : IsUnit X) (lam : ℂ)
    (hcontr : ‖H * K - lam • (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1) :
    ‖X * H ^ 2 * X + X⁻¹ * K ^ 2 * X⁻¹‖ ≤ ‖H * X ^ 2 * H + K * X⁻¹ ^ 2 * K‖ + 1 := by
  let Y : Matrix (Fin n) (Fin n) ℂ := X⁻¹
  have hY_herm : Y.IsHermitian := by
    dsimp only [Y]; rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hX_herm.eq]
  have hXY : X * Y = 1 :=
    Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX_unit)
  have hLHS_eq : X * H ^ 2 * X + X⁻¹ * K ^ 2 * X⁻¹ = (H * X)ᴴ * (H * X) + (K * Y)ᴴ * (K * Y) := by
    change X * H ^ 2 * X + Y * K ^ 2 * Y = _
    rw [hermitian_mul_conjTranspose_mul_self hH hX_herm,
      hermitian_mul_conjTranspose_mul_self hK hY_herm]
  have hRHS_eq : (H * X) * (H * X)ᴴ + (K * Y) * (K * Y)ᴴ = H * X ^ 2 * H + K * X⁻¹ ^ 2 * K := by
    change _ = H * X ^ 2 * H + K * Y ^ 2 * K
    rw [hermitian_mul_self_mul_conjTranspose hH hX_herm,
      hermitian_mul_self_mul_conjTranspose hK hY_herm]
  have h5 : (H * X) * (K * Y)ᴴ = H * K := by
    rw [Matrix.conjTranspose_mul, hK.eq, hY_herm.eq,
      Matrix.mul_assoc H X (Y * K), ← Matrix.mul_assoc X Y K, hXY, Matrix.one_mul]
  have h1 := l2_opNorm_conjTranspose_mul_self_add_le (H * X) (K * Y)
  have h2 := Matrix.ellipticalWidth_le_l2_opNorm_sub_smul_one (H * K) lam
  rw [h5] at h1
  rw [← hLHS_eq, hRHS_eq] at h1
  linarith

/-! ### Section 3: Proposition 3.4 and Trace Inequality -/

private lemma toCLM_sqrt_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) :
    CFC.sqrt (toCLM P) = toCLM (CFC.sqrt P) := by
  refine CFC.sqrt_unique ?_ ?_
  · dsimp only [toCLM]
    rw [← map_mul, CFC.sqrt_mul_sqrt_self P hP.nonneg]
  · refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (Matrix.isPositive_toEuclideanLin_iff.mpr ?_)
    exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)

private lemma posSemidef_fromBlocks_exists_contraction_mul_sqrt {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ K : Matrix (Fin n) (Fin n) ℂ, ‖K‖ ≤ 1 ∧ X = CFC.sqrt A * K * CFC.sqrt B := by
  obtain ⟨hA, hB⟩ := posSemidef_fromBlocks_diag hM
  have hA_op : 0 ≤ toCLM A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
  have hB_op : 0 ≤ toCLM B :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (Matrix.isPositive_toEuclideanLin_iff.mpr hB)
  have hblk_nonneg :
      0 ≤ ContinuousLinearMap.blockOp (toCLM A) (ContinuousLinearMap.adjoint (toCLM Xᴴ))
        (toCLM Xᴴ) (toCLM B) := by
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun z ↦ ?_⟩)
    · exact ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
        ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp hA_op).isSelfAdjoint,
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_op).isSelfAdjoint, rfl⟩
    · let w : Fin n ⊕ Fin n → ℂ := Sum.elim z.fst.ofLp z.snd.ofLp
      have hXadj : ContinuousLinearMap.adjoint (toCLM Xᴴ) = toCLM X := by
        refine ((ContinuousLinearMap.eq_adjoint_iff (toCLM X) (toCLM Xᴴ)).mpr fun u v ↦ ?_).symm
        change ⟪X.toEuclideanLin u, v⟫_ℂ = ⟪u, Xᴴ.toEuclideanLin v⟫_ℂ
        rw [← Matrix.conjTranspose_conjTranspose X,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
          Matrix.conjTranspose_conjTranspose]
      have hinner :
          ⟪z, ContinuousLinearMap.blockOp (toCLM A) (ContinuousLinearMap.adjoint (toCLM Xᴴ))
              (toCLM Xᴴ) (toCLM B) z⟫_ℂ =
            star w ⬝ᵥ (Matrix.fromBlocks A X Xᴴ B *ᵥ w) := by
        rw [hXadj, ContinuousLinearMap.inner_blockOp_apply]
        simp only [w, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.star_apply,
          Complex.star_def, mul_add, Finset.sum_add_distrib, toCLM,
          Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          PiLp.inner_apply, RCLike.inner_apply]
        simp only [mul_comm, add_assoc]
      change 0 ≤ Complex.re
        ⟪ContinuousLinearMap.blockOp (toCLM A) (ContinuousLinearMap.adjoint (toCLM Xᴴ))
          (toCLM Xᴴ) (toCLM B) z, z⟫_ℂ
      rw [← inner_conj_symm, Complex.conj_re, hinner]
      exact (RCLike.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg w)).1
  obtain ⟨K_op, hK_op, hfac⟩ :=
    (ContinuousLinearMap.blockOp_nonneg_iff_exists_contraction_comp_sqrt hA_op hB_op
      (toCLM Xᴴ)).mp hblk_nonneg
  let K : Matrix (Fin n) (Fin n) ℂ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm K_op
  have hK_clm : toCLM K = K_op :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply K_op
  have hK_norm : ‖K‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]; change ‖toCLM K‖ ≤ 1; rwa [hK_clm]
  have hXh_eq : Xᴴ = CFC.sqrt B * K * CFC.sqrt A := by
    refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective ?_
    change toCLM Xᴴ = toCLM (CFC.sqrt B * K * CFC.sqrt A)
    rw [show toCLM (CFC.sqrt B * K * CFC.sqrt A) =
        toCLM (CFC.sqrt B) * toCLM K * toCLM (CFC.sqrt A) by
          dsimp only [toCLM]; rw [map_mul, map_mul],
      hK_clm, ← toCLM_sqrt_eq hB, ← toCLM_sqrt_eq hA]
    exact hfac
  have hSA_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSB_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  refine ⟨Kᴴ, by rwa [Matrix.l2_opNorm_conjTranspose], ?_⟩
  have hX_eq := congrArg Matrix.conjTranspose hXh_eq
  rwa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hSA_herm.eq, hSB_herm.eq, ← Matrix.mul_assoc] at hX_eq

private lemma re_trace_sandwich_contraction_le {n : ℕ}
    {P K : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (hK : ‖K‖ ≤ 1) :
    ((P * (K * Kᴴ)).trace).re ≤ P.trace.re := by
  let V : Matrix (Fin n) (Fin n) ℂ := hP.isHermitian.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ := hP.isHermitian.eigenvectorUnitary.2
  let p : Fin n → ℝ := hP.isHermitian.eigenvalues
  have hP_spec : P = V * Matrix.diagonal (Complex.ofReal ∘ p) * Vᴴ := by
    simpa [V, p, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hP.isHermitian.spectral_theorem
  have hV_left : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hV_right : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  let Q : Matrix (Fin n) (Fin n) ℂ := Vᴴ * (K * Kᴴ) * V
  have htr_lhs : (P * (K * Kᴴ)).trace = ∑ i : Fin n, (p i : ℂ) * Q i i := by
    have hmul : P * (K * Kᴴ) = V * (Matrix.diagonal (Complex.ofReal ∘ p) * Q) * Vᴴ := by
      rw [hP_spec]
      calc V * Matrix.diagonal (Complex.ofReal ∘ p) * Vᴴ * (K * Kᴴ)
          = V * Matrix.diagonal (Complex.ofReal ∘ p) * (Vᴴ * (K * Kᴴ) * (V * Vᴴ)) := by
              rw [hV_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (Complex.ofReal ∘ p) * Q) * Vᴴ := by
              simp only [Q, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hV_left, Matrix.one_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have htr_rhs : P.trace = ∑ i : Fin n, (p i : ℂ) := by
    rw [hP_spec, Matrix.trace_mul_cycle, hV_left, Matrix.one_mul, Matrix.trace]
    simp [Matrix.diag_apply]
  have hKh_norm : ‖Kᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hQ_diag (i : Fin n) : (Q i i).re ≤ 1 := by
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun r ↦ V r i)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hre := congrArg Complex.re (by rw [hV_left, Matrix.one_apply_eq] : (Vᴴ * V) i i = 1)
        rw [Matrix.mul_apply, Complex.one_re, Complex.re_sum] at hre
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hre
        rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      nlinarith [norm_nonneg v]
    have hQii : Q i i = ⟪Kᴴ.toEuclideanLin v, Kᴴ.toEuclideanLin v⟫_ℂ := by
      have hQ_dot : Q i i = star v.ofLp ⬝ᵥ ((K * Kᴴ) *ᵥ v.ofLp) := by
        dsimp only [Q]; rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
          Pi.star_apply, Matrix.mulVec, v, Finset.mul_sum]
      rw [hQ_dot, star_dotProduct_mulVec_eq_inner]
      have hcomp : (K * Kᴴ).toEuclideanLin v = K.toEuclideanLin (Kᴴ.toEuclideanLin v) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hcomp, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [show (Q i i).re = ‖Kᴴ.toEuclideanLin v‖ ^ 2 by
      rw [hQii]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _]
    have h1 : ‖Kᴴ.toEuclideanLin v‖ ≤ 1 := by
      change ‖WithLp.toLp 2 (Kᴴ *ᵥ v.ofLp)‖ ≤ 1
      simpa [hv_norm] using (Matrix.l2_opNorm_mulVec Kᴴ v).trans
        (mul_le_mul_of_nonneg_right hKh_norm (norm_nonneg v))
    nlinarith [norm_nonneg (Kᴴ.toEuclideanLin v)]
  rw [htr_lhs, htr_rhs, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Complex.re_ofReal_mul, Complex.ofReal_re]
  exact mul_le_of_le_one_right (hP.eigenvalues_nonneg i) (hQ_diag i)

end L2Op

section Frobenius

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_norm_sq_roots_of_isStarNormal {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) [hX : IsStarNormal X] :
    ‖X‖ ^ 2 = (X.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
  obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular X
  let T : Matrix (Fin n) (Fin n) ℂ := star U * X * U
  have hU_right : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hT_norm : IsStarNormal T := by
    rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose]
    have hT_eq : T = Uᴴ * X * U := by simp [T, Matrix.star_eq_conjTranspose]
    have hT_star : Tᴴ = Uᴴ * Xᴴ * U := by
      rw [hT_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hX_comm : Xᴴ * X = X * Xᴴ := by
      simpa [Matrix.star_eq_conjTranspose] using hX.star_comm_self.eq
    calc Tᴴ * T = Uᴴ * Xᴴ * (U * Uᴴ) * X * U := by rw [hT_star, hT_eq]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Xᴴ * X) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (X * Xᴴ) * U := by rw [hX_comm]
      _ = Uᴴ * X * (U * Uᴴ) * Xᴴ * U := by
            rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = T * Tᴴ := by rw [hT_star, hT_eq]; simp only [Matrix.mul_assoc]
  have hT_diag : T.IsDiag := htri.isDiag_of_isStarNormal
  have hFrob_T : ‖T‖ ^ 2 = ∑ i : Fin n, ‖T i i‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
    refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [hT_diag hji.symm, norm_zero, zero_pow two_ne_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h)
  have hFrob_X : ‖T‖ ^ 2 = ‖X‖ ^ 2 := by
    simpa [T, Matrix.star_eq_conjTranspose] using Matrix.frobenius_norm_sq_conj_unitary U X hU
  rw [← hFrob_X, hFrob_T,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri,
    Multiset.map_map]; rfl

/-- **Proposition 3.4 (trace inequality, `\eqref{tr}`)**: if `X` is normal and
`fromBlocks A X Xᴴ B` is positive semidefinite, then `Re Tr(Xᴴ * X) ≤ Re Tr(A * B)`. -/
theorem re_trace_conjTranspose_mul_self_le_re_trace_mul_of_isStarNormal {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ} [IsStarNormal X]
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ((Xᴴ * X).trace).re ≤ ((A * B).trace).re := by
  obtain ⟨hA, hB⟩ := posSemidef_fromBlocks_diag hM
  obtain ⟨K, hK, hX_fac⟩ := posSemidef_fromBlocks_exists_contraction_mul_sqrt hM
  let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt A * K
  let T : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt B
  have hT_herm : T.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hSA_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hTS_gram : (T * S)ᴴ * (T * S) = Kᴴ * (CFC.sqrt A * B * CFC.sqrt A) * K := by
    calc (T * S)ᴴ * (T * S) = Kᴴ * CFC.sqrt A * (T * T) * CFC.sqrt A * K := by
          simp [S, Matrix.conjTranspose_mul, hT_herm.eq, hSA_herm.eq, Matrix.mul_assoc]
      _ = Kᴴ * (CFC.sqrt A * B * CFC.sqrt A) * K := by
          rw [CFC.sqrt_mul_sqrt_self B hB.nonneg]; simp only [Matrix.mul_assoc]
  have hP_psd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    simpa [hSA_herm.eq] using hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  have htr_norm (M : Matrix (Fin n) (Fin n) ℂ) : ‖M‖ ^ 2 = ((Mᴴ * M).trace).re :=
    congrArg Complex.re (by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace)
  have hchar : (T * S).charpoly = X.charpoly := by
    rw [hX_fac, Matrix.mul_assoc, Matrix.charpoly_mul_comm]
    simp only [S, T, Matrix.mul_assoc]
  rw [← htr_norm X, frobenius_norm_sq_eq_sum_norm_sq_roots_of_isStarNormal X, ← hchar]
  refine (Matrix.sum_norm_sq_roots_charpoly_le_frobenius_norm_sq (T * S)).trans ?_
  rw [htr_norm (T * S), hTS_gram,
    show ((Kᴴ * (CFC.sqrt A * B * CFC.sqrt A) * K).trace).re =
      ((CFC.sqrt A * B * CFC.sqrt A * (K * Kᴴ)).trace).re by
      congr 1; rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]]
  refine (re_trace_sandwich_contraction_le hP_psd hK).trans ?_
  rw [hA.trace_sqrt_mul_mul_sqrt B, Matrix.trace_mul_comm B A]

private lemma frobenius_norm_sq_fromBlocks_eq {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖Matrix.fromBlocks A X Xᴴ B‖ ^ 2 =
      ((A * A).trace).re + ((B * B).trace).re + 2 * ((Xᴴ * X).trace).re := by
  let M := Matrix.fromBlocks A X Xᴴ B
  have h1 : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have htr_M : (Mᴴ * M).trace = (A * A).trace + (B * B).trace + 2 * (Xᴴ * X).trace := by
    have hM2 : Mᴴ * M = Matrix.fromBlocks (A * A + X * Xᴴ) (A * X + X * B)
        (Xᴴ * A + B * Xᴴ) (Xᴴ * X + B * B) := by
      simp only [M, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_conjTranspose, hA.eq, hB.eq]
    rw [hM2, Matrix.trace, Fintype.sum_sum_type]
    simp only [Matrix.diag_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
    have h11 : ∑ i : Fin n, (A * A + X * Xᴴ) i i = ∑ i, (A * A) i i + ∑ i, (X * Xᴴ) i i := by
      simp [Finset.sum_add_distrib]
    have h22 : ∑ i : Fin n, (Xᴴ * X + B * B) i i = ∑ i, (Xᴴ * X) i i + ∑ i, (B * B) i i := by
      simp [Finset.sum_add_distrib]
    rw [h11, h22, show ∑ i, (X * Xᴴ) i i = ∑ i, (Xᴴ * X) i i from Matrix.trace_mul_comm X Xᴴ]
    simp only [Matrix.trace, Matrix.diag_apply]; ring
  have hre := congrArg Complex.re (h1.trans htr_M)
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] using hre

private lemma frobenius_norm_sq_add_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖A + B‖ ^ 2 = ((A * A).trace).re + ((B * B).trace).re + 2 * ((A * B).trace).re := by
  have h1 : ((‖A + B‖ ^ 2 : ℝ) : ℂ) = ((A + B)ᴴ * (A + B)).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have htr : ((A + B)ᴴ * (A + B)).trace = (A * A).trace + (B * B).trace + 2 * (A * B).trace := by
    rw [Matrix.conjTranspose_add, hA.eq, hB.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm B A]; ring
  have hre := congrArg Complex.re (h1.trans htr)
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] using hre

/-- **Proposition 3.4 (sufficiency)**: if `X` is normal and `fromBlocks A X Xᴴ B` is positive
semidefinite, then `‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖` in the Frobenius norm. -/
theorem frobenius_norm_fromBlocks_le_of_isStarNormal {n : ℕ}
    {A X B : Matrix (Fin n) (Fin n) ℂ} [IsStarNormal X]
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖ := by
  obtain ⟨hA, hB⟩ := posSemidef_fromBlocks_diag hM
  have htr := re_trace_conjTranspose_mul_self_le_re_trace_mul_of_isStarNormal hM
  have hsq : ‖Matrix.fromBlocks A X Xᴴ B‖ ^ 2 ≤ ‖A + B‖ ^ 2 := by
    rw [frobenius_norm_sq_fromBlocks_eq hA.isHermitian hB.isHermitian,
      frobenius_norm_sq_add_eq hA.isHermitian hB.isHermitian]; linarith
  nlinarith [norm_nonneg (Matrix.fromBlocks A X Xᴴ B), norm_nonneg (A + B)]

/-- **Proposition 3.4**: the Frobenius-norm inequality `‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖` holds for
all positive semidefinite block matrices with off-diagonal block `X` if and only if `X` is
normal. -/
theorem forall_posSemidef_fromBlocks_frobenius_norm_le_iff_isStarNormal {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (∀ A B : Matrix (Fin n) (Fin n) ℂ,
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef →
      ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖) ↔
    IsStarNormal X := by
  refine ⟨fun h ↦ ?_, fun hX A B hM ↦ frobenius_norm_fromBlocks_le_of_isStarNormal hM⟩
  let A : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt (X * Xᴴ)
  let B : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt (Xᴴ * X)
  let U : Matrix (Fin n) (Fin n) ℂ := PaperLib.Matrix.polarFactor X
  have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSA_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hAU : A * U = X := PaperLib.Matrix.sqrt_mul_conjTranspose_self_mul_polarFactor X
  let Z : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := Matrix.fromRows (CFC.sqrt A) (Uᴴ * CFC.sqrt A)
  have h12 : CFC.sqrt A * (Uᴴ * CFC.sqrt A)ᴴ = X := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSA_herm.eq,
      ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA_psd.nonneg, hAU]
  have hZZh : Z * Zᴴ = Matrix.fromBlocks A X Xᴴ B := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromRows_mul_fromCols,
      show CFC.sqrt A * (CFC.sqrt A)ᴴ = A by
        rw [hSA_herm.eq, CFC.sqrt_mul_sqrt_self A hA_psd.nonneg],
      h12,
      show (Uᴴ * CFC.sqrt A) * (CFC.sqrt A)ᴴ = Xᴴ by
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
          congrArg Matrix.conjTranspose h12,
      show (Uᴴ * CFC.sqrt A) * (Uᴴ * CFC.sqrt A)ᴴ = B by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSA_herm.eq,
          ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ (CFC.sqrt A) (CFC.sqrt A),
          CFC.sqrt_mul_sqrt_self A hA_psd.nonneg, Matrix.mul_assoc Uᴴ A U, hAU]
        exact PaperLib.Matrix.conjTranspose_polarFactor_mul_self_eq_sqrt X]
  have hA_sq : A * A = X * Xᴴ :=
    CFC.sqrt_mul_sqrt_self (X * Xᴴ) (Matrix.posSemidef_self_mul_conjTranspose X).nonneg
  have hB_sq : B * B = Xᴴ * X :=
    CFC.sqrt_mul_sqrt_self (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have htr_A : (A * A).trace = (Xᴴ * X).trace := by rw [hA_sq, Matrix.trace_mul_comm]
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (h A B (hZZh ▸ Matrix.posSemidef_self_mul_conjTranspose Z)) 2
  rw [frobenius_norm_sq_fromBlocks_eq hA_psd.isHermitian hB_psd.isHermitian,
    frobenius_norm_sq_add_eq hA_psd.isHermitian hB_psd.isHermitian, htr_A, hB_sq] at hsq
  have hdiff_sq : ‖A - B‖ ^ 2 ≤ 0 := by
    rw [sub_eq_add_neg, frobenius_norm_sq_add_eq hA_psd.isHermitian hB_psd.isHermitian.neg,
      neg_mul_neg, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, htr_A, hB_sq]; linarith
  have hAB_eq : A = B :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (A - B)]))
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose, ← hB_sq, ← hA_sq, hAB_eq]

end Frobenius

end Papers.arxiv_2111_15180
