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

public import Papers.arxiv_2110_13328.PreconditionedInertia

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Eigenvalue Bounds for Exact Block-Diagonal Preconditioning (`M⁻¹ * K`)

Exact characteristic polynomial factorization, eigenvalue multiplicities, and spectral interval
bounds for the preconditioned double saddle-point system `M⁻¹ * K` (`arXiv:2110.13328`,
Section 3.2).

## Main declarations

- Helper lemmas: `hasFullRowRank_of_posDef_mul_inv_mul_transpose`, `card_le_of_hasFullRowRank`,
  `goldenPoly_eq_prod_roots`, `charpoly_goldenBlock_finTwo`, `charpoly_goldenBlock_fromBlocks`,
  `charpoly_tripleMat_precCubicPoly`.
- Theorem 3 (`\label{thm:bounds_prec_d0}`) and the `D = E = 0` specialization (Cai et al.
  Theorem 2.2): `charpoly_inv_precondM_mul_saddleK_d0`, `thm_bounds_prec_d0`,
  `thm_bounds_prec_d0_e0`.
- Theorem 4 (`\label{thm:bounds_prec}`): `thm_bounds_prec`, proving all four spectral interval
  bounds directly from the eigenvector system without full-row-rank assumptions on `B` or `C`.

## Source correspondence

Corresponds to `bg22_tech_report.tex` (`arXiv:2110.13328`):
- Section 3.2 (`\label{sec:prec_eig_unreg}`, lines 659–662): `thm_bounds_prec_d0_e0`.
- Section 3.2 (`\label{thm:bounds_prec_d0}`, lines 663–738): `charpoly_inv_precondM_mul_saddleK_d0`,
  `thm_bounds_prec_d0`.
- Section 3.2 (`\label{thm:bounds_prec}`, lines 740–865): `thm_bounds_prec`.
-/

public section

open Matrix Polynomial
open scoped Finset MatrixOrder

namespace Papers.arxiv_2110_13328

/-! ### 1. Full-Row-Rank, Block-Diagonal, and Reference Characteristic Polynomial Helpers -/

section Helpers

/-- If `B * A⁻¹ * Bᵀ` is positive definite, then `B` has full row rank. -/
theorem hasFullRowRank_of_posDef_mul_inv_mul_transpose {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} (hBA : (B * A⁻¹ * Bᵀ).PosDef) :
    B.HasFullRowRank := by
  have := Fintype.ofFinite ι₂
  classical
  rw [hasFullRowRank_iff_transpose_mulVec_injective]
  intro y₁ y₂ hy
  have hsub : (B * A⁻¹ * Bᵀ) *ᵥ (y₁ - y₂) = 0 := by
    rw [mulVec_sub, ← mulVec_mulVec y₁ (B * A⁻¹) Bᵀ, ← mulVec_mulVec y₂ (B * A⁻¹) Bᵀ, hy,
      sub_self]
  exact sub_eq_zero.mp (hBA.mulVec_injective (by simpa only [mulVec_zero] using hsub))

/-- If `B : Matrix ι₂ ι₁ ℝ` has full row rank, then `Fintype.card ι₂ ≤ Fintype.card ι₁`. -/
theorem card_le_of_hasFullRowRank {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {B : Matrix ι₂ ι₁ ℝ} (hB : B.HasFullRowRank) : Fintype.card ι₂ ≤ Fintype.card ι₁ := by
  have hr : B.rank = Fintype.card ι₂ :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mp hB.surjective_mulVec
  exact hr ▸ B.rank_le_card_width

/-- Linear factorization `X ^ 2 - X - 1 = (X - (1 - √5)/2) * (X - (1 + √5)/2)` over `ℝ`. -/
theorem goldenPoly_eq_prod_roots :
    (X ^ 2 - X - 1 : ℝ[X]) =
      (X - C ((1 - Real.sqrt 5) / 2)) * (X - C ((1 + Real.sqrt 5) / 2)) := by
  apply Polynomial.funext
  intro x
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C]
  ring_nf
  rw [hs]
  ring

/-- Characteristic polynomial of the `2 × 2` golden-ratio block `[[1, 1], [1, 0]]`. -/
theorem charpoly_goldenBlock_finTwo :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      X ^ 2 - X - 1 := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- Characteristic polynomial of `fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0`. -/
theorem charpoly_goldenBlock_fromBlocks :
    (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly =
      X ^ 2 - X - 1 := by
  have hre : Matrix.reindex (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) finSumFinEquiv
      (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Matrix.of ![![(1 : ℝ), 1], ![1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv, fromBlocks, Fin.addCases]
  rw [← Matrix.charpoly_reindex (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2), hre,
    charpoly_goldenBlock_finTwo]

/-- Characteristic polynomial of the normalized `3 × 3` block `tripleMat 1 1 √δ 0 (1 - δ)` equals
`precCubicPoly δ` whenever `0 ≤ δ`. -/
theorem charpoly_tripleMat_precCubicPoly {δ : ℝ} (hδ : 0 ≤ δ) :
    (tripleMat 1 1 (Real.sqrt δ) 0 (1 - δ)).charpoly = precCubicPoly δ := by
  rw [charpoly_tripleMat]
  apply Polynomial.funext
  intro x
  simp only [cubicPoly_eval, precCubicPoly_eval]
  have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
  ring_nf
  rw [hs]
  ring

private lemma charpoly_blockDiagonal_aux {m o R : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq o] [Fintype o] [CommRing R] (M : o → Matrix m m R) :
    (Matrix.blockDiagonal M).charpoly = ∏ i, (M i).charpoly := by
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal fun i ↦ (M i).charmatrix := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hij : i₁ = i₂
    · subst hij
      by_cases hjj : j₁ = j₂ <;> simp [hjj]
    · have hne : (j₁, i₁) ≠ (j₂, i₂) := fun h ↦ hij (Prod.mk.inj h).2
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal_apply_ne _ _ _ hij,
        Matrix.blockDiagonal_apply_ne _ _ _ hij, map_zero, neg_zero]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal]
  rfl

private lemma charpoly_transpose_mul_mul_of_orthonormal {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Q : Matrix α β ℝ} (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1)
    (M : Matrix α α ℝ) : (Qᵀ * M * Q).charpoly = M.charpoly := by
  have hQT : Qᵀ.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, transpose_transpose]
    exact hQQT
  have hcard : Fintype.card β = Fintype.card α :=
    le_antisymm (isOrthonormalCols_iff.mpr hQTQ).card_le hQT.card_le
  have h := Matrix.charpoly_mul_comm' (Qᵀ * M) Q
  rw [← Matrix.mul_assoc Q Qᵀ M, hQQT, Matrix.one_mul, hcard] at h
  exact (Polynomial.isRegular_X_pow (Fintype.card α)).left h

private lemma eq_zero_of_mul_transpose_eq_zero {α β : Type*} [Fintype β]
    {M : Matrix α β ℝ} (hM : M * Mᵀ = 0) : M = 0 := by
  ext i j
  have hdiag : (M * Mᵀ) i i = 0 := by rw [hM, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag
  have hsq : ∑ k : β, M i k ^ 2 = 0 := by
    simpa only [transpose_apply, sq] using hdiag
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (M i k)).mp hsq j
    (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hj

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  have h : v ⬝ᵥ v = star v ⬝ᵥ v := by rw [star_trivial]
  rw [h, dotProduct_star_self_eq_zero]

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := by
    simpa only [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact lt_of_le_of_ne hnn fun h0 ↦ hv ((dotProduct_self_eq_zero_iff v).mp h0.symm)

private lemma sq_dotProduct_le_dotProduct_mul_dotProduct {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private lemma mul_le_inv_of_cauchy_schwarz {a b c m : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : 0 < m)
    (hmb : m * b ≤ a) (hcs : a ^ 2 ≤ c * b) : a ≤ m⁻¹ * c := by
  by_cases ha0 : a = 0
  · rw [ha0]
    exact mul_nonneg (inv_nonneg.mpr hm.le) hc
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : m * a ^ 2 ≤ c * a := by
      calc m * a ^ 2 ≤ m * (c * b) := mul_le_mul_of_nonneg_left hcs hm.le
        _ = c * (m * b) := by ring
        _ ≤ c * a := mul_le_mul_of_nonneg_left hmb hc
    have h2 : m * a ≤ c := le_of_mul_le_mul_right (by nlinarith : m * a * a ≤ c * a) ha_pos
    exact (le_inv_mul_iff₀ hm).mpr h2

end Helpers

/-! ### 2. Theorem 3 (`D = 0`) and Unregularized Case (`D = E = 0`) -/

section PreconditionedD0

private lemma precCubicPoly_prod_roots_props {ι₃ : Type*} (s : Finset ι₃) (δ : ι₃ → ℝ)
    (hδ : ∀ j ∈ s, 0 < δ j ∧ δ j ≤ 1) :
    let q := ∏ j ∈ s, precCubicPoly (δ j)
    q ≠ 0 ∧
      q.Splits ∧
      q.roots.count 1 = 0 ∧
      q.roots.count ((1 - Real.sqrt 5) / 2) = 0 ∧
      q.roots.count ((1 + Real.sqrt 5) / 2) = 0 ∧
      q.roots.countP (fun μ ↦ zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) = s.card ∧
      q.roots.countP (fun μ ↦ zetaPlusMin ≤ μ ∧ μ < 1) = s.card ∧
      q.roots.countP (fun μ ↦ (1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax) = s.card ∧
      (∀ μ ∈ q.roots,
        (zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) ∨
        (zetaPlusMin ≤ μ ∧ μ < 1) ∨
        ((1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax)) := by
  classical
  have hs5 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨_, hzp, _, _, _, _, _, hzm_gm, hzp_1, hgp_zx⟩ := cor1_modelCubicPoly
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    refine ⟨one_ne_zero, Splits.one, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp⟩
  | @insert j s hj ih =>
    have hj_mem : j ∈ insert j s := Finset.mem_insert_self j s
    have hs_mem : ∀ i ∈ s, 0 < δ i ∧ δ i ≤ 1 := fun i hi ↦
      hδ i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_ne, ih_sp, ih_c1, ih_cm, ih_cp, ih_i1, ih_i2, ih_i3, ih_mem⟩ := ih hs_mem
    obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hfac⟩ :=
      precCubicPoly_exists_three_roots (hδ j hj_mem).1 (hδ j hj_mem).2
    have hlin_ne : (X - C r₁) * (X - C r₂) * (X - C r₃) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)) (X_sub_C_ne_zero r₃)
    have hpj_ne : precCubicPoly (δ j) ≠ 0 := hfac ▸ hlin_ne
    have hpj_sp : (precCubicPoly (δ j)).Splits := by
      rw [hfac]
      exact ((Splits.X_sub_C r₁).mul (Splits.X_sub_C r₂)).mul (Splits.X_sub_C r₃)
    have hpj_roots : (precCubicPoly (δ j)).roots = r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0 := by
      rw [hfac, roots_mul hlin_ne,
        roots_mul (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)),
        roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
      rfl
    have hprod_eq : ∏ i ∈ insert j s, precCubicPoly (δ i) =
        precCubicPoly (δ j) * ∏ i ∈ s, precCubicPoly (δ i) := Finset.prod_insert hj
    have hq_ne : (∏ i ∈ insert j s, precCubicPoly (δ i)) ≠ 0 := by
      rw [hprod_eq]
      exact mul_ne_zero hpj_ne ih_ne
    have hq_roots : (∏ i ∈ insert j s, precCubicPoly (δ i)).roots =
        r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0 + (∏ i ∈ s, precCubicPoly (δ i)).roots := by
      rw [hprod_eq, roots_mul (mul_ne_zero hpj_ne ih_ne), hpj_roots]
    have hg_ord1 : (1 - Real.sqrt 5) / 2 < 1 := by linarith
    have hg_ord2 : 1 < (1 + Real.sqrt 5) / 2 := by linarith
    have hr1_ne_1 : r₁ ≠ 1 := by linarith [hr₁.2]
    have hr2_ne_1 : r₂ ≠ 1 := hr₂.2.ne
    have hr3_ne_1 : r₃ ≠ 1 := by linarith [hr₃.1]
    have hr1_ne_gm : r₁ ≠ (1 - Real.sqrt 5) / 2 := hr₁.2.ne
    have hr2_ne_gm : r₂ ≠ (1 - Real.sqrt 5) / 2 := by linarith [hr₂.1]
    have hr3_ne_gm : r₃ ≠ (1 - Real.sqrt 5) / 2 := by linarith [hr₃.1]
    have hr1_ne_gp : r₁ ≠ (1 + Real.sqrt 5) / 2 := by linarith [hr₁.2]
    have hr2_ne_gp : r₂ ≠ (1 + Real.sqrt 5) / 2 := by linarith [hr₂.2]
    have hr3_ne_gp : r₃ ≠ (1 + Real.sqrt 5) / 2 := hr₃.1.ne'
    have hnot1_2 : ¬ (zetaMinus ≤ r₂ ∧ r₂ < (1 - Real.sqrt 5) / 2) := fun h ↦ by linarith [hr₂.1]
    have hnot1_3 : ¬ (zetaMinus ≤ r₃ ∧ r₃ < (1 - Real.sqrt 5) / 2) := fun h ↦ by linarith [hr₃.1]
    have hnot2_1 : ¬ (zetaPlusMin ≤ r₁ ∧ r₁ < 1) := fun h ↦ by linarith [hr₁.2]
    have hnot2_3 : ¬ (zetaPlusMin ≤ r₃ ∧ r₃ < 1) := fun h ↦ by linarith [hr₃.1]
    have hnot3_1 : ¬ ((1 + Real.sqrt 5) / 2 < r₁ ∧ r₁ ≤ zetaPlusMax) :=
      fun h ↦ by linarith [hr₁.2]
    have hnot3_2 : ¬ ((1 + Real.sqrt 5) / 2 < r₂ ∧ r₂ ≤ zetaPlusMax) :=
      fun h ↦ by linarith [hr₂.2]
    refine ⟨hq_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hprod_eq]; exact hpj_sp.mul ih_sp
    · rw [hq_roots, Multiset.count_add, ih_c1, add_zero, Multiset.count_cons_of_ne hr1_ne_1.symm,
        Multiset.count_cons_of_ne hr2_ne_1.symm, Multiset.count_cons_of_ne hr3_ne_1.symm,
        Multiset.count_zero]
    · rw [hq_roots, Multiset.count_add, ih_cm, add_zero, Multiset.count_cons_of_ne hr1_ne_gm.symm,
        Multiset.count_cons_of_ne hr2_ne_gm.symm, Multiset.count_cons_of_ne hr3_ne_gm.symm,
        Multiset.count_zero]
    · rw [hq_roots, Multiset.count_add, ih_cp, add_zero, Multiset.count_cons_of_ne hr1_ne_gp.symm,
        Multiset.count_cons_of_ne hr2_ne_gp.symm, Multiset.count_cons_of_ne hr3_ne_gp.symm,
        Multiset.count_zero]
    · rw [hq_roots, Multiset.countP_add, ih_i1, Finset.card_insert_of_notMem hj,
        Multiset.countP_cons, ite_eq_left hr₁, Multiset.countP_cons, ite_eq_right hnot1_2,
        Multiset.countP_cons, ite_eq_right hnot1_3, Multiset.countP_zero]
      omega
    · rw [hq_roots, Multiset.countP_add, ih_i2, Finset.card_insert_of_notMem hj,
        Multiset.countP_cons, ite_eq_right hnot2_1, Multiset.countP_cons, ite_eq_left hr₂,
        Multiset.countP_cons, ite_eq_right hnot2_3, Multiset.countP_zero]
      omega
    · rw [hq_roots, Multiset.countP_add, ih_i3, Finset.card_insert_of_notMem hj,
        Multiset.countP_cons, ite_eq_right hnot3_1, Multiset.countP_cons, ite_eq_right hnot3_2,
        Multiset.countP_cons, ite_eq_left hr₃, Multiset.countP_zero]
      omega
    · intro μ hμ
      rw [hq_roots, Multiset.mem_add] at hμ
      rcases hμ with hμj | hμs
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hμj
        rcases hμj with rfl | rfl | rfl
        · exact Or.inl hr₁
        · exact Or.inr (Or.inl hr₂)
        · exact Or.inr (Or.inr hr₃)
      · exact ih_mem μ hμs

/-- Exact characteristic polynomial factorization of `M⁻¹ * K` when `D = 0` via orthogonal
block-diagonalization of `splitPrecondK`. -/
theorem charpoly_inv_precondM_mul_saddleK_d0
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    (hA : A.PosDef) (hE : E.PosSemidef) (hS₁ : (schur1 A B 0).PosDef)
    (hS₂ : (schur2 A B C 0 E).PosDef) :
    let Ctilde := hS₂.invSqrt * C * hS₁.invSqrt
    let hCCt : (Ctilde * Ctildeᵀ).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_mul_conjTranspose_self Ctilde
    let δ := hCCt.eigenvalues
    Fintype.card ι₂ ≤ Fintype.card ι₁ ∧
      C.rank ≤ Fintype.card ι₂ ∧
      C.rank + Cᵀ.nullity = Fintype.card ι₃ ∧
      (∀ j : ι₃, δ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ((precondM A B C 0 E)⁻¹ * saddleK A B C 0 E).charpoly =
        (X - 1) ^ (Fintype.card ι₁ - Fintype.card ι₂ + Cᵀ.nullity) *
          (X ^ 2 - X - 1) ^ (Fintype.card ι₂ - C.rank) *
          ∏ j ∈ Finset.univ.filter (fun j : ι₃ ↦ 0 < δ j), precCubicPoly (δ j) := by
  classical
  intro Ctilde hCCt δ
  let Btilde : Matrix ι₂ ι₁ ℝ := hS₁.invSqrt * B * hA.invSqrt
  let Etilde : Matrix ι₃ ι₃ ℝ := hS₂.invSqrt * E * hS₂.invSqrt
  have hBBt : Btilde * Btildeᵀ = 1 := by
    simpa only [Btilde, Matrix.mul_zero, Matrix.zero_mul, add_zero] using
      normalizedB_mul_transpose_add_normalizedD hA hS₁ (D := 0)
  have hCE : Ctilde * Ctildeᵀ + Etilde = 1 :=
    normalizedC_mul_transpose_add_normalizedE hS₁ hS₂
  have hCCt_psd : (Ctilde * Ctildeᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (PosSemidef.one : (1 : Matrix ι₂ ι₂ ℝ).PosSemidef).mul_mul_conjTranspose_same Ctilde
  have hEtilde_psd : Etilde.PosSemidef := by
    simpa only [Etilde, conjTranspose_eq_transpose_of_trivial, hS₂.isSymm_invSqrt.eq] using
      hE.mul_mul_conjTranspose_same hS₂.invSqrt
  have hδ0 : ∀ j : ι₃, 0 ≤ δ j := fun j ↦ hCCt_psd.eigenvalues_nonneg j
  have hδ1 : ∀ j : ι₃, δ j ≤ 1 := by
    intro j
    let v : ι₃ → ℝ := ⇑(hCCt.eigenvectorBasis j)
    have hv_dot : v ⬝ᵥ v = 1 := by
      have hnorm : ‖hCCt.eigenvectorBasis j‖ ^ 2 = 1 := by
        simp [hCCt.eigenvectorBasis.orthonormal.1 j]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at hnorm
      exact hnorm
    have hv_eig : (Ctilde * Ctildeᵀ) *ᵥ v = δ j • v := hCCt.mulVec_eigenvectorBasis j
    have hE_eq : Etilde = 1 - Ctilde * Ctildeᵀ := eq_sub_of_add_eq' hCE
    have hv_nonneg : 0 ≤ v ⬝ᵥ Etilde *ᵥ v := by
      simpa only [star_trivial] using hEtilde_psd.dotProduct_mulVec_nonneg v
    rw [hE_eq, sub_mulVec, one_mulVec, dotProduct_sub, hv_eig, dotProduct_smul, smul_eq_mul,
      hv_dot, mul_one] at hv_nonneg
    linarith
  let Z0 := {j : ι₃ // δ j = 0}
  let Zp := {j : ι₃ // 0 < δ j}
  let e₃ : Z0 ⊕ Zp ≃ ι₃ :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun j ↦
        if hj : δ j = 0 then Sum.inl ⟨j, hj⟩
        else Sum.inr ⟨j, lt_of_le_of_ne (hδ0 j) (Ne.symm hj)⟩
      left_inv := fun x ↦ by
        rcases x with ⟨j, hj⟩ | ⟨j, hj⟩
        · simp [hj]
        · simp [hj.ne']
      right_inv := fun j ↦ by
        by_cases hj : δ j = 0 <;> simp [hj] }
  have hCtilde_rk : Ctilde.rank = C.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det hS₁.invSqrt _
        ((Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit_invSqrt),
      Matrix.rank_mul_eq_right_of_isUnit_det hS₂.invSqrt _
        ((Matrix.isUnit_iff_isUnit_det _).mp hS₂.isUnit_invSqrt)]
  have hZp_card : Fintype.card Zp = C.rank := by
    have hrk : (Ctilde * Ctildeᵀ).rank = Fintype.card {j : ι₃ // δ j ≠ 0} :=
      hCCt.rank_eq_card_non_zero_eigs
    have hCCt_rk : (Ctilde * Ctildeᵀ).rank = Ctilde.rank := Matrix.rank_self_mul_transpose Ctilde
    have heq : Fintype.card Zp = Fintype.card {j : ι₃ // δ j ≠ 0} :=
      Fintype.card_congr
        { toFun := fun j ↦ ⟨j.1, j.2.ne'⟩
          invFun := fun j ↦ ⟨j.1, lt_of_le_of_ne (hδ0 j.1) (Ne.symm j.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, ← hrk, hCCt_rk, hCtilde_rk]
  have hC_rn : C.rank + Cᵀ.nullity = Fintype.card ι₃ := by
    rw [← Matrix.rank_transpose C]; exact Cᵀ.rank_add_nullity
  have hZ0_card : Fintype.card Z0 = Cᵀ.nullity := by
    have hsum : Fintype.card Z0 + Fintype.card Zp = Fintype.card ι₃ := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr e₃
    omega
  let V : Matrix ι₃ ι₃ ℝ := (hCCt.eigenvectorUnitary : Matrix ι₃ ι₃ ℝ)
  have hVTV : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self hCCt.eigenvectorUnitary
    simpa only [V, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hVVT : V * Vᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hCCt.eigenvectorUnitary
    simpa only [V, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h
  have hV_diag : Vᵀ * (Ctilde * Ctildeᵀ) * V = diagonal δ := by
    have h := hCCt.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [V, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using h
  let V0 : Matrix ι₃ Z0 ℝ := V.submatrix id Subtype.val
  let Vp : Matrix ι₃ Zp ℝ := V.submatrix id Subtype.val
  let Q₃ : Matrix ι₃ (Z0 ⊕ Zp) ℝ := fromCols V0 Vp
  have he₃_l : ∀ a : Z0, e₃ (Sum.inl a) = a.1 := fun _ ↦ rfl
  have he₃_r : ∀ a : Zp, e₃ (Sum.inr a) = a.1 := fun _ ↦ rfl
  have hQ₃_sub : Q₃ = V.submatrix id e₃ := by ext i (j | j) <;> rfl
  have hQ₃TQ₃ : Q₃ᵀ * Q₃ = 1 := by
    rw [hQ₃_sub]
    ext a b
    have h := congrFun (congrFun hVTV (e₃ a)) (e₃ b)
    simp only [Matrix.mul_apply, transpose_apply] at h
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    by_cases hab : a = b
    · subst hab
      simpa only [Matrix.one_apply_eq] using h
    · have hne : e₃ a ≠ e₃ b := e₃.injective.ne hab
      simpa only [Matrix.one_apply_ne hab, Matrix.one_apply_ne hne] using h
  have hQ₃Q₃T : Q₃ * Q₃ᵀ = 1 := by
    rw [hQ₃_sub]
    ext a b
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    rw [Fintype.sum_equiv e₃ (fun x ↦ V a (e₃ x) * V b (e₃ x)) (fun y ↦ V a y * V b y)
      (fun _ ↦ rfl)]
    have h := congrFun (congrFun hVVT a) b
    simpa only [Matrix.mul_apply, transpose_apply] using h
  have hV0_zero : V0ᵀ * Ctilde = 0 := by
    apply eq_zero_of_mul_transpose_eq_zero
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc V0ᵀ Ctilde _,
      ← Matrix.mul_assoc Ctilde Ctildeᵀ V0, ← Matrix.mul_assoc V0ᵀ _ V0]
    ext a b
    have h := congrFun (congrFun hV_diag a.1) b.1
    have hzero : diagonal δ a.1 b.1 = 0 := by
      by_cases hab : a.1 = b.1
      · rw [hab, diagonal_apply_eq]; exact b.2
      · exact diagonal_apply_ne _ hab
    rw [hzero] at h
    simpa only [V0, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      Matrix.zero_apply] using h
  have hVp_gram : Vpᵀ * (Ctilde * Ctildeᵀ) * Vp = diagonal (fun j : Zp ↦ δ j.1) := by
    ext a b
    have h := congrFun (congrFun hV_diag a.1) b.1
    by_cases hab : a = b
    · subst hab
      simpa only [Vp, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
        diagonal_apply_eq] using h
    · have hne : a.1 ≠ b.1 := fun h1 ↦ hab (Subtype.ext h1)
      simpa only [Vp, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
        diagonal_apply_ne _ hab, diagonal_apply_ne _ hne] using h
  let D_invSqrt : Matrix Zp Zp ℝ := diagonal (fun j : Zp ↦ (Real.sqrt (δ j.1))⁻¹)
  let D_sqrt : Matrix Zp Zp ℝ := diagonal (fun j : Zp ↦ Real.sqrt (δ j.1))
  let W₁ : Matrix ι₂ Zp ℝ := Ctildeᵀ * Vp * D_invSqrt
  have hW₁_orth : W₁.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    have hDT : D_invSqrtᵀ = D_invSqrt := diagonal_transpose _
    calc W₁ᵀ * W₁
        = D_invSqrt * (Vpᵀ * (Ctilde * Ctildeᵀ) * Vp) * D_invSqrt := by
          simp only [W₁, transpose_mul, transpose_transpose, hDT, Matrix.mul_assoc]
      _ = D_invSqrt * diagonal (fun j : Zp ↦ δ j.1) * D_invSqrt := by rw [hVp_gram]
      _ = 1 := by
          ext a b
          by_cases hab : a = b
          · subst hab
            have hpos : 0 < δ a.1 := a.2
            dsimp only [D_invSqrt]
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq]
            have hsq : Real.sqrt (δ a.1) * Real.sqrt (δ a.1) = δ a.1 :=
              Real.mul_self_sqrt hpos.le
            have hne : Real.sqrt (δ a.1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            calc (Real.sqrt (δ a.1))⁻¹ * δ a.1 * (Real.sqrt (δ a.1))⁻¹
                = (Real.sqrt (δ a.1))⁻¹ * (Real.sqrt (δ a.1) * Real.sqrt (δ a.1)) *
                    (Real.sqrt (δ a.1))⁻¹ := by rw [hsq]
              _ = ((Real.sqrt (δ a.1))⁻¹ * Real.sqrt (δ a.1)) *
                    (Real.sqrt (δ a.1) * (Real.sqrt (δ a.1))⁻¹) := by ring
              _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, mul_one]
          · dsimp only [D_invSqrt]
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_apply_ne _ hab,
              one_apply_ne hab]
  have hC_rk_le : C.rank ≤ Fintype.card ι₂ := hZp_card ▸ hW₁_orth.card_le
  obtain ⟨W₀, hW₀_orth, hW₁₀, hWW_sum⟩ := exists_isOrthonormalCols_compl_of_fintype hW₁_orth
  let ι_W0 := Fin (Fintype.card ι₂ - Fintype.card Zp)
  let Q₂ : Matrix ι₂ (ι_W0 ⊕ Zp) ℝ := fromCols W₀ W₁
  have hW₀₁ : W₀ᵀ * W₁ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hW₁₀
  have hQ₂TQ₂ : Q₂ᵀ * Q₂ = 1 := by
    dsimp only [Q₂]
    rw [transpose_fromCols, fromRows_mul_fromCols, hW₀₁, hW₁₀, isOrthonormalCols_iff.mp hW₀_orth,
      isOrthonormalCols_iff.mp hW₁_orth, fromBlocks_one]
  have hQ₂Q₂T : Q₂ * Q₂ᵀ = 1 := by
    dsimp only [Q₂]
    rw [transpose_fromCols, fromCols_mul_fromRows, add_comm, hWW_sum]
  have hD_prod : D_invSqrt * D_sqrt = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      dsimp only [D_invSqrt, D_sqrt]
      rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr a.2).ne'
    · dsimp only [D_invSqrt, D_sqrt]
      rw [diagonal_mul_diagonal, diagonal_apply_ne _ hab, one_apply_ne hab]
  have hVpC : Vpᵀ * Ctilde = D_sqrt * W₁ᵀ := by
    have hW₁D : W₁ * D_sqrt = Ctildeᵀ * Vp := by
      dsimp only [W₁]
      rw [Matrix.mul_assoc, hD_prod, Matrix.mul_one]
    have hDT : D_sqrtᵀ = D_sqrt := diagonal_transpose _
    calc Vpᵀ * Ctilde = (Ctildeᵀ * Vp)ᵀ := by rw [transpose_mul, transpose_transpose]
      _ = (W₁ * D_sqrt)ᵀ := by rw [hW₁D]
      _ = D_sqrt * W₁ᵀ := by rw [transpose_mul, hDT]
  have hQ₃CQ₂ : Q₃ᵀ * Ctilde * Q₂ = fromBlocks 0 0 0 D_sqrt := by
    dsimp only [Q₃, Q₂]
    calc (fromCols V0 Vp)ᵀ * Ctilde * fromCols W₀ W₁
        = fromRows V0ᵀ Vpᵀ * Ctilde * fromCols W₀ W₁ := by rw [transpose_fromCols]
      _ = fromRows (V0ᵀ * Ctilde) (Vpᵀ * Ctilde) * fromCols W₀ W₁ := by rw [fromRows_mul]
      _ = fromRows 0 (D_sqrt * W₁ᵀ) * fromCols W₀ W₁ := by rw [hV0_zero, hVpC]
      _ = fromBlocks 0 0 (D_sqrt * (W₁ᵀ * W₀)) (D_sqrt * (W₁ᵀ * W₁)) := by
            rw [fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_assoc,
              Matrix.mul_assoc]
      _ = fromBlocks 0 0 0 D_sqrt := by
            rw [hW₁₀, isOrthonormalCols_iff.mp hW₁_orth, Matrix.mul_zero, Matrix.mul_one]
  have hQ₂CTQ₃ : Q₂ᵀ * Ctildeᵀ * Q₃ = fromBlocks 0 0 0 D_sqrt := by
    have htr := congrArg transpose hQ₃CQ₂
    have hDT : D_sqrtᵀ = D_sqrt := diagonal_transpose _
    rw [transpose_mul, transpose_mul, transpose_transpose, fromBlocks_transpose, transpose_zero,
      hDT, ← Matrix.mul_assoc] at htr
    exact htr
  have hQ₃CCtQ₃ : Q₃ᵀ * (Ctilde * Ctildeᵀ) * Q₃ =
      fromBlocks 0 0 0 (diagonal (fun j : Zp ↦ δ j.1)) := by
    rw [hQ₃_sub]
    ext (a | a) (b | b)
    · have h := congrFun (congrFun hV_diag a.1) b.1
      have h0 : diagonal δ a.1 b.1 = 0 := by
        by_cases hab : a.1 = b.1
        · rw [hab, diagonal_apply_eq]; exact b.2
        · exact diagonal_apply_ne _ hab
      rw [h0] at h
      simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, he₃_l,
        fromBlocks_apply₁₁, Matrix.zero_apply] using h
    · have h := congrFun (congrFun hV_diag a.1) b.1
      have hne : a.1 ≠ b.1 := fun h1 ↦ absurd (h1 ▸ a.2) b.2.ne'
      rw [diagonal_apply_ne _ hne] at h
      simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, he₃_l, he₃_r,
        fromBlocks_apply₁₂, Matrix.zero_apply] using h
    · have h := congrFun (congrFun hV_diag a.1) b.1
      have hne : a.1 ≠ b.1 := fun h1 ↦ absurd (h1 ▸ b.2) a.2.ne'
      rw [diagonal_apply_ne _ hne] at h
      simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, he₃_l, he₃_r,
        fromBlocks_apply₂₁, Matrix.zero_apply] using h
    · have h := congrFun (congrFun hV_diag a.1) b.1
      by_cases hab : a = b
      · subst hab
        simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, he₃_r,
          fromBlocks_apply₂₂, diagonal_apply_eq] using h
      · have hne : a.1 ≠ b.1 := fun h1 ↦ hab (Subtype.ext h1)
        simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, he₃_r,
          fromBlocks_apply₂₂, diagonal_apply_ne _ hab, diagonal_apply_ne _ hne] using h
  have hQ₃EQ₃ : Q₃ᵀ * Etilde * Q₃ =
      fromBlocks 1 0 0 (diagonal (fun j : Zp ↦ 1 - δ j.1)) := by
    have hE_eq : Etilde = 1 - Ctilde * Ctildeᵀ := eq_sub_of_add_eq' hCE
    rw [hE_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ₃TQ₃, hQ₃CCtQ₃]
    ext (a | a) (b | b)
    · by_cases hab : a = b
      · subst hab
        rw [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁, Matrix.one_apply_eq,
          Matrix.one_apply_eq, Matrix.zero_apply, sub_zero]
      · rw [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁,
          Matrix.one_apply_ne (Sum.inl_injective.ne hab), Matrix.one_apply_ne hab,
          Matrix.zero_apply, sub_zero]
    · rw [Matrix.sub_apply, fromBlocks_apply₁₂, fromBlocks_apply₁₂,
        Matrix.one_apply_ne Sum.inl_ne_inr, Matrix.zero_apply, sub_zero]
    · rw [Matrix.sub_apply, fromBlocks_apply₂₁, fromBlocks_apply₂₁,
        Matrix.one_apply_ne Sum.inr_ne_inl, Matrix.zero_apply, sub_zero]
    · by_cases hab : a = b
      · subst hab
        rw [Matrix.sub_apply, fromBlocks_apply₂₂, fromBlocks_apply₂₂,
          Matrix.one_apply_eq, diagonal_apply_eq, diagonal_apply_eq]
      · rw [Matrix.sub_apply, fromBlocks_apply₂₂, fromBlocks_apply₂₂,
          Matrix.one_apply_ne (Sum.inr_injective.ne hab), diagonal_apply_ne _ hab,
          diagonal_apply_ne _ hab, zero_sub, neg_zero]
  let U₁ : Matrix ι₁ (ι_W0 ⊕ Zp) ℝ := Btildeᵀ * Q₂
  have hU₁_orth : U₁.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    calc U₁ᵀ * U₁ = Q₂ᵀ * (Btilde * Btildeᵀ) * Q₂ := by
          simp only [U₁, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hBBt, Matrix.mul_one, hQ₂TQ₂]
  have hcard_WZ : Fintype.card (ι_W0 ⊕ Zp) = Fintype.card ι₂ := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.sub_add_cancel hW₁_orth.card_le
  have hcard_mn : Fintype.card ι₂ ≤ Fintype.card ι₁ := hcard_WZ ▸ hU₁_orth.card_le
  obtain ⟨U₀, hU₀_orth, hU₁₀, hUU_sum⟩ := exists_isOrthonormalCols_compl_of_fintype hU₁_orth
  let ι_U0 := Fin (Fintype.card ι₁ - Fintype.card (ι_W0 ⊕ Zp))
  have hιU0_card : Fintype.card ι_U0 = Fintype.card ι₁ - Fintype.card ι₂ := by
    rw [Fintype.card_fin, hcard_WZ]
  let Q₁ : Matrix ι₁ (ι_U0 ⊕ (ι_W0 ⊕ Zp)) ℝ := fromCols U₀ U₁
  have hU₀₁ : U₀ᵀ * U₁ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hU₁₀
  have hQ₁TQ₁ : Q₁ᵀ * Q₁ = 1 := by
    dsimp only [Q₁]
    rw [transpose_fromCols, fromRows_mul_fromCols, hU₀₁, hU₁₀, isOrthonormalCols_iff.mp hU₀_orth,
      isOrthonormalCols_iff.mp hU₁_orth, fromBlocks_one]
  have hQ₁Q₁T : Q₁ * Q₁ᵀ = 1 := by
    dsimp only [Q₁]
    rw [transpose_fromCols, fromCols_mul_fromRows, add_comm, hUU_sum]
  have hQ₂BQ₁ : Q₂ᵀ * Btilde * Q₁ = fromCols 0 1 := by
    have hQB : Q₂ᵀ * Btilde = U₁ᵀ := by
      simp only [U₁, transpose_mul, transpose_transpose]
    rw [hQB]
    dsimp only [Q₁]
    rw [Matrix.mul_fromCols, hU₁₀, isOrthonormalCols_iff.mp hU₁_orth]
  have hQ₁BTQ₂ : Q₁ᵀ * Btildeᵀ * Q₂ = fromRows 0 1 := by
    calc Q₁ᵀ * Btildeᵀ * Q₂ = (Q₂ᵀ * Btilde * Q₁)ᵀ := by
          conv_rhs => rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
      _ = (fromCols 0 1)ᵀ := by rw [hQ₂BQ₁]
      _ = fromRows 0 1 := by rw [transpose_fromCols, transpose_zero, transpose_one]
  let Q : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃)
      (((ι_U0 ⊕ (ι_W0 ⊕ Zp)) ⊕ (ι_W0 ⊕ Zp)) ⊕ (Z0 ⊕ Zp)) ℝ :=
    fromBlocks3 Q₁ 0 0 0 Q₂ 0 0 0 Q₃
  have hQTQ : Qᵀ * Q = 1 := by
    dsimp only [Q]
    rw [fromBlocks3_transpose, fromBlocks3_mul]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      hQ₁TQ₁, hQ₂TQ₂, hQ₃TQ₃, fromBlocks3_one]
  have hQQT : Q * Qᵀ = 1 := by
    dsimp only [Q]
    rw [fromBlocks3_transpose, fromBlocks3_mul]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      hQ₁Q₁T, hQ₂Q₂T, hQ₃Q₃T, fromBlocks3_one]
  let K_orth := Qᵀ * splitPrecondK hA hS₁ hS₂ * Q
  have hK_orth_eq : K_orth =
      fromBlocks3 1 (fromRows 0 1) 0 (fromCols 0 1) 0 (fromBlocks 0 0 0 D_sqrt)
        0 (fromBlocks 0 0 0 D_sqrt)
        (fromBlocks 1 0 0 (diagonal (fun j : Zp ↦ 1 - δ j.1))) := by
    dsimp only [K_orth]
    rw [splitPrecondK_eq_fromBlocks3 hA hS₁ hS₂]
    dsimp only [Q]
    rw [fromBlocks3_transpose, fromBlocks3_mul, fromBlocks3_mul]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero,
      zero_add, neg_zero]
    rw [hQ₁TQ₁, hQ₁BTQ₂, hQ₂BQ₁, hQ₂CTQ₃, hQ₃CQ₂, hQ₃EQ₃]
  let B₁ : Matrix (ι_U0 ⊕ Z0) (ι_U0 ⊕ Z0) ℝ := 1
  let B₂ : Matrix (Fin 2 × ι_W0) (Fin 2 × ι_W0) ℝ :=
    Matrix.blockDiagonal fun _ : ι_W0 ↦ Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  let B₃ : Matrix (Fin 3 × Zp) (Fin 3 × Zp) ℝ :=
    Matrix.blockDiagonal fun j : Zp ↦ tripleMat 1 1 (Real.sqrt (δ j.1)) 0 (1 - δ j.1)
  let D_blk := fromBlocks B₁ 0 0 (fromBlocks B₂ 0 0 B₃)
  let e : (ι_U0 ⊕ Z0) ⊕ ((Fin 2 × ι_W0) ⊕ (Fin 3 × Zp)) ≃
      ((ι_U0 ⊕ (ι_W0 ⊕ Zp)) ⊕ (ι_W0 ⊕ Zp)) ⊕ (Z0 ⊕ Zp) :=
    { toFun
        | Sum.inl (Sum.inl u) => Sum.inl (Sum.inl (Sum.inl u))
        | Sum.inl (Sum.inr z) => Sum.inr (Sum.inl z)
        | Sum.inr (Sum.inl (0, w)) => Sum.inl (Sum.inl (Sum.inr (Sum.inl w)))
        | Sum.inr (Sum.inl (1, w)) => Sum.inl (Sum.inr (Sum.inl w))
        | Sum.inr (Sum.inr (0, z)) => Sum.inl (Sum.inl (Sum.inr (Sum.inr z)))
        | Sum.inr (Sum.inr (1, z)) => Sum.inl (Sum.inr (Sum.inr z))
        | Sum.inr (Sum.inr (2, z)) => Sum.inr (Sum.inr z)
      invFun
        | Sum.inl (Sum.inl (Sum.inl u)) => Sum.inl (Sum.inl u)
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl w))) => Sum.inr (Sum.inl (0, w))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr z))) => Sum.inr (Sum.inr (0, z))
        | Sum.inl (Sum.inr (Sum.inl w)) => Sum.inr (Sum.inl (1, w))
        | Sum.inl (Sum.inr (Sum.inr z)) => Sum.inr (Sum.inr (1, z))
        | Sum.inr (Sum.inl z) => Sum.inl (Sum.inr z)
        | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr (2, z))
      left_inv := fun x ↦ by
        rcases x with (u | z) | (⟨a, w⟩ | ⟨a, z⟩)
        · rfl
        · rfl
        · fin_cases a <;> rfl
        · fin_cases a <;> rfl
      right_inv := fun x ↦ by
        rcases x with ((u | (w | z)) | (w | z)) | (z | z) <;> rfl }
  have hsub : K_orth.submatrix e e = D_blk := by
    rw [hK_orth_eq]
    ext x y
    rcases x with (u₁ | z₁) | (⟨a₁, w₁⟩ | ⟨a₁, z₁⟩) <;>
      rcases y with (u₂ | z₂) | (⟨a₂, w₂⟩ | ⟨a₂, z₂⟩)
    · simp [e, D_blk, B₁, Matrix.one_apply]
    · simp [e, D_blk, B₁]
    · fin_cases a₂ <;> simp [e, D_blk]
    · fin_cases a₂ <;> simp [e, D_blk]
    · simp [e, D_blk, B₁]
    · simp [e, D_blk, B₁, Matrix.one_apply]
    · fin_cases a₂ <;> simp [e, D_blk]
    · fin_cases a₂ <;> simp [e, D_blk]
    · fin_cases a₁ <;> simp [e, D_blk]
    · fin_cases a₁ <;> simp [e, D_blk]
    · by_cases hw : w₁ = w₂
      · subst hw
        fin_cases a₁ <;> fin_cases a₂ <;>
          simp [e, D_blk, B₂, Matrix.blockDiagonal_apply]
      · fin_cases a₁ <;> fin_cases a₂ <;>
          simp [e, D_blk, B₂, Matrix.blockDiagonal_apply, hw]
    · fin_cases a₁ <;> fin_cases a₂ <;> simp [e, D_blk]
    · fin_cases a₁ <;> simp [e, D_blk]
    · fin_cases a₁ <;> simp [e, D_blk]
    · fin_cases a₁ <;> fin_cases a₂ <;> simp [e, D_blk]
    · by_cases hz : z₁ = z₂
      · subst hz
        fin_cases a₁ <;> fin_cases a₂ <;>
          simp [e, D_blk, B₃, D_sqrt, Matrix.blockDiagonal_apply, tripleMat_apply]
      · fin_cases a₁ <;> fin_cases a₂ <;>
          simp [e, D_blk, B₃, D_sqrt, Matrix.blockDiagonal_apply, hz]
  have hchar : ((precondM A B C 0 E)⁻¹ * saddleK A B C 0 E).charpoly =
      (X - 1) ^ (Fintype.card ι₁ - Fintype.card ι₂ + Cᵀ.nullity) *
        (X ^ 2 - X - 1) ^ (Fintype.card ι₂ - C.rank) *
        ∏ j ∈ Finset.univ.filter (fun j : ι₃ ↦ 0 < δ j), precCubicPoly (δ j) := by
    rw [charpoly_inv_precondM_mul_saddleK hA hS₁ hS₂,
      ← charpoly_transpose_mul_mul_of_orthonormal hQTQ hQQT (splitPrecondK hA hS₁ hS₂)]
    change K_orth.charpoly = _
    rw [← Matrix.charpoly_reindex e.symm K_orth]
    have hre : Matrix.reindex e.symm e.symm K_orth = D_blk := by
      ext x y; exact congrFun (congrFun hsub x) y
    rw [hre]
    dsimp only [D_blk]
    rw [charpoly_fromBlocks_zero₁₂, charpoly_fromBlocks_zero₁₂, ← mul_assoc]
    have hB₁ : B₁.charpoly = (X - 1) ^ (Fintype.card ι₁ - Fintype.card ι₂ + Cᵀ.nullity) := by
      dsimp only [B₁]
      rw [Matrix.charpoly_one, Fintype.card_sum, hιU0_card, hZ0_card]
    have hB₂ : B₂.charpoly = (X ^ 2 - X - 1) ^ (Fintype.card ι₂ - C.rank) := by
      dsimp only [B₂]
      rw [charpoly_blockDiagonal_aux, Finset.prod_const, Finset.card_univ,
        charpoly_goldenBlock_finTwo, Fintype.card_fin, hZp_card]
    have hB₃ : B₃.charpoly =
        ∏ j ∈ Finset.univ.filter (fun j : ι₃ ↦ 0 < δ j), precCubicPoly (δ j) := by
      dsimp only [B₃]
      rw [charpoly_blockDiagonal_aux]
      have hterm : (fun j : Zp ↦ (tripleMat 1 1 (Real.sqrt (δ j.1)) 0 (1 - δ j.1)).charpoly) =
          fun j : Zp ↦ precCubicPoly (δ j.1) := by
        funext j
        exact charpoly_tripleMat_precCubicPoly (hδ0 j.1)
      rw [hterm]
      exact (Finset.prod_subtype (Finset.univ.filter (fun j : ι₃ ↦ 0 < δ j))
        (fun j ↦ by simp) (fun j ↦ precCubicPoly (δ j))).symm
    rw [hB₁, hB₂, hB₃]
  exact ⟨hcard_mn, hC_rk_le, hC_rn, fun j ↦ ⟨hδ0 j, hδ1 j⟩, hchar⟩

/-- **Theorem 3 (`\label{thm:bounds_prec_d0}`, `bg22_tech_report.tex:666-738`)**:
When `D = 0`, the preconditioned matrix `M⁻¹ * K` has completely split characteristic polynomial
factoring as `(X - 1)^(n - m + k) * (X^2 - X - 1)^(m - C.rank) * ∏_{δ_j > 0} precCubicPoly δ_j`
(where `k = Cᵀ.nullity` and `m - C.rank = m - p + k` whenever `p ≤ m`), exact root multiplicities
at `1` and `(1 ± √5)/2`, exact counts `C.rank = p - k` in each of `[ζ⁻, (1 - √5)/2)`,
`[ζ⁺_min, 1)`, and `((1 + √5)/2, ζ⁺_max]`, and spectrum containment in the union of those three
points and three intervals. -/
theorem thm_bounds_prec_d0
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    (hA : A.PosDef) (hE : E.PosSemidef) (hS₁ : (schur1 A B 0).PosDef)
    (hS₂ : (schur2 A B C 0 E).PosDef) :
    let p := ((precondM A B C 0 E)⁻¹ * saddleK A B C 0 E).charpoly
    let Ctilde := hS₂.invSqrt * C * hS₁.invSqrt
    let hCCt : (Ctilde * Ctildeᵀ).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_mul_conjTranspose_self Ctilde
    let δ := hCCt.eigenvalues
    Fintype.card ι₂ ≤ Fintype.card ι₁ ∧
      C.rank ≤ Fintype.card ι₂ ∧
      C.rank + Cᵀ.nullity = Fintype.card ι₃ ∧
      p.Splits ∧
      (∀ j : ι₃, δ j ∈ Set.Icc (0 : ℝ) 1) ∧
      p = (X - 1) ^ (Fintype.card ι₁ - Fintype.card ι₂ + Cᵀ.nullity) *
          (X ^ 2 - X - 1) ^ (Fintype.card ι₂ - C.rank) *
          ∏ j ∈ Finset.univ.filter (fun j : ι₃ ↦ 0 < δ j), precCubicPoly (δ j) ∧
      p.rootMultiplicity 1 = Fintype.card ι₁ - Fintype.card ι₂ + Cᵀ.nullity ∧
      p.rootMultiplicity ((1 + Real.sqrt 5) / 2) = Fintype.card ι₂ - C.rank ∧
      p.rootMultiplicity ((1 - Real.sqrt 5) / 2) = Fintype.card ι₂ - C.rank ∧
      (Fintype.card ι₃ ≤ Fintype.card ι₂ →
        Fintype.card ι₂ - C.rank = Fintype.card ι₂ - Fintype.card ι₃ + Cᵀ.nullity) ∧
      p.roots.countP (fun μ ↦ zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) =
        Fintype.card ι₃ - Cᵀ.nullity ∧
      p.roots.countP (fun μ ↦ zetaPlusMin ≤ μ ∧ μ < 1) = Fintype.card ι₃ - Cᵀ.nullity ∧
      p.roots.countP (fun μ ↦ (1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax) =
        Fintype.card ι₃ - Cᵀ.nullity ∧
      (∀ μ ∈ spectrum ℝ ((precondM A B C 0 E)⁻¹ * saddleK A B C 0 E),
        μ = 1 ∨ μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2 ∨
          (zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) ∨
          (zetaPlusMin ≤ μ ∧ μ < 1) ∨
          ((1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax)) := by
  classical
  intro p Ctilde hCCt δ
  obtain ⟨hcard_mn, hC_rk_le, hC_rn, hδ_mem, hchar⟩ :=
    charpoly_inv_precondM_mul_saddleK_d0 hA hE hS₁ hS₂
  let s := Finset.univ.filter (fun j : ι₃ ↦ 0 < δ j)
  have hs_card : s.card = Fintype.card ι₃ - Cᵀ.nullity := by
    have hCCt_rk : (Ctilde * Ctildeᵀ).rank = C.rank := by
      rw [Matrix.rank_self_mul_transpose,
        Matrix.rank_mul_eq_left_of_isUnit_det hS₁.invSqrt _
          ((Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit_invSqrt),
        Matrix.rank_mul_eq_right_of_isUnit_det hS₂.invSqrt _
          ((Matrix.isUnit_iff_isUnit_det _).mp hS₂.isUnit_invSqrt)]
    have hcard_nz : s.card = Fintype.card {j : ι₃ // δ j ≠ 0} := by
      rw [← Fintype.card_coe s]
      refine Fintype.card_congr
        { toFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2.ne'⟩
          invFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne (hδ_mem j.1).1 (Ne.symm j.2)⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_nz, ← hCCt.rank_eq_card_non_zero_eigs, hCCt_rk]
    omega
  obtain ⟨hq_ne, hq_sp, hq_c1, hq_cm, hq_cp, hq_i1, hq_i2, hq_i3, hq_mem⟩ :=
    precCubicPoly_prod_roots_props s δ fun j hj ↦
      ⟨(Finset.mem_filter.mp hj).2, (hδ_mem j).2⟩
  let gm := (1 - Real.sqrt 5) / 2
  let gp := (1 + Real.sqrt 5) / 2
  let a := Fintype.card ι₁ - Fintype.card ι₂ + Cᵀ.nullity
  let b := Fintype.card ι₂ - C.rank
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_gt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨_, hzp, _, _, _, _, _, _, _, _⟩ := cor1_modelCubicPoly
  have hg_ne : gm ≠ gp := by dsimp [gm, gp]; linarith
  have h1_ne_gm : (1 : ℝ) ≠ gm := by dsimp [gm]; linarith
  have h1_ne_gp : (1 : ℝ) ≠ gp := by dsimp [gp]; linarith
  have hgold_ne : (X ^ 2 - X - 1 : ℝ[X]) ≠ 0 := by
    rw [goldenPoly_eq_prod_roots]
    exact mul_ne_zero (X_sub_C_ne_zero gm) (X_sub_C_ne_zero gp)
  have hgold_sp : (X ^ 2 - X - 1 : ℝ[X]).Splits := by
    rw [goldenPoly_eq_prod_roots]
    exact (Splits.X_sub_C gm).mul (Splits.X_sub_C gp)
  have hgold_roots : (X ^ 2 - X - 1 : ℝ[X]).roots = gm ::ₘ gp ::ₘ 0 := by
    rw [goldenPoly_eq_prod_roots, roots_mul (mul_ne_zero (X_sub_C_ne_zero gm) (X_sub_C_ne_zero gp)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hx1_ne : (X - 1 : ℝ[X]) ≠ 0 := by
    simpa only [map_one] using X_sub_C_ne_zero (1 : ℝ)
  have hx1_sp : (X - 1 : ℝ[X]).Splits := by
    simpa only [map_one] using Splits.X_sub_C (1 : ℝ)
  have hx1_roots : (X - 1 : ℝ[X]).roots = 1 ::ₘ 0 := by
    trans ({(1 : ℝ)} : Multiset ℝ)
    · simpa only [map_one] using roots_X_sub_C (1 : ℝ)
    · rfl
  have hp_sp : p.Splits := by
    dsimp only [p]
    rw [hchar]
    exact ((hx1_sp.pow a).mul (hgold_sp.pow b)).mul hq_sp
  have hpow1_ne : (X - 1 : ℝ[X]) ^ a ≠ 0 := pow_ne_zero a hx1_ne
  have hpowg_ne : (X ^ 2 - X - 1 : ℝ[X]) ^ b ≠ 0 := pow_ne_zero b hgold_ne
  have hp_ne : p ≠ 0 := by
    dsimp only [p]
    rw [hchar]
    exact mul_ne_zero (mul_ne_zero hpow1_ne hpowg_ne) hq_ne
  have hp_roots : p.roots =
      a • (1 ::ₘ 0) + b • (gm ::ₘ gp ::ₘ 0) + (∏ j ∈ s, precCubicPoly (δ j)).roots := by
    dsimp only [p]
    rw [hchar, roots_mul (mul_ne_zero (mul_ne_zero hpow1_ne hpowg_ne) hq_ne),
      roots_mul (mul_ne_zero hpow1_ne hpowg_ne), roots_pow, roots_pow, hx1_roots, hgold_roots]
  have hr1 : p.rootMultiplicity 1 = a := by
    rw [← Polynomial.count_roots, hp_roots, Multiset.count_add, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_nsmul, hq_c1, add_zero, Multiset.count_cons_self,
      Multiset.count_zero, Multiset.count_cons_of_ne h1_ne_gm,
      Multiset.count_cons_of_ne h1_ne_gp, Multiset.count_zero]
    ring
  have hrgp : p.rootMultiplicity gp = b := by
    rw [← Polynomial.count_roots, hp_roots, Multiset.count_add, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_nsmul, hq_cp, add_zero,
      Multiset.count_cons_of_ne h1_ne_gp.symm, Multiset.count_zero,
      Multiset.count_cons_of_ne hg_ne.symm, Multiset.count_cons_self, Multiset.count_zero]
    ring
  have hrgm : p.rootMultiplicity gm = b := by
    rw [← Polynomial.count_roots, hp_roots, Multiset.count_add, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_nsmul, hq_cm, add_zero,
      Multiset.count_cons_of_ne h1_ne_gm.symm, Multiset.count_zero,
      Multiset.count_cons_self, Multiset.count_cons_of_ne hg_ne, Multiset.count_zero]
    ring
  have hgm_neg : gm < 0 := by dsimp only [gm]; linarith
  have hgp_gt1 : 1 < gp := by dsimp only [gp]; linarith
  have hc1 : p.roots.countP (fun μ ↦ zetaMinus ≤ μ ∧ μ < gm) = Fintype.card ι₃ - Cᵀ.nullity := by
    rw [hp_roots, Multiset.countP_add, Multiset.countP_add, Multiset.countP_nsmul,
      Multiset.countP_nsmul, hq_i1, hs_card]
    have h1n : ¬ (zetaMinus ≤ (1 : ℝ) ∧ (1 : ℝ) < gm) := fun h ↦ by linarith [h.2, hgm_neg]
    have hgn : ¬ (zetaMinus ≤ gm ∧ gm < gm) := fun h ↦ lt_irrefl gm h.2
    have hgpn : ¬ (zetaMinus ≤ gp ∧ gp < gm) := fun h ↦ by linarith [h.2, hgm_neg, hgp_gt1]
    rw [Multiset.countP_cons, ite_eq_right h1n, Multiset.countP_zero,
      Multiset.countP_cons, ite_eq_right hgn, Multiset.countP_cons, ite_eq_right hgpn,
      Multiset.countP_zero]
    ring
  have hc2 : p.roots.countP (fun μ ↦ zetaPlusMin ≤ μ ∧ μ < 1) = Fintype.card ι₃ - Cᵀ.nullity := by
    rw [hp_roots, Multiset.countP_add, Multiset.countP_add, Multiset.countP_nsmul,
      Multiset.countP_nsmul, hq_i2, hs_card]
    have h1n : ¬ (zetaPlusMin ≤ (1 : ℝ) ∧ (1 : ℝ) < 1) := fun h ↦ lt_irrefl 1 h.2
    have hgn : ¬ (zetaPlusMin ≤ gm ∧ gm < 1) := fun h ↦ by linarith [h.1, hzp, hgm_neg]
    have hgpn : ¬ (zetaPlusMin ≤ gp ∧ gp < 1) := fun h ↦ by linarith [h.2, hgp_gt1]
    rw [Multiset.countP_cons, ite_eq_right h1n, Multiset.countP_zero,
      Multiset.countP_cons, ite_eq_right hgn, Multiset.countP_cons, ite_eq_right hgpn,
      Multiset.countP_zero]
    ring
  have hc3 : p.roots.countP (fun μ ↦ gp < μ ∧ μ ≤ zetaPlusMax) = Fintype.card ι₃ - Cᵀ.nullity := by
    rw [hp_roots, Multiset.countP_add, Multiset.countP_add, Multiset.countP_nsmul,
      Multiset.countP_nsmul, hq_i3, hs_card]
    have h1n : ¬ (gp < (1 : ℝ) ∧ (1 : ℝ) ≤ zetaPlusMax) := fun h ↦ by linarith [h.1, hgp_gt1]
    have hgn : ¬ (gp < gm ∧ gm ≤ zetaPlusMax) := fun h ↦ by linarith [h.1, hgm_neg, hgp_gt1]
    have hgpn : ¬ (gp < gp ∧ gp ≤ zetaPlusMax) := fun h ↦ lt_irrefl gp h.1
    rw [Multiset.countP_cons, ite_eq_right h1n, Multiset.countP_zero,
      Multiset.countP_cons, ite_eq_right hgn, Multiset.countP_cons, ite_eq_right hgpn,
      Multiset.countP_zero]
    ring
  have hspec : ∀ μ ∈ spectrum ℝ ((precondM A B C 0 E)⁻¹ * saddleK A B C 0 E),
      μ = 1 ∨ μ = gm ∨ μ = gp ∨
        (zetaMinus ≤ μ ∧ μ < gm) ∨ (zetaPlusMin ≤ μ ∧ μ < 1) ∨ (gp < μ ∧ μ ≤ zetaPlusMax) := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
    have hmem : μ ∈ p.roots := (Polynomial.mem_roots hp_ne).mpr hμ
    rw [hp_roots, Multiset.mem_add, Multiset.mem_add] at hmem
    rcases hmem with (h1 | hg) | hq
    · have hmem1 : μ ∈ (1 ::ₘ 0 : Multiset ℝ) := Multiset.mem_of_mem_nsmul h1
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem1
      exact Or.inl hmem1
    · have hmemg : μ ∈ (gm ::ₘ gp ::ₘ 0 : Multiset ℝ) := Multiset.mem_of_mem_nsmul hg
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmemg
      rcases hmemg with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (hq_mem μ hq)))
  refine ⟨hcard_mn, hC_rk_le, hC_rn, hp_sp, hδ_mem, hchar, hr1, hrgp, hrgm,
    fun hle ↦ by omega, hc1, hc2, hc3, hspec⟩

/-- **Unregularized Case (`D = 0, E = 0`, Cai et al. Theorem 2.2, `bg22_tech_report.tex:659-662`)**:
When `D = 0` and `E = 0`, both `B` and `C` have full row rank, `(M⁻¹ * K).charpoly` factors as
`(X - 1)^(n - m) * (X^2 - X - 1)^(m - p) * modelCubicPoly^p`, and the spectrum of `M⁻¹ * K` is
contained in the 6-point set `{1, (1 - √5)/2, (1 + √5)/2, ζ⁻, ζ⁺_min, ζ⁺_max}` (with equality
whenever `0 < p < m < n`). -/
theorem thm_bounds_prec_d0_e0
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    (hA : A.PosDef) (hS₁ : (schur1 A B 0).PosDef) (hS₂ : (schur2 A B C 0 0).PosDef) :
    let p := ((precondM A B C 0 0)⁻¹ * saddleK0 A B C).charpoly
    B.HasFullRowRank ∧
      C.HasFullRowRank ∧
      Fintype.card ι₃ ≤ Fintype.card ι₂ ∧
      Fintype.card ι₂ ≤ Fintype.card ι₁ ∧
      p = (X - 1) ^ (Fintype.card ι₁ - Fintype.card ι₂) *
          (X ^ 2 - X - 1) ^ (Fintype.card ι₂ - Fintype.card ι₃) *
          modelCubicPoly ^ Fintype.card ι₃ ∧
      spectrum ℝ ((precondM A B C 0 0)⁻¹ * saddleK0 A B C) ⊆
        {1, (1 - Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2,
          zetaMinus, zetaPlusMin, zetaPlusMax} ∧
      (Nonempty ι₃ → Fintype.card ι₃ < Fintype.card ι₂ → Fintype.card ι₂ < Fintype.card ι₁ →
        spectrum ℝ ((precondM A B C 0 0)⁻¹ * saddleK0 A B C) =
          {1, (1 - Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2,
            zetaMinus, zetaPlusMin, zetaPlusMax}) := by
  classical
  have hB : B.HasFullRowRank := by
    rw [schur1_def, zero_add] at hS₁
    exact hasFullRowRank_of_posDef_mul_inv_mul_transpose hS₁
  have hC : C.HasFullRowRank := by
    rw [schur2_def, zero_add] at hS₂
    exact hasFullRowRank_of_posDef_mul_inv_mul_transpose hS₂
  have hC_rk : C.rank = Fintype.card ι₃ :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mp hC.surjective_mulVec
  have hC_null : Cᵀ.nullity = 0 := by
    rw [Matrix.nullity_eq_sub_rank, Matrix.rank_transpose, hC_rk, Nat.sub_self]
  have hcard_pm : Fintype.card ι₃ ≤ Fintype.card ι₂ := card_le_of_hasFullRowRank hC
  have hcard_mn : Fintype.card ι₂ ≤ Fintype.card ι₁ := card_le_of_hasFullRowRank hB
  let Ctilde := hS₂.invSqrt * C * hS₁.invSqrt
  let hCCt : (Ctilde * Ctildeᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_conjTranspose_self Ctilde
  have hCCt_one : Ctilde * Ctildeᵀ = 1 := by
    simpa only [Ctilde, Matrix.mul_zero, Matrix.zero_mul, add_zero] using
      normalizedC_mul_transpose_add_normalizedE hS₁ hS₂ (E := 0)
  have hδ_one : ∀ j : ι₃, hCCt.eigenvalues j = 1 := by
    intro j
    let v : ι₃ → ℝ := ⇑(hCCt.eigenvectorBasis j)
    have hv_ne : v ≠ 0 := fun h0 ↦ hCCt.eigenvectorBasis.orthonormal.ne_zero j
      (WithLp.ofLp_injective (p := 2) (by simpa [v] using h0))
    have hv : hCCt.eigenvalues j • v = v := by
      calc hCCt.eigenvalues j • v
          = (Ctilde * Ctildeᵀ) *ᵥ v := (hCCt.mulVec_eigenvectorBasis j).symm
        _ = (1 : Matrix ι₃ ι₃ ℝ) *ᵥ v := by rw [hCCt_one]
        _ = v := one_mulVec v
    exact smul_left_injective ℝ hv_ne (by simpa only [one_smul] using hv)
  have hprec_model : precCubicPoly 1 = modelCubicPoly := by
    apply Polynomial.funext
    intro x
    simp only [precCubicPoly_eval, modelCubicPoly_eval]
    ring
  obtain ⟨_, _, _, _, hchar_d0⟩ :=
    charpoly_inv_precondM_mul_saddleK_d0 hA (PosSemidef.zero : (0 : Matrix ι₃ ι₃ ℝ).PosSemidef)
      hS₁ hS₂
  have hchar : ((precondM A B C 0 0)⁻¹ * saddleK0 A B C).charpoly =
      (X - 1) ^ (Fintype.card ι₁ - Fintype.card ι₂) *
        (X ^ 2 - X - 1) ^ (Fintype.card ι₂ - Fintype.card ι₃) *
        modelCubicPoly ^ Fintype.card ι₃ := by
    rw [saddleK0_def, hchar_d0, hC_null, add_zero, hC_rk]
    congr 1
    have hfilt : Finset.univ.filter (fun j : ι₃ ↦ 0 < hCCt.eigenvalues j) = Finset.univ := by
      ext j
      simp [hδ_one j]
    rw [hfilt]
    trans ∏ _j : ι₃, modelCubicPoly
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hδ_one j, hprec_model]
    · simp only [Finset.prod_const, Finset.card_univ]
  have hm_roots : modelCubicPoly =
      (X - Polynomial.C zetaMinus) * (X - Polynomial.C zetaPlusMin) *
        (X - Polynomial.C zetaPlusMax) := by
    rw [modelCubicPoly_def, zetaMinus_def, zetaPlusMin_def, zetaPlusMax_def]
    exact cubicPoly_eq_prod_roots 1 1 1 0 0
  have hsub : spectrum ℝ ((precondM A B C 0 0)⁻¹ * saddleK0 A B C) ⊆
      {1, (1 - Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2,
        zetaMinus, zetaPlusMin, zetaPlusMax} := by
    intro μ hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar] at hμ
    simp only [IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_one,
      mul_eq_zero, pow_eq_zero_iff'] at hμ
    rcases hμ with ((⟨h1, _⟩ | ⟨hg, _⟩) | ⟨hm, _⟩)
    · exact Or.inl (sub_eq_zero.mp h1)
    · have hgf : (X ^ 2 - X - 1 : ℝ[X]).eval μ =
          (μ - (1 - Real.sqrt 5) / 2) * (μ - (1 + Real.sqrt 5) / 2) := by
        rw [goldenPoly_eq_prod_roots]
        simp only [eval_mul, eval_sub, eval_X, eval_C]
      rw [show μ ^ 2 - μ - 1 = (X ^ 2 - X - 1 : ℝ[X]).eval μ by simp, hgf, mul_eq_zero] at hg
      rcases hg with hg1 | hg2
      · exact Or.inr (Or.inl (sub_eq_zero.mp hg1))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp hg2)))
    · rw [hm_roots] at hm
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hm
      rcases hm with (hz1 | hz2) | hz3
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp hz1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp hz2)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sub_eq_zero.mp hz3)))))
  refine ⟨hB, hC, hcard_pm, hcard_mn, hchar, hsub, ?_⟩
  intro _ hpm hmn
  refine Set.Subset.antisymm hsub ?_
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
  have ha_pos : 0 < Fintype.card ι₁ - Fintype.card ι₂ := Nat.sub_pos_of_lt hmn
  have hb_pos : 0 < Fintype.card ι₂ - Fintype.card ι₃ := Nat.sub_pos_of_lt hpm
  have hc_pos : 0 < Fintype.card ι₃ := Fintype.card_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
      zero_pow ha_pos.ne', zero_mul]
  · simp only [IsRoot.def, eval_mul, eval_pow]
    have hg0 : ((1 - Real.sqrt 5) / 2) ^ 2 - (1 - Real.sqrt 5) / 2 - 1 = 0 := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      nlinarith
    have hev : (X ^ 2 - X - 1 : ℝ[X]).eval ((1 - Real.sqrt 5) / 2) = 0 := by
      simp [hg0]
    rw [hev, zero_pow hb_pos.ne', mul_zero, zero_mul]
  · simp only [IsRoot.def, eval_mul, eval_pow]
    have hg0 : ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0 := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      nlinarith
    have hev : (X ^ 2 - X - 1 : ℝ[X]).eval ((1 + Real.sqrt 5) / 2) = 0 := by
      simp [hg0]
    rw [hev, zero_pow hb_pos.ne', mul_zero, zero_mul]
  · simp only [IsRoot.def, eval_mul, eval_pow]
    have hev : modelCubicPoly.eval zetaMinus = 0 := by
      rw [hm_roots]; simp
    rw [hev, zero_pow hc_pos.ne', mul_zero]
  · simp only [IsRoot.def, eval_mul, eval_pow]
    have hev : modelCubicPoly.eval zetaPlusMin = 0 := by
      rw [hm_roots]; simp
    rw [hev, zero_pow hc_pos.ne', mul_zero]
  · simp only [IsRoot.def, eval_mul, eval_pow]
    have hev : modelCubicPoly.eval zetaPlusMax = 0 := by
      rw [hm_roots]; simp
    rw [hev, zero_pow hc_pos.ne', mul_zero]

end PreconditionedD0

/-! ### 3. Theorem 4 (`\label{thm:bounds_prec}`): General Case Without Rank Assumptions -/

section PreconditionedGeneral

/-- **Theorem 4 (`\label{thm:bounds_prec}`, `bg22_tech_report.tex:746-865`)**:
For arbitrary `A.PosDef`, `D.PosSemidef`, `E.PosSemidef`, `S₁.PosDef`, and `S₂.PosDef` (without
full-row-rank assumptions on `B` or `C`), every eigenvalue `μ` of `M⁻¹ * K` lies in
`[-(1 + √5)/2, (1 - √5)/2] ∪ [ζ⁺_min, ζ⁺_max]`. -/
theorem thm_bounds_prec
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (hE : E.PosSemidef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    ∀ μ ∈ spectrum ℝ ((precondM A B C D E)⁻¹ * saddleK A B C D E),
      μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∨
        μ ∈ Set.Icc zetaPlusMin zetaPlusMax := by
  intro μ hμ
  obtain ⟨v, hv0, hv_eig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let M := precondM A B C D E
  let K := saddleK A B C D E
  let S₁ := schur1 A B D
  let S₂ := schur2 A B C D E
  have hM : M.PosDef := posDef_precondM hA hS₁ hS₂
  have hKv : K *ᵥ v = μ • (M *ᵥ v) := by
    have hM_mul : M * (M⁻¹ * K) = K := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit),
        Matrix.one_mul]
    calc K *ᵥ v = (M * (M⁻¹ * K)) *ᵥ v := by rw [hM_mul]
      _ = M *ᵥ ((M⁻¹ * K) *ᵥ v) := (mulVec_mulVec v M (M⁻¹ * K)).symm
      _ = M *ᵥ (μ • v) := by rw [hv_eig]
      _ = μ • (M *ᵥ v) := mulVec_smul M μ v
  have hμ_ne0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hKv
    have hK_unit := lem1_isUnit_saddleK hA hS₁ hS₂
    exact hv0 (mulVec_injective_of_isUnit hK_unit (by simpa only [mulVec_zero] using hKv))
  let x : ι₁ → ℝ := fun i ↦ v (Sum.inl (Sum.inl i))
  let y : ι₂ → ℝ := fun j ↦ v (Sum.inl (Sum.inr j))
  let z : ι₃ → ℝ := fun k ↦ v (Sum.inr k)
  have hv_vec : vec3 x y z = v := vec3_surjective v
  have hv_xyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    rw [← hv_vec, h.1, h.2.1, h.2.2, vec3_zero]
  rw [← hv_vec, show K = saddleK A B C D E from rfl, saddleK_mulVec_vec3,
    show M = precondM A B C D E from rfl, precondM_def, fromBlocks3_mulVec_vec3] at hKv
  simp only [Matrix.zero_mulVec, add_zero, zero_add, vec3_smul, vec3_ext_iff] at hKv
  obtain ⟨hx_eq, hy_eq, hz_eq⟩ := hKv
  change B *ᵥ x - D *ᵥ y + Cᵀ *ᵥ z = μ • (S₁ *ᵥ y) at hy_eq
  change C *ᵥ y + E *ᵥ z = μ • (S₂ *ᵥ z) at hz_eq
  have hsolve_x (hμ1 : μ ≠ 1) : x = -(1 - μ)⁻¹ • (A⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by
    have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
    have hAx : (1 - μ) • (A *ᵥ x) = -(Bᵀ *ᵥ y) := by
      rw [sub_smul, one_smul, ← hx_eq]
      abel
    have hAx' : A *ᵥ x = -(1 - μ)⁻¹ • (Bᵀ *ᵥ y) := by
      calc A *ᵥ x = (1 - μ)⁻¹ • ((1 - μ) • (A *ᵥ x)) := by
            rw [smul_smul, inv_mul_cancel₀ h1μ, one_smul]
        _ = (1 - μ)⁻¹ • (-(Bᵀ *ᵥ y)) := by rw [hAx]
        _ = -(1 - μ)⁻¹ • (Bᵀ *ᵥ y) := by simp [smul_neg, neg_smul]
    calc x = A⁻¹ *ᵥ (A *ᵥ x) := by
          rw [mulVec_mulVec, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
      _ = A⁻¹ *ᵥ (-(1 - μ)⁻¹ • (Bᵀ *ᵥ y)) := by rw [hAx']
      _ = -(1 - μ)⁻¹ • (A⁻¹ *ᵥ (Bᵀ *ᵥ y)) := mulVec_smul _ _ _
  have henergy (hμ1 : μ ≠ 1) :
      ((1 - μ)⁻¹ + μ) * (y ⬝ᵥ S₁ *ᵥ y) + (1 - (1 - μ)⁻¹) * (y ⬝ᵥ D *ᵥ y) =
        y ⬝ᵥ (Cᵀ *ᵥ z) := by
    have hBx : B *ᵥ x = -(1 - μ)⁻¹ • (S₁ *ᵥ y - D *ᵥ y) := by
      have hS1_eq : B * A⁻¹ * Bᵀ = S₁ - D := by
        rw [show S₁ = schur1 A B D from rfl, schur1_def]; abel
      rw [hsolve_x hμ1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hS1_eq, sub_mulVec]
    have hdot := congrArg (dotProduct y) hy_eq
    rw [hBx, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hdot
    linarith
  have hD_le_S1 : y ⬝ᵥ D *ᵥ y ≤ y ⬝ᵥ S₁ *ᵥ y := by
    have hB_psd : (B * A⁻¹ * Bᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hA.inv.posSemidef.mul_mul_conjTranspose_same B
    have hnn : 0 ≤ y ⬝ᵥ (B * A⁻¹ * Bᵀ) *ᵥ y := by
      simpa only [star_trivial] using hB_psd.dotProduct_mulVec_nonneg y
    have hS1_eq : S₁ *ᵥ y = D *ᵥ y + (B * A⁻¹ * Bᵀ) *ᵥ y := by
      rw [show S₁ = schur1 A B D from rfl, schur1_def, add_mulVec]
    rw [hS1_eq, dotProduct_add]
    linarith
  have hD_nn : 0 ≤ y ⬝ᵥ D *ᵥ y := by
    simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg y
  have hE_nn : 0 ≤ z ⬝ᵥ E *ᵥ z := by
    simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg z
  have hyCz_eq : y ⬝ᵥ (Cᵀ *ᵥ z) = z ⬝ᵥ (C *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsqrtS1_symm : (CFC.sqrt S₁)ᵀ = CFC.sqrt S₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).isHermitian.eq
  let yt : ι₂ → ℝ := CFC.sqrt S₁ *ᵥ y
  let u : ι₂ → ℝ := hS₁.invSqrt *ᵥ (Cᵀ *ᵥ z)
  have hyt_dot : yt ⬝ᵥ yt = y ⬝ᵥ S₁ *ᵥ y := by
    calc yt ⬝ᵥ yt = (y ᵥ* (CFC.sqrt S₁)ᵀ) ⬝ᵥ (CFC.sqrt S₁ *ᵥ y) := by rw [vecMul_transpose]
      _ = y ⬝ᵥ ((CFC.sqrt S₁)ᵀ *ᵥ (CFC.sqrt S₁ *ᵥ y)) := (dotProduct_mulVec y (CFC.sqrt S₁)ᵀ _).symm
      _ = y ⬝ᵥ ((CFC.sqrt S₁ * CFC.sqrt S₁) *ᵥ y) := by rw [hsqrtS1_symm, mulVec_mulVec]
      _ = y ⬝ᵥ S₁ *ᵥ y := by rw [CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
  have hu_dot : u ⬝ᵥ u = z ⬝ᵥ ((C * S₁⁻¹ * Cᵀ) *ᵥ z) := by
    calc u ⬝ᵥ u = ((Cᵀ *ᵥ z) ᵥ* hS₁.invSqrtᵀ) ⬝ᵥ (hS₁.invSqrt *ᵥ (Cᵀ *ᵥ z)) := by
          rw [vecMul_transpose]
      _ = (Cᵀ *ᵥ z) ⬝ᵥ (hS₁.invSqrtᵀ *ᵥ (hS₁.invSqrt *ᵥ (Cᵀ *ᵥ z))) :=
          (dotProduct_mulVec _ hS₁.invSqrtᵀ _).symm
      _ = (Cᵀ *ᵥ z) ⬝ᵥ (S₁⁻¹ *ᵥ (Cᵀ *ᵥ z)) := by
          rw [hS₁.isSymm_invSqrt.eq, mulVec_mulVec, hS₁.invSqrt_mul_invSqrt]
      _ = (z ᵥ* C) ⬝ᵥ (S₁⁻¹ *ᵥ (Cᵀ *ᵥ z)) := by rw [← mulVec_transpose C z]
      _ = z ⬝ᵥ (C *ᵥ (S₁⁻¹ *ᵥ (Cᵀ *ᵥ z))) := (dotProduct_mulVec z C _).symm
      _ = z ⬝ᵥ ((C * S₁⁻¹ * Cᵀ) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]
  have hytu_dot : yt ⬝ᵥ u = y ⬝ᵥ (Cᵀ *ᵥ z) := by
    calc yt ⬝ᵥ u = (y ᵥ* (CFC.sqrt S₁)ᵀ) ⬝ᵥ (hS₁.invSqrt *ᵥ (Cᵀ *ᵥ z)) := by rw [vecMul_transpose]
      _ = y ⬝ᵥ ((CFC.sqrt S₁)ᵀ *ᵥ (hS₁.invSqrt *ᵥ (Cᵀ *ᵥ z))) :=
          (dotProduct_mulVec y (CFC.sqrt S₁)ᵀ _).symm
      _ = y ⬝ᵥ ((CFC.sqrt S₁ * hS₁.invSqrt) *ᵥ (Cᵀ *ᵥ z)) := by
          rw [hsqrtS1_symm, mulVec_mulVec]
      _ = y ⬝ᵥ (Cᵀ *ᵥ z) := by rw [hS₁.sqrt_mul_invSqrt, one_mulVec]
  obtain ⟨hzm_neg, hzp_pos, _, _, _, _, _, _, hzp_lt1, hgp_lt_zx⟩ := cor1_modelCubicPoly
  have hs5_gt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hzr_le : zetaMinus ≤ 0 := hzm_neg.le
  rcases lt_or_gt_of_ne hμ_ne0 with hμ_neg | hμ_pos
  · left
    have hμ1 : μ ≠ 1 := by linarith
    let H := (-μ) • S₂ + E
    have hH : H.PosDef := (hS₂.smul (neg_pos.mpr hμ_neg)).add_posSemidef hE
    have hy0 : y ≠ 0 := by
      intro hy
      have hx0 : x = 0 := by rw [hsolve_x hμ1, hy, mulVec_zero, mulVec_zero, smul_zero]
      have hz0' : H *ᵥ z = 0 := by
        rw [hy, mulVec_zero, zero_add] at hz_eq
        dsimp only [H]
        rw [add_mulVec, neg_smul, neg_mulVec, smul_mulVec, hz_eq, neg_add_cancel]
      have hz0 : z = 0 := hH.mulVec_injective (by simpa only [mulVec_zero] using hz0')
      rcases hv_xyz with h | h | h
      · exact h hx0
      · exact h hy
      · exact h hz0
    have hyS1_pos : 0 < y ⬝ᵥ S₁ *ᵥ y := by
      simpa only [star_trivial] using hS₁.dotProduct_mulVec_pos hy0
    have hCy_eq : C *ᵥ y = -(H *ᵥ z) := by
      calc C *ᵥ y = C *ᵥ y + E *ᵥ z - E *ᵥ z := (add_sub_cancel_right _ _).symm
        _ = μ • (S₂ *ᵥ z) - E *ᵥ z := by rw [hz_eq]
        _ = -(H *ᵥ z) := by
          dsimp only [H]
          rw [add_mulVec, neg_smul, neg_mulVec, smul_mulVec]
          abel
    have hyCz_le0 : y ⬝ᵥ (Cᵀ *ᵥ z) ≤ 0 := by
      rw [hyCz_eq, hCy_eq, dotProduct_neg]
      have hHz_nn : 0 ≤ z ⬝ᵥ H *ᵥ z := by
        simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg z
      linarith
    have h1μ_pos : 0 < 1 - μ := by linarith
    have h1_sub_inv : 0 < 1 - (1 - μ)⁻¹ := by
      have : (1 - μ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hupper : μ ≤ (1 - Real.sqrt 5) / 2 := by
      have hen := henergy hμ1
      have h1 : ((1 - μ)⁻¹ + μ) * (y ⬝ᵥ S₁ *ᵥ y) ≤ 0 := by
        nlinarith [mul_nonneg h1_sub_inv.le hD_nn]
      have h2 : (1 - μ)⁻¹ + μ ≤ 0 := nonpos_of_mul_nonpos_left h1 hyS1_pos
      have h3 : 1 + μ * (1 - μ) ≤ 0 := by
        calc 1 + μ * (1 - μ) = ((1 - μ)⁻¹ + μ) * (1 - μ) := by
              rw [add_mul, inv_mul_cancel₀ h1μ_pos.ne']
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 h1μ_pos.le
      have hfac : (μ - (1 - Real.sqrt 5) / 2) * (μ - (1 + Real.sqrt 5) / 2) =
          -(1 + μ * (1 - μ)) := by
        have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
        ring_nf; rw [hs]; ring
      have hprod_nn : 0 ≤ (μ - (1 - Real.sqrt 5) / 2) * (μ - (1 + Real.sqrt 5) / 2) := by
        rw [hfac]; linarith
      have hneg_gp : μ - (1 + Real.sqrt 5) / 2 < 0 := by linarith
      nlinarith
    have hlower : -(1 + Real.sqrt 5) / 2 ≤ μ := by
      have hHz_eq : z ⬝ᵥ H *ᵥ z = (1 - μ) * (z ⬝ᵥ E *ᵥ z) + (-μ) * (u ⬝ᵥ u) := by
        have hS2_eq : S₂ = E + C * S₁⁻¹ * Cᵀ := schur2_def A B C D E
        rw [hu_dot]
        simp only [H, hS2_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      have hmb : (-μ) * (u ⬝ᵥ u) ≤ -(yt ⬝ᵥ u) := by
        rw [hytu_dot, hyCz_eq, hCy_eq, dotProduct_neg, neg_neg, hHz_eq]
        nlinarith [mul_nonneg h1μ_pos.le hE_nn]
      have hneg_cs : -(yt ⬝ᵥ u) ≤ (-μ)⁻¹ * (yt ⬝ᵥ yt) := by
        have ha : 0 ≤ -(yt ⬝ᵥ u) := by rw [hytu_dot]; linarith
        have hcs : (-(yt ⬝ᵥ u)) ^ 2 ≤ (yt ⬝ᵥ yt) * (u ⬝ᵥ u) := by
          rw [neg_sq]; exact sq_dotProduct_le_dotProduct_mul_dotProduct yt u
        exact mul_le_inv_of_cauchy_schwarz ha (hyt_dot ▸ hyS1_pos.le) (neg_pos.mpr hμ_neg) hmb hcs
      have hyCz_ge : μ⁻¹ * (y ⬝ᵥ S₁ *ᵥ y) ≤ y ⬝ᵥ (Cᵀ *ᵥ z) := by
        rw [inv_neg] at hneg_cs
        rw [← hytu_dot, ← hyt_dot]
        linarith only [hneg_cs]
      have hen := henergy hμ1
      have hD_ub : (1 - (1 - μ)⁻¹) * (y ⬝ᵥ D *ᵥ y) ≤ (1 - (1 - μ)⁻¹) * (y ⬝ᵥ S₁ *ᵥ y) :=
        mul_le_mul_of_nonneg_left hD_le_S1 h1_sub_inv.le
      have hcomb : μ⁻¹ * (y ⬝ᵥ S₁ *ᵥ y) ≤ (1 + μ) * (y ⬝ᵥ S₁ *ᵥ y) := by
        calc μ⁻¹ * (y ⬝ᵥ S₁ *ᵥ y) ≤ y ⬝ᵥ (Cᵀ *ᵥ z) := hyCz_ge
          _ = ((1 - μ)⁻¹ + μ) * (y ⬝ᵥ S₁ *ᵥ y) + (1 - (1 - μ)⁻¹) * (y ⬝ᵥ D *ᵥ y) := hen.symm
          _ ≤ ((1 - μ)⁻¹ + μ) * (y ⬝ᵥ S₁ *ᵥ y) + (1 - (1 - μ)⁻¹) * (y ⬝ᵥ S₁ *ᵥ y) := by
              linarith
          _ = (1 + μ) * (y ⬝ᵥ S₁ *ᵥ y) := by ring
      have hinv_le : μ⁻¹ ≤ 1 + μ := le_of_mul_le_mul_right hcomb hyS1_pos
      have hquad : μ ^ 2 + μ - 1 ≤ 0 := by
        have hmul := mul_le_mul_of_nonpos_left hinv_le hμ_neg.le
        rw [mul_inv_cancel₀ hμ_ne0] at hmul
        linarith
      have hfac : (μ + (1 + Real.sqrt 5) / 2) * (μ + (1 - Real.sqrt 5) / 2) = μ ^ 2 + μ - 1 := by
        have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
        ring_nf; rw [hs]; ring
      have hprod_le : (μ + (1 + Real.sqrt 5) / 2) * (μ + (1 - Real.sqrt 5) / 2) ≤ 0 := by
        rw [hfac]; exact hquad
      have hneg_part : μ + (1 - Real.sqrt 5) / 2 < 0 := by linarith
      nlinarith
    exact ⟨hlower, hupper⟩
  · right
    rcases lt_trichotomy μ 1 with hμ_lt1 | rfl | hμ_gt1
    · have hμ1 : μ ≠ 1 := hμ_lt1.ne
      have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1
      have hinv_gt1 : 1 < (1 - μ)⁻¹ := one_lt_inv₀ h1μ_pos |>.mpr (by linarith)
      let Q : Matrix ι₂ ι₂ ℝ := (1 - μ)⁻¹ • (B * A⁻¹ * Bᵀ) + D + μ • S₁
      have hB_psd : (B * A⁻¹ * Bᵀ).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
          hA.inv.posSemidef.mul_mul_conjTranspose_same B
      have hQ : Q.PosDef := by
        have hsum_psd : ((1 - μ)⁻¹ • (B * A⁻¹ * Bᵀ) + D).PosSemidef :=
          (hB_psd.smul (by positivity)).add hD
        rw [show Q = μ • S₁ + ((1 - μ)⁻¹ • (B * A⁻¹ * Bᵀ) + D) by dsimp [Q]; abel]
        exact (hS₁.smul hμ_pos).add_posSemidef hsum_psd
      have hQy : Q *ᵥ y = Cᵀ *ᵥ z := by
        have hBx : B *ᵥ x = -(1 - μ)⁻¹ • ((B * A⁻¹ * Bᵀ) *ᵥ y) := by
          rw [hsolve_x hμ1, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
        rw [hBx] at hy_eq
        simp only [Q, add_mulVec, smul_mulVec]
        ext j
        have hj := congrFun hy_eq j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        linarith only [hj]
      have hy_sol : y = Q⁻¹ *ᵥ (Cᵀ *ᵥ z) := by
        calc y = Q⁻¹ *ᵥ (Q *ᵥ y) := by
              rw [mulVec_mulVec, nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit),
                one_mulVec]
          _ = Q⁻¹ *ᵥ (Cᵀ *ᵥ z) := by rw [hQy]
      have hCTz_ne0 : Cᵀ *ᵥ z ≠ 0 := by
        intro h0
        have hy0 : y = 0 := by rw [hy_sol, h0, mulVec_zero]
        have hx0 : x = 0 := by rw [hsolve_x hμ1, hy0, mulVec_zero, mulVec_zero, smul_zero]
        have hS2z_eq_Ez : S₂ *ᵥ z = E *ᵥ z := by
          rw [show S₂ = schur2 A B C D E from rfl, schur2_def, add_mulVec,
            ← mulVec_mulVec z (C * S₁⁻¹) Cᵀ, h0, mulVec_zero, add_zero]
        have hS2z : (1 - μ) • (S₂ *ᵥ z) = 0 := by
          rw [hy0, mulVec_zero, zero_add, ← hS2z_eq_Ez] at hz_eq
          calc (1 - μ) • (S₂ *ᵥ z) = S₂ *ᵥ z - μ • (S₂ *ᵥ z) := by rw [sub_smul, one_smul]
            _ = 0 := by rw [← hz_eq, sub_self]
        have hS2z0 : S₂ *ᵥ z = 0 := (smul_eq_zero.mp hS2z).resolve_left h1μ_pos.ne'
        have hz0 : z = 0 := hS₂.mulVec_injective (by simpa only [mulVec_zero] using hS2z0)
        rcases hv_xyz with h | h | h
        · exact h hx0
        · exact h hy0
        · exact h hz0
      have hCz_S1inv_pos : 0 < (Cᵀ *ᵥ z) ⬝ᵥ S₁⁻¹ *ᵥ (Cᵀ *ᵥ z) := by
        simpa only [star_trivial] using hS₁.inv.dotProduct_mulVec_pos hCTz_ne0
      have hQ_le : Q ≤ ((1 - μ)⁻¹ + μ) • S₁ := by
        rw [Matrix.le_iff]
        have hdiff : ((1 - μ)⁻¹ + μ) • S₁ - Q = ((1 - μ)⁻¹ - 1) • D := by
          have hS1_eq : S₁ = D + B * A⁻¹ * Bᵀ := schur1_def A B D
          dsimp only [Q]
          rw [hS1_eq]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hdiff]
        exact hD.smul (sub_nonneg.mpr hinv_gt1.le)
      have hQ_inv_ge : (((1 - μ)⁻¹ + μ) • S₁)⁻¹ ≤ Q⁻¹ := hQ.inv_le_inv hQ_le
      have hc_pos : 0 < (1 - μ)⁻¹ + μ := by positivity
      have hinv_smul : (((1 - μ)⁻¹ + μ) • S₁)⁻¹ = ((1 - μ)⁻¹ + μ)⁻¹ • S₁⁻¹ := by
        apply Matrix.inv_eq_left_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul,
          nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS₁.isUnit)]
      have hquad_ge : ((1 - μ)⁻¹ + μ)⁻¹ * ((Cᵀ *ᵥ z) ⬝ᵥ S₁⁻¹ *ᵥ (Cᵀ *ᵥ z)) ≤
          (Cᵀ *ᵥ z) ⬝ᵥ Q⁻¹ *ᵥ (Cᵀ *ᵥ z) := by
        have hnn : 0 ≤ (Cᵀ *ᵥ z) ⬝ᵥ (Q⁻¹ - (((1 - μ)⁻¹ + μ) • S₁)⁻¹) *ᵥ (Cᵀ *ᵥ z) := by
          simpa only [star_trivial] using (Matrix.le_iff.mp hQ_inv_ge).dotProduct_mulVec_nonneg _
        rw [sub_mulVec, dotProduct_sub, hinv_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
          at hnn
        linarith
      have hquad_eq : (Cᵀ *ᵥ z) ⬝ᵥ Q⁻¹ *ᵥ (Cᵀ *ᵥ z) + (1 - μ) * (z ⬝ᵥ E *ᵥ z) =
          μ * ((Cᵀ *ᵥ z) ⬝ᵥ S₁⁻¹ *ᵥ (Cᵀ *ᵥ z)) := by
        have hdot := congrArg (dotProduct z) hz_eq
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← hyCz_eq, hy_sol,
          dotProduct_comm _ (Cᵀ *ᵥ z)] at hdot
        have hS2z_dot : z ⬝ᵥ S₂ *ᵥ z =
            z ⬝ᵥ E *ᵥ z + (Cᵀ *ᵥ z) ⬝ᵥ S₁⁻¹ *ᵥ (Cᵀ *ᵥ z) := by
          rw [show S₂ = schur2 A B C D E from rfl, schur2_def, add_mulVec, dotProduct_add,
            ← mulVec_mulVec z (C * S₁⁻¹) Cᵀ, ← mulVec_mulVec (Cᵀ *ᵥ z) C S₁⁻¹,
            dotProduct_mulVec z C _, mulVec_transpose C z]
        rw [hS2z_dot] at hdot
        linarith only [hdot]
      have hfrac_le : ((1 - μ)⁻¹ + μ)⁻¹ ≤ μ := by
        have hcomb : ((1 - μ)⁻¹ + μ)⁻¹ * ((Cᵀ *ᵥ z) ⬝ᵥ S₁⁻¹ *ᵥ (Cᵀ *ᵥ z)) ≤
            μ * ((Cᵀ *ᵥ z) ⬝ᵥ S₁⁻¹ *ᵥ (Cᵀ *ᵥ z)) := by
          nlinarith [mul_nonneg h1μ_pos.le hE_nn]
        exact le_of_mul_le_mul_right hcomb hCz_S1inv_pos
      have h1_le : 1 ≤ μ * ((1 - μ)⁻¹ + μ) := by
        calc 1 = ((1 - μ)⁻¹ + μ)⁻¹ * ((1 - μ)⁻¹ + μ) := (inv_mul_cancel₀ hc_pos.ne').symm
          _ ≤ μ * ((1 - μ)⁻¹ + μ) := mul_le_mul_of_nonneg_right hfrac_le hc_pos.le
      have hcubic_le : modelCubicPoly.eval μ ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_right h1_le h1μ_pos.le
        have h1μ_eq : μ * ((1 - μ)⁻¹ + μ) * (1 - μ) = μ + μ ^ 2 - μ ^ 3 := by
          calc μ * ((1 - μ)⁻¹ + μ) * (1 - μ)
              = μ * ((1 - μ)⁻¹ * (1 - μ) + μ * (1 - μ)) := by ring
            _ = μ * (1 + μ * (1 - μ)) := by rw [inv_mul_cancel₀ h1μ_pos.ne']
            _ = μ + μ ^ 2 - μ ^ 3 := by ring
        rw [h1μ_eq] at hmul
        rw [modelCubicPoly_eval]
        linarith only [hmul]
      rw [Set.mem_Icc, zetaPlusMin_def, zetaPlusMax_def]
      exact cubicPoly_pos_roots_mem_of_nonpos (zetaMinus_def ▸ hzr_le) hμ_pos
        (by simpa only [modelCubicPoly_def] using hcubic_le)
    · exact ⟨hzp_lt1.le, by linarith⟩
    · have hμ1 : μ ≠ 1 := hμ_gt1.ne'
      have hμ_sub1 : 0 < μ - 1 := sub_pos.mpr hμ_gt1
      let H := μ • S₂ - E
      have hH_decomp1 : H = (μ - 1) • S₂ + C * S₁⁻¹ * Cᵀ := by
        have hS2_eq : S₂ = E + C * S₁⁻¹ * Cᵀ := schur2_def A B C D E
        dsimp only [H]
        rw [hS2_eq]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hC_psd : (C * S₁⁻¹ * Cᵀ).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
          hS₁.inv.posSemidef.mul_mul_conjTranspose_same C
      have hH : H.PosDef := hH_decomp1 ▸ (hS₂.smul hμ_sub1).add_posSemidef hC_psd
      have hy0 : y ≠ 0 := by
        intro hy
        have hx0 : x = 0 := by rw [hsolve_x hμ1, hy, mulVec_zero, mulVec_zero, smul_zero]
        have hz0' : H *ᵥ z = 0 := by
          rw [hy, mulVec_zero, zero_add] at hz_eq
          simp only [H, sub_mulVec, smul_mulVec]
          rw [← hz_eq, sub_self]
        have hz0 : z = 0 := hH.mulVec_injective (by simpa only [mulVec_zero] using hz0')
        rcases hv_xyz with h | h | h
        · exact h hx0
        · exact h hy
        · exact h hz0
      have hyS1_pos : 0 < y ⬝ᵥ S₁ *ᵥ y := by
        simpa only [star_trivial] using hS₁.dotProduct_mulVec_pos hy0
      have hCy_eq : C *ᵥ y = H *ᵥ z := by
        calc C *ᵥ y = C *ᵥ y + E *ᵥ z - E *ᵥ z := (add_sub_cancel_right _ _).symm
          _ = μ • (S₂ *ᵥ z) - E *ᵥ z := by rw [hz_eq]
          _ = H *ᵥ z := by dsimp only [H]; rw [sub_mulVec, smul_mulVec]
      have hHz_eq : z ⬝ᵥ H *ᵥ z = (μ - 1) * (z ⬝ᵥ E *ᵥ z) + μ * (u ⬝ᵥ u) := by
        have hS2_eq : S₂ = E + C * S₁⁻¹ * Cᵀ := schur2_def A B C D E
        rw [hu_dot]
        simp only [H, hS2_eq, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        ring
      have hmb : μ * (u ⬝ᵥ u) ≤ yt ⬝ᵥ u := by
        rw [hytu_dot, hyCz_eq, hCy_eq, hHz_eq]
        nlinarith [mul_nonneg hμ_sub1.le hE_nn]
      have hytu_le : yt ⬝ᵥ u ≤ μ⁻¹ * (yt ⬝ᵥ yt) := by
        have ha : 0 ≤ yt ⬝ᵥ u := by
          have huu : 0 ≤ u ⬝ᵥ u := by
            simpa only [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
          exact (mul_nonneg hμ_pos.le huu).trans hmb
        exact mul_le_inv_of_cauchy_schwarz ha (hyt_dot ▸ hyS1_pos.le) hμ_pos hmb
          (sq_dotProduct_le_dotProduct_mul_dotProduct yt u)
      have hyCz_le : y ⬝ᵥ (Cᵀ *ᵥ z) ≤ μ⁻¹ * (y ⬝ᵥ S₁ *ᵥ y) := by
        simpa only [hytu_dot, hyt_dot] using hytu_le
      have h1_sub_inv : 0 < 1 - (1 - μ)⁻¹ := by
        have hinv_neg : (1 - μ)⁻¹ < 0 := inv_lt_zero.mpr (by linarith only [hμ_gt1])
        linarith only [hinv_neg]
      have hen := henergy hμ1
      have hcomb : ((1 - μ)⁻¹ + μ) * (y ⬝ᵥ S₁ *ᵥ y) ≤ μ⁻¹ * (y ⬝ᵥ S₁ *ᵥ y) := by
        nlinarith [mul_nonneg h1_sub_inv.le hD_nn]
      have hfrac_le : (1 - μ)⁻¹ + μ ≤ μ⁻¹ := le_of_mul_le_mul_right hcomb hyS1_pos
      have hcubic_le : modelCubicPoly.eval μ ≤ 0 := by
        have hmul : ((1 - μ)⁻¹ + μ) * (μ * (μ - 1)) ≤ μ⁻¹ * (μ * (μ - 1)) :=
          mul_le_mul_of_nonneg_right hfrac_le (mul_pos hμ_pos hμ_sub1).le
        have hleft : ((1 - μ)⁻¹ + μ) * (μ * (μ - 1)) = μ ^ 2 * (μ - 1) - μ := by
          have h1μ_ne : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
          calc ((1 - μ)⁻¹ + μ) * (μ * (μ - 1))
              = -(μ * ((1 - μ)⁻¹ * (1 - μ))) + μ ^ 2 * (μ - 1) := by ring
            _ = μ ^ 2 * (μ - 1) - μ := by rw [inv_mul_cancel₀ h1μ_ne, mul_one]; ring
        have hright : μ⁻¹ * (μ * (μ - 1)) = μ - 1 := by
          rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
        rw [hleft, hright] at hmul
        rw [modelCubicPoly_eval]
        linarith only [hmul]
      rw [Set.mem_Icc, zetaPlusMin_def, zetaPlusMax_def]
      exact cubicPoly_pos_roots_mem_of_nonpos (zetaMinus_def ▸ hzr_le) hμ_pos
        (by simpa only [modelCubicPoly_def] using hcubic_le)

end PreconditionedGeneral

end Papers.arxiv_2110_13328
