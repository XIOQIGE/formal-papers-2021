module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09168.Colligations

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Algebraic Operations on Characteristic Functions and Colligations

This module formalizes Subsections 3.1, 3.2, 3.3, and 3.4 (together with Theorems 1.2(a), 1.3,
1.4, and 1.5, and Corollary 3.1) of Yury A. Neretin, *Inner functions of matrix argument and
conjugacy classes in unitary groups* (`arXiv:2109.09168v1`), proved under standard Lean axioms.

## Main declarations

* `matDirectSum`, `colligationDirectSum`, `colligationDirectSum_mem_unitaryGroup`,
  `charFun_colligationDirectSum`, `thm_1_2_a`: direct sums of colligations and characteristic
  functions.
* `colligationProdLeft`, `colligationProdRight`, `colligationProd`,
  `colligationProd_mem_unitaryGroup`, `charFun_colligationProd`, `thm_1_3`: pointwise products of
  characteristic functions via explicit colligation products.
* `neretinOneTensorLeft`, `neretinTensorRightOne`, `kreinShmulyanLeftTensor`,
  `kreinShmulyan_kreinShmulyanLeftTensor`, `kreinShmulyanRightTensor`,
  `colligationTensorRightOne`, `colligationOneTensorLeft`, `colligationTensor`,
  `charFun_colligationTensor`, `thm_1_4`: pointwise tensor products of characteristic functions and
  colligations.
* `colligationComp`, `colligationComp_mem_unitaryGroup`, `charFun_colligationComp`,
  `thm_1_5_cond1`, `cond1_of_norm_lt_one`, `cor_3_1_a`, `cor_3_1_b`,
  `unitary_conj_mem_charSet`, `thm_1_5_cond2`: compositions of characteristic functions and
  invariance under pseudo-unitary automorphisms.

## Source correspondence

* Theorem 1.2(a) and Subsection 3.1: `matDirectSum`,
  `colligationDirectSum`, `charFun_colligationDirectSum`, `thm_1_2_a`.
* Theorem 1.3 and Subsection 3.2:
  `colligationProdLeft`, `colligationProdRight`, `colligationProd`, `charFun_colligationProd`,
  `thm_1_3`.
* Theorem 1.4 and Subsection 3.3: `colligationTensorRightOne`,
  `colligationOneTensorLeft`, `colligationTensor`, `charFun_colligationTensor`, `thm_1_4`.
* Theorem 1.5, Remark (a), Corollary 3.1, and Subsection 3.4:
  `kreinShmulyanLeftTensor`, `colligationComp`, `thm_1_5_cond1`, `cond1_of_norm_lt_one`,
  `cor_3_1_a`, `cor_3_1_b`, `thm_1_5_cond2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09168

open Matrix Set
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Private Matrix and Index Helpers -/
section Helpers

private lemma inv_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hdet : (M.submatrix e e).det = M.det := det_submatrix_equiv_self e M
  by_cases hM : M.det = 0
  · rw [inv_def, inv_def, hdet.trans hM, hM, Ring.inverse_zero, zero_smul, zero_smul]
    ext i k; rfl
  · refine inv_eq_right_inv ?_
    rw [← submatrix_mul _ _ _ _ _ e.bijective, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      submatrix_one_equiv]

private lemma fromBlocks_diag_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (hB : B ∈ Matrix.unitaryGroup κ ℂ) :
    Matrix.fromBlocks A 0 0 B ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ := by
  rw [Unitary.mem_iff, star_eq_conjTranspose] at hA hB ⊢
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hA.1, hA.2, hB.1, hB.2, fromBlocks_one]

private lemma fromBlocks_diag_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := by
  refine inv_eq_right_inv ?_
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), fromBlocks_one]

private lemma submatrix_mulVec_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix κ κ ℂ) (v : ι → ℂ) :
    (M.submatrix e e) *ᵥ v = (M *ᵥ (v ∘ e.symm)) ∘ e := by
  ext i
  simp only [mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rw [e.symm_apply_apply]

private lemma kreinShmulyan_submatrix_inr {n k k' : ℕ} (e : Fin k' ≃ Fin k)
    (ζ : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    kreinShmulyan (ζ.submatrix (Equiv.sumCongr (Equiv.refl (Fin n)) e)
        (Equiv.sumCongr (Equiv.refl (Fin n)) e)) (u.submatrix e e) =
      kreinShmulyan ζ u := by
  let E := Equiv.sumCongr (Equiv.refl (Fin n)) e
  have hb11 : (ζ.submatrix E E).toBlocks₁₁ = ζ.toBlocks₁₁ := by ext i l; rfl
  have hb12 : (ζ.submatrix E E).toBlocks₁₂ = ζ.toBlocks₁₂.submatrix id e := by ext i l; rfl
  have hb21 : (ζ.submatrix E E).toBlocks₂₁ = ζ.toBlocks₂₁.submatrix e id := by ext i l; rfl
  have hb22 : (ζ.submatrix E E).toBlocks₂₂ = ζ.toBlocks₂₂.submatrix e e := by ext i l; rfl
  rw [kreinShmulyan_def, kreinShmulyan_def, hb11, hb12, hb21, hb22]
  have h1 : (1 : Matrix (Fin k') (Fin k') ℂ) - ζ.toBlocks₂₂.submatrix e e * u.submatrix e e =
      (1 - ζ.toBlocks₂₂ * u).submatrix e e := by
    rw [← submatrix_mul _ _ _ _ _ e.bijective, ← submatrix_one_equiv e]; ext i l; rfl
  rw [h1, inv_submatrix_equiv e, ← submatrix_mul _ _ _ _ _ e.bijective,
    ← submatrix_mul _ _ _ _ _ e.bijective, ← submatrix_mul _ _ _ _ _ e.bijective, submatrix_id_id]

private lemma l2_opNorm_one_neretinTensor_le {p q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    ‖neretinTensor (1 : Matrix (Fin p) (Fin p) ℂ) A‖ ≤ ‖A‖ :=
  (l2_opNorm_neretinTensor_le _ _).trans (mul_le_of_le_one_left (norm_nonneg A) l2_opNorm_one_le)

private lemma l2_opNorm_one_neretinTensor_lt_one {p q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A ∈ matrixBall q) : ‖neretinTensor (1 : Matrix (Fin p) (Fin p) ℂ) A‖ < 1 :=
  (l2_opNorm_one_neretinTensor_le A).trans_lt (mem_matrixBall_iff.mp hA)

private lemma det_ne_zero_of_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ x : Fin n → ℂ, M *ᵥ x = 0 → x = 0) : M.det ≠ 0 := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; exact h x hx
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  let N : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun v ↦ e.apply_symm_apply v
  intro h0
  have h1 : M.det * N.det = 1 := by rw [← det_mul, hMN, det_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma mulVec_eq_zero_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hdet : M.det ≠ 0) {x : Fin n → ℂ} (hx : M *ᵥ x = 0) : x = 0 := by
  have h1 := congrArg (M⁻¹ *ᵥ ·) hx
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec,
    mulVec_zero] at h1

private def sumSumSumComm (α β γ δ : Type*) : (α ⊕ β) ⊕ (γ ⊕ δ) ≃ (α ⊕ γ) ⊕ (β ⊕ δ) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inl c) => Sum.inl (Sum.inr c)
    | Sum.inr (Sum.inr d) => Sum.inr (Sum.inr d)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr c) => Sum.inr (Sum.inl c)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
    | Sum.inr (Sum.inr d) => Sum.inr (Sum.inr d)
  left_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

end Helpers

/-! ### 1. Direct Sums — Theorem 1.2(a) (Subsection 3.1) -/
section DirectSums

/-- Direct sum $A \oplus B \in \mathrm{Mat}(\alpha + \beta, \mathbb{C})$ of two square matrices
$A \in \mathrm{Mat}(\alpha, \mathbb{C})$ and $B \in \mathrm{Mat}(\beta, \mathbb{C})$. -/
def matDirectSum {α β : ℕ} (A : Matrix (Fin α) (Fin α) ℂ) (B : Matrix (Fin β) (Fin β) ℂ) :
    Matrix (Fin (α + β)) (Fin (α + β)) ℂ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `matDirectSum`. -/
lemma matDirectSum_def {α β : ℕ} (A : Matrix (Fin α) (Fin α) ℂ) (B : Matrix (Fin β) (Fin β) ℂ) :
    matDirectSum A B =
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- `matDirectSum` sends identity matrices to the identity matrix. -/
@[simp] theorem matDirectSum_one (α β : ℕ) :
    matDirectSum (1 : Matrix (Fin α) (Fin α) ℂ) (1 : Matrix (Fin β) (Fin β) ℂ) = 1 := by
  rw [matDirectSum_def, fromBlocks_one, submatrix_one_equiv]

/-- Multiplicativity of `matDirectSum`. -/
theorem matDirectSum_mul {α β : ℕ} (A₁ A₂ : Matrix (Fin α) (Fin α) ℂ)
    (B₁ B₂ : Matrix (Fin β) (Fin β) ℂ) :
    matDirectSum (A₁ * A₂) (B₁ * B₂) = matDirectSum A₁ B₁ * matDirectSum A₂ B₂ := by
  rw [matDirectSum_def, matDirectSum_def, matDirectSum_def,
    ← submatrix_mul _ _ _ _ _ finSumFinEquiv.symm.bijective, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Conjugate transpose of `matDirectSum`. -/
theorem matDirectSum_conjTranspose {α β : ℕ} (A : Matrix (Fin α) (Fin α) ℂ)
    (B : Matrix (Fin β) (Fin β) ℂ) :
    (matDirectSum A B)ᴴ = matDirectSum Aᴴ Bᴴ := by
  simp only [matDirectSum_def, conjTranspose_submatrix, fromBlocks_conjTranspose,
    conjTranspose_zero]

/-- `matDirectSum` preserves membership in the unitary group. -/
theorem matDirectSum_mem_unitaryGroup {α β : ℕ} {A : Matrix (Fin α) (Fin α) ℂ}
    {B : Matrix (Fin β) (Fin β) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin α) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin β) ℂ) :
    matDirectSum A B ∈ Matrix.unitaryGroup (Fin (α + β)) ℂ :=
  submatrix_equiv_mem_unitary.mpr (fromBlocks_diag_mem_unitaryGroup hA hB)

/-- Equivalence splitting `Fin ((i + j) * m)` into `Fin (i * m) ⊕ Fin (j * m)` while preserving
the outer `Fin m` coordinate of `neretinProdEquiv`. -/
def neretinSumEquiv (i j m : ℕ) : Fin ((i + j) * m) ≃ Fin (i * m) ⊕ Fin (j * m) :=
  (neretinProdEquiv (i + j) m).symm.trans <|
    (Equiv.prodCongr (Equiv.refl (Fin m)) finSumFinEquiv.symm).trans <|
      (Equiv.prodSumDistrib (Fin m) (Fin i) (Fin j)).trans <|
        Equiv.sumCongr (neretinProdEquiv i m) (neretinProdEquiv j m)

/-- Definitional unfolding of `neretinSumEquiv`. -/
lemma neretinSumEquiv_def (i j m : ℕ) :
    neretinSumEquiv i j m =
      (neretinProdEquiv (i + j) m).symm.trans
        ((Equiv.prodCongr (Equiv.refl (Fin m)) finSumFinEquiv.symm).trans
          ((Equiv.prodSumDistrib (Fin m) (Fin i) (Fin j)).trans
            (Equiv.sumCongr (neretinProdEquiv i m) (neretinProdEquiv j m)))) := by rfl

private lemma neretinSumEquiv_apply_inl {i j m : ℕ} (r : Fin ((i + j) * m)) {a : Fin i}
    (h : finSumFinEquiv.symm ((neretinProdEquiv (i + j) m).symm r).2 = Sum.inl a) :
    neretinSumEquiv i j m r =
      Sum.inl (neretinProdEquiv i m (((neretinProdEquiv (i + j) m).symm r).1, a)) := by
  rw [neretinSumEquiv_def]
  simp only [Equiv.trans_apply]
  rcases hpair : (neretinProdEquiv (i + j) m).symm r with ⟨μ, k⟩
  rw [hpair] at h
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, h]
  rfl

private lemma neretinSumEquiv_apply_inr {i j m : ℕ} (r : Fin ((i + j) * m)) {b : Fin j}
    (h : finSumFinEquiv.symm ((neretinProdEquiv (i + j) m).symm r).2 = Sum.inr b) :
    neretinSumEquiv i j m r =
      Sum.inr (neretinProdEquiv j m (((neretinProdEquiv (i + j) m).symm r).1, b)) := by
  rw [neretinSumEquiv_def]
  simp only [Equiv.trans_apply]
  rcases hpair : (neretinProdEquiv (i + j) m).symm r with ⟨μ, k⟩
  rw [hpair] at h
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, h]
  rfl

private lemma neretinTensor_one_add_eq_fromBlocks (i j m : ℕ) (S : Matrix (Fin m) (Fin m) ℂ) :
    neretinTensor (1 : Matrix (Fin (i + j)) (Fin (i + j)) ℂ) S =
      (Matrix.fromBlocks (neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S) 0 0
        (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S)).submatrix
        (neretinSumEquiv i j m) (neretinSumEquiv i j m) := by
  ext r s
  rw [neretinTensor_apply, Matrix.submatrix_apply]
  set p := (neretinProdEquiv (i + j) m).symm r
  set q := (neretinProdEquiv (i + j) m).symm s
  have hp : p.2 = finSumFinEquiv (finSumFinEquiv.symm p.2) :=
    (finSumFinEquiv.apply_symm_apply _).symm
  have hq : q.2 = finSumFinEquiv (finSumFinEquiv.symm q.2) :=
    (finSumFinEquiv.apply_symm_apply _).symm
  rcases h1 : finSumFinEquiv.symm p.2 with a | b <;> rcases h2 : finSumFinEquiv.symm q.2 with c | d
  · rw [neretinSumEquiv_apply_inl r h1, neretinSumEquiv_apply_inl s h2, fromBlocks_apply₁₁,
      neretinTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hiff : p.2 = q.2 ↔ a = c := by
      rw [hp, hq, h1, h2, finSumFinEquiv.injective.eq_iff, Sum.inl.injEq]
    by_cases h : a = c <;> simp [Matrix.one_apply, h, hiff, p, q]
  · rw [neretinSumEquiv_apply_inl r h1, neretinSumEquiv_apply_inr s h2, fromBlocks_apply₁₂,
      Matrix.zero_apply]
    have hne : p.2 ≠ q.2 := by rw [hp, hq, h1, h2]; exact finSumFinEquiv.injective.ne Sum.inl_ne_inr
    simp [hne]
  · rw [neretinSumEquiv_apply_inr r h1, neretinSumEquiv_apply_inl s h2, fromBlocks_apply₂₁,
      Matrix.zero_apply]
    have hne : p.2 ≠ q.2 := by rw [hp, hq, h1, h2]; exact finSumFinEquiv.injective.ne Sum.inr_ne_inl
    simp [hne]
  · rw [neretinSumEquiv_apply_inr r h1, neretinSumEquiv_apply_inr s h2, fromBlocks_apply₂₂,
      neretinTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hiff : p.2 = q.2 ↔ b = d := by
      rw [hp, hq, h1, h2, finSumFinEquiv.injective.eq_iff, Sum.inr.injEq]
    by_cases h : b = d <;> simp [Matrix.one_apply, h, hiff, p, q]

/-- Coordinate equivalence interleaving the coordinates of two colligations for
`colligationDirectSum`. -/
def colligationDirectSumEquiv (α β m i j : ℕ) :
    Fin (α + β) ⊕ Fin ((i + j) * m) ≃ (Fin α ⊕ Fin (i * m)) ⊕ (Fin β ⊕ Fin (j * m)) :=
  (Equiv.sumCongr finSumFinEquiv.symm (neretinSumEquiv i j m)).trans
    (sumSumSumComm (Fin α) (Fin β) (Fin (i * m)) (Fin (j * m)))

/-- Direct sum $g (\oplus) \tilde g$ of two colligations
$g \in \mathrm{Mat}(\alpha + i m, \mathbb{C})$ and
$\tilde g \in \mathrm{Mat}(\beta + j m, \mathbb{C})$. -/
def colligationDirectSum {α β m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ) :
    Matrix (Fin (α + β) ⊕ Fin ((i + j) * m)) (Fin (α + β) ⊕ Fin ((i + j) * m)) ℂ :=
  (Matrix.fromBlocks g₁ 0 0 g₂).submatrix
    (colligationDirectSumEquiv α β m i j) (colligationDirectSumEquiv α β m i j)

/-- Definitional unfolding of `colligationDirectSum`. -/
lemma colligationDirectSum_def {α β m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ) :
    colligationDirectSum g₁ g₂ =
      (Matrix.fromBlocks g₁ 0 0 g₂).submatrix
        (colligationDirectSumEquiv α β m i j) (colligationDirectSumEquiv α β m i j) := by rfl

/-- `colligationDirectSum` preserves membership in the unitary group. -/
theorem colligationDirectSum_mem_unitaryGroup {α β m i j : ℕ}
    {g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ}
    {g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ}
    (hg₁ : g₁ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (i * m)) ℂ)
    (hg₂ : g₂ ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (j * m)) ℂ) :
    colligationDirectSum g₁ g₂ ∈
      Matrix.unitaryGroup (Fin (α + β) ⊕ Fin ((i + j) * m)) ℂ :=
  submatrix_equiv_mem_unitary.mpr (fromBlocks_diag_mem_unitaryGroup hg₁ hg₂)

/-- Characteristic function of `colligationDirectSum g₁ g₂` equals the direct sum of the
characteristic functions whenever both denominators are invertible. -/
theorem charFun_colligationDirectSum {α β m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ)
    (h₁ : (1 - g₁.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S).det ≠ 0)
    (h₂ : (1 - g₂.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S).det ≠ 0) :
    charFun (colligationDirectSum g₁ g₂) S = matDirectSum (charFun g₁ S) (charFun g₂ S) := by
  let e₁ := (finSumFinEquiv (m := α) (n := β)).symm
  let e₂ := neretinSumEquiv i j m
  have hb11 : (colligationDirectSum g₁ g₂).toBlocks₁₁ =
      (Matrix.fromBlocks g₁.toBlocks₁₁ 0 0 g₂.toBlocks₁₁).submatrix e₁ e₁ := by
    ext r s
    change (Matrix.fromBlocks g₁ 0 0 g₂) (colligationDirectSumEquiv α β m i j (Sum.inl r))
      (colligationDirectSumEquiv α β m i j (Sum.inl s)) = _
    simp only [colligationDirectSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Matrix.submatrix_apply, e₁]
    rcases finSumFinEquiv.symm r with a | b <;> rcases finSumFinEquiv.symm s with c | d <;> rfl
  have hb12 : (colligationDirectSum g₁ g₂).toBlocks₁₂ =
      (Matrix.fromBlocks g₁.toBlocks₁₂ 0 0 g₂.toBlocks₁₂).submatrix e₁ e₂ := by
    ext r s
    change (Matrix.fromBlocks g₁ 0 0 g₂) (colligationDirectSumEquiv α β m i j (Sum.inl r))
      (colligationDirectSumEquiv α β m i j (Sum.inr s)) = _
    simp only [colligationDirectSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Matrix.submatrix_apply, e₁, e₂]
    rcases finSumFinEquiv.symm r with a | b <;> rcases neretinSumEquiv i j m s with c | d <;> rfl
  have hb21 : (colligationDirectSum g₁ g₂).toBlocks₂₁ =
      (Matrix.fromBlocks g₁.toBlocks₂₁ 0 0 g₂.toBlocks₂₁).submatrix e₂ e₁ := by
    ext r s
    change (Matrix.fromBlocks g₁ 0 0 g₂) (colligationDirectSumEquiv α β m i j (Sum.inr r))
      (colligationDirectSumEquiv α β m i j (Sum.inl s)) = _
    simp only [colligationDirectSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Matrix.submatrix_apply, e₁, e₂]
    rcases neretinSumEquiv i j m r with a | b <;> rcases finSumFinEquiv.symm s with c | d <;> rfl
  have hb22 : (colligationDirectSum g₁ g₂).toBlocks₂₂ =
      (Matrix.fromBlocks g₁.toBlocks₂₂ 0 0 g₂.toBlocks₂₂).submatrix e₂ e₂ := by
    ext r s
    change (Matrix.fromBlocks g₁ 0 0 g₂) (colligationDirectSumEquiv α β m i j (Sum.inr r))
      (colligationDirectSumEquiv α β m i j (Sum.inr s)) = _
    simp only [colligationDirectSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Matrix.submatrix_apply, e₂]
    rcases neretinSumEquiv i j m r with a | b <;> rcases neretinSumEquiv i j m s with c | d <;> rfl
  set U₁ := neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S
  set U₂ := neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S
  have hU : neretinTensor (1 : Matrix (Fin (i + j)) (Fin (i + j)) ℂ) S =
      (Matrix.fromBlocks U₁ 0 0 U₂).submatrix e₂ e₂ := neretinTensor_one_add_eq_fromBlocks i j m S
  have hdenom : (1 : Matrix (Fin ((i + j) * m)) (Fin ((i + j) * m)) ℂ) -
      (Matrix.fromBlocks g₁.toBlocks₂₂ 0 0 g₂.toBlocks₂₂).submatrix e₂ e₂ *
        (Matrix.fromBlocks U₁ 0 0 U₂).submatrix e₂ e₂ =
      (Matrix.fromBlocks (1 - g₁.toBlocks₂₂ * U₁) 0 0
        (1 - g₂.toBlocks₂₂ * U₂)).submatrix e₂ e₂ := by
    rw [← submatrix_mul _ _ _ _ _ e₂.bijective, ← submatrix_one_equiv e₂, ← fromBlocks_one,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext r s
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    rcases e₂ r with a | b <;> rcases e₂ s with c | d <;> simp
  rw [charFun_eq_explicit, hb11, hb12, hb21, hb22, hU, hdenom, inv_submatrix_equiv e₂,
    fromBlocks_diag_inv h₁ h₂, ← submatrix_mul _ _ _ _ _ e₂.bijective,
    ← submatrix_mul _ _ _ _ _ e₂.bijective, ← submatrix_mul _ _ _ _ _ e₂.bijective,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [matDirectSum_def, charFun_eq_explicit, charFun_eq_explicit]
  ext r s
  simp only [Matrix.add_apply, Matrix.submatrix_apply, e₁]
  rcases finSumFinEquiv.symm r with a | b <;> rcases finSumFinEquiv.symm s with c | d <;>
    simp [U₁, U₂]

/-- The class of characteristic functions is closed under direct sums. -/
theorem thm_1_2_a {m α β : ℕ}
    {F₁ : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    {F₂ : matrixBall m → Matrix (Fin β) (Fin β) ℂ}
    (hF₁ : F₁ ∈ charSet m α) (hF₂ : F₂ ∈ charSet m β) :
    (fun z : matrixBall m ↦ matDirectSum (F₁ z) (F₂ z)) ∈ charSet m (α + β) := by
  obtain ⟨i, g₁, h₁⟩ := mem_charSet_iff.mp hF₁
  obtain ⟨j, g₂, h₂⟩ := mem_charSet_iff.mp hF₂
  refine mem_charSet_iff.mpr ⟨i + j, ⟨colligationDirectSum g₁.1 g₂.1,
    colligationDirectSum_mem_unitaryGroup g₁.2 g₂.2⟩, fun z ↦ ?_⟩
  rw [h₁ z, h₂ z, charFun_colligationDirectSum g₁.1 g₂.1 z.1
    (det_one_sub_charFun_ne_zero g₁.2 z.2) (det_one_sub_charFun_ne_zero g₂.2 z.2)]

end DirectSums

/-! ### 2. Pointwise Products — Theorem 1.3 (Subsection 3.2) -/
section PointwiseProducts

/-- Coordinate equivalence grouping `(Fin α ⊕ Fin (i * m)) ⊕ Fin (j * m)` inside
`Fin α ⊕ Fin ((i + j) * m)`. -/
def colligationProdLeftEquiv (α m i j : ℕ) :
    Fin α ⊕ Fin ((i + j) * m) ≃ (Fin α ⊕ Fin (i * m)) ⊕ Fin (j * m) :=
  (Equiv.sumCongr (Equiv.refl (Fin α)) (neretinSumEquiv i j m)).trans
    (Equiv.sumAssoc (Fin α) (Fin (i * m)) (Fin (j * m))).symm

/-- Coordinate equivalence grouping `(Fin α ⊕ Fin (j * m)) ⊕ Fin (i * m)` inside
`Fin α ⊕ Fin ((i + j) * m)`. -/
def colligationProdRightEquiv (α m i j : ℕ) :
    Fin α ⊕ Fin ((i + j) * m) ≃ (Fin α ⊕ Fin (j * m)) ⊕ Fin (i * m) :=
  (Equiv.sumCongr (Equiv.refl (Fin α))
    ((neretinSumEquiv i j m).trans (Equiv.sumComm (Fin (i * m)) (Fin (j * m))))).trans
    (Equiv.sumAssoc (Fin α) (Fin (j * m)) (Fin (i * m))).symm

/-- Left unitary embedding of a colligation $g_1 \in \mathrm{Mat}(\alpha + i m, \mathbb{C})$ into
$\mathrm{Mat}(\alpha + (i + j) m, \mathbb{C})$, acting as the identity on the $j m$ auxiliary
coordinates. -/
def colligationProdLeft {α m i : ℕ} (j : ℕ)
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ) :
    Matrix (Fin α ⊕ Fin ((i + j) * m)) (Fin α ⊕ Fin ((i + j) * m)) ℂ :=
  (Matrix.fromBlocks g₁ 0 0 (1 : Matrix (Fin (j * m)) (Fin (j * m)) ℂ)).submatrix
    (colligationProdLeftEquiv α m i j) (colligationProdLeftEquiv α m i j)

/-- Definitional unfolding of `colligationProdLeft`. -/
lemma colligationProdLeft_def {α m i : ℕ} (j : ℕ)
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ) :
    colligationProdLeft j g₁ =
      (Matrix.fromBlocks g₁ 0 0 (1 : Matrix (Fin (j * m)) (Fin (j * m)) ℂ)).submatrix
        (colligationProdLeftEquiv α m i j) (colligationProdLeftEquiv α m i j) := by rfl

/-- Right unitary embedding of a colligation $g_2 \in \mathrm{Mat}(\alpha + j m, \mathbb{C})$ into
$\mathrm{Mat}(\alpha + (i + j) m, \mathbb{C})$, acting as the identity on the $i m$ auxiliary
coordinates. -/
def colligationProdRight {α m j : ℕ} (i : ℕ)
    (g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ) :
    Matrix (Fin α ⊕ Fin ((i + j) * m)) (Fin α ⊕ Fin ((i + j) * m)) ℂ :=
  (Matrix.fromBlocks g₂ 0 0 (1 : Matrix (Fin (i * m)) (Fin (i * m)) ℂ)).submatrix
    (colligationProdRightEquiv α m i j) (colligationProdRightEquiv α m i j)

/-- Definitional unfolding of `colligationProdRight`. -/
lemma colligationProdRight_def {α m j : ℕ} (i : ℕ)
    (g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ) :
    colligationProdRight i g₂ =
      (Matrix.fromBlocks g₂ 0 0 (1 : Matrix (Fin (i * m)) (Fin (i * m)) ℂ)).submatrix
        (colligationProdRightEquiv α m i j) (colligationProdRightEquiv α m i j) := by rfl

/-- Product $g_1 \odot g_2$ of two colligations corresponding to pointwise multiplication of
characteristic functions. -/
def colligationProd {α m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ) :
    Matrix (Fin α ⊕ Fin ((i + j) * m)) (Fin α ⊕ Fin ((i + j) * m)) ℂ :=
  colligationProdLeft j g₁ * colligationProdRight i g₂

/-- Definitional unfolding of `colligationProd`. -/
lemma colligationProd_def {α m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ) :
    colligationProd g₁ g₂ = colligationProdLeft j g₁ * colligationProdRight i g₂ := by rfl

/-- `colligationProdLeft` preserves membership in the unitary group. -/
theorem colligationProdLeft_mem_unitaryGroup {α m i : ℕ} (j : ℕ)
    {g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ}
    (hg₁ : g₁ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (i * m)) ℂ) :
    colligationProdLeft j g₁ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin ((i + j) * m)) ℂ :=
  submatrix_equiv_mem_unitary.mpr (fromBlocks_diag_mem_unitaryGroup hg₁ (one_mem _))

/-- `colligationProdRight` preserves membership in the unitary group. -/
theorem colligationProdRight_mem_unitaryGroup {α m j : ℕ} (i : ℕ)
    {g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ}
    (hg₂ : g₂ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) :
    colligationProdRight i g₂ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin ((i + j) * m)) ℂ :=
  submatrix_equiv_mem_unitary.mpr (fromBlocks_diag_mem_unitaryGroup hg₂ (one_mem _))

/-- `colligationProd` preserves membership in the unitary group. -/
theorem colligationProd_mem_unitaryGroup {α m i j : ℕ}
    {g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ}
    {g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ}
    (hg₁ : g₁ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (i * m)) ℂ)
    (hg₂ : g₂ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) :
    colligationProd g₁ g₂ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin ((i + j) * m)) ℂ :=
  mul_mem (colligationProdLeft_mem_unitaryGroup j hg₁) (colligationProdRight_mem_unitaryGroup i hg₂)

private lemma colligationProdLeft_mulVec {α m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (r : Fin α → ℂ) (w₁ : Fin (i * m) → ℂ) (w₂ : Fin (j * m) → ℂ) :
    let u := g₁ *ᵥ Sum.elim r w₁
    colligationProdLeft j g₁ *ᵥ Sum.elim r (Sum.elim w₁ w₂ ∘ neretinSumEquiv i j m) =
      Sum.elim (u ∘ Sum.inl)
        (Sum.elim (u ∘ Sum.inr) w₂ ∘ neretinSumEquiv i j m) := by
  intro u
  rw [colligationProdLeft_def, submatrix_mulVec_equiv]
  have hvec : Sum.elim r (Sum.elim w₁ w₂ ∘ neretinSumEquiv i j m) ∘
      (colligationProdLeftEquiv α m i j).symm = Sum.elim (Sum.elim r w₁) w₂ := by
    ext ((a | b) | c)
    · rfl
    · change (Sum.elim w₁ w₂) (neretinSumEquiv i j m ((neretinSumEquiv i j m).symm (Sum.inl b))) =
        w₁ b
      rw [Equiv.apply_symm_apply]; rfl
    · change (Sum.elim w₁ w₂) (neretinSumEquiv i j m ((neretinSumEquiv i j m).symm (Sum.inr c))) =
        w₂ c
      rw [Equiv.apply_symm_apply]; rfl
  rw [hvec, fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]
  ext (a | k)
  · rfl
  · simp only [Function.comp_apply, Sum.elim_inr, colligationProdLeftEquiv, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inr]
    rcases neretinSumEquiv i j m k with b | c <;> rfl

private lemma colligationProdRight_mulVec {α m i j : ℕ}
    (g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    (q : Fin α → ℂ) (w₁ : Fin (i * m) → ℂ) (w₂ : Fin (j * m) → ℂ) :
    let v := g₂ *ᵥ Sum.elim q w₂
    colligationProdRight i g₂ *ᵥ Sum.elim q (Sum.elim w₁ w₂ ∘ neretinSumEquiv i j m) =
      Sum.elim (v ∘ Sum.inl)
        (Sum.elim w₁ (v ∘ Sum.inr) ∘ neretinSumEquiv i j m) := by
  intro v
  rw [colligationProdRight_def, submatrix_mulVec_equiv]
  have hvec : Sum.elim q (Sum.elim w₁ w₂ ∘ neretinSumEquiv i j m) ∘
      (colligationProdRightEquiv α m i j).symm = Sum.elim (Sum.elim q w₂) w₁ := by
    ext ((a | c) | b)
    · rfl
    · change (Sum.elim w₁ w₂) (neretinSumEquiv i j m ((neretinSumEquiv i j m).symm (Sum.inr c))) =
        w₂ c
      rw [Equiv.apply_symm_apply]; rfl
    · change (Sum.elim w₁ w₂) (neretinSumEquiv i j m ((neretinSumEquiv i j m).symm (Sum.inl b))) =
        w₁ b
      rw [Equiv.apply_symm_apply]; rfl
  rw [hvec, fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]
  ext (a | k)
  · rfl
  · simp only [Function.comp_apply, Sum.elim_inr, colligationProdRightEquiv, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inr]
    rcases neretinSumEquiv i j m k with b | c <;> rfl

private lemma neretinTensor_one_add_mulVec {i j m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (x₁ : Fin (i * m) → ℂ) (x₂ : Fin (j * m) → ℂ) :
    neretinTensor (1 : Matrix (Fin (i + j)) (Fin (i + j)) ℂ) S *ᵥ
        (Sum.elim x₁ x₂ ∘ neretinSumEquiv i j m) =
      Sum.elim (neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S *ᵥ x₁)
        (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S *ᵥ x₂) ∘ neretinSumEquiv i j m := by
  rw [neretinTensor_one_add_eq_fromBlocks, submatrix_mulVec_equiv]
  have hcomp : (Sum.elim x₁ x₂ ∘ neretinSumEquiv i j m) ∘ (neretinSumEquiv i j m).symm =
      Sum.elim x₁ x₂ := by ext (a | b) <;> simp
  rw [hcomp, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  ext k
  simp only [Function.comp_apply]
  rcases neretinSumEquiv i j m k with b | c <;> rfl

/-- Invertibility of the characteristic-function denominator for `colligationProd g₁ g₂`. -/
theorem det_one_sub_colligationProd_ne_zero {α m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ)
    (h₁ : (1 - g₁.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S).det ≠ 0)
    (h₂ : (1 - g₂.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S).det ≠ 0) :
    (1 - (colligationProd g₁ g₂).toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin (i + j)) (Fin (i + j)) ℂ) S).det ≠ 0 := by
  refine det_ne_zero_of_mulVec_eq_zero fun x hx ↦ ?_
  set U := neretinTensor (1 : Matrix (Fin (i + j)) (Fin (i + j)) ℂ) S
  set U₁ := neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S
  set U₂ := neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S
  let x₁ : Fin (i * m) → ℂ := fun b ↦ x ((neretinSumEquiv i j m).symm (Sum.inl b))
  let x₂ : Fin (j * m) → ℂ := fun c ↦ x ((neretinSumEquiv i j m).symm (Sum.inr c))
  have hx_eq : x = Sum.elim x₁ x₂ ∘ neretinSumEquiv i j m := by
    ext k; simp only [Function.comp_apply]
    rcases hk : neretinSumEquiv i j m k with b | c
    · rw [Sum.elim_inl]; simp only [x₁, ← hk, Equiv.symm_apply_apply]
    · rw [Sum.elim_inr]; simp only [x₂, ← hk, Equiv.symm_apply_apply]
  have hDx : (colligationProd g₁ g₂).toBlocks₂₂ *ᵥ (U *ᵥ x) = x := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at hx
    exact hx.symm
  have hLR : colligationProd g₁ g₂ *ᵥ Sum.elim 0 (U *ᵥ x) =
      Sum.elim ((colligationProd g₁ g₂).toBlocks₁₂ *ᵥ (U *ᵥ x)) x := by
    conv_lhs => rw [← (colligationProd g₁ g₂).fromBlocks_toBlocks]
    rw [fromBlocks_mulVec]
    have h0 : Sum.elim (0 : Fin α → ℂ) (U *ᵥ x) ∘ Sum.inl = 0 := by ext a; rfl
    have h1 : Sum.elim (0 : Fin α → ℂ) (U *ᵥ x) ∘ Sum.inr = U *ᵥ x := by ext k; rfl
    rw [h0, h1, mulVec_zero, mulVec_zero, zero_add, zero_add, hDx]
  have hLR_calc : colligationProd g₁ g₂ *ᵥ Sum.elim 0 (U *ᵥ x) =
      Sum.elim ((g₁ *ᵥ Sum.elim ((g₂ *ᵥ Sum.elim 0 (U₂ *ᵥ x₂)) ∘ Sum.inl) (U₁ *ᵥ x₁)) ∘ Sum.inl)
        (Sum.elim ((g₁ *ᵥ Sum.elim ((g₂ *ᵥ Sum.elim 0 (U₂ *ᵥ x₂)) ∘ Sum.inl) (U₁ *ᵥ x₁)) ∘ Sum.inr)
          ((g₂ *ᵥ Sum.elim 0 (U₂ *ᵥ x₂)) ∘ Sum.inr) ∘ neretinSumEquiv i j m) := by
    rw [colligationProd_def, ← mulVec_mulVec, hx_eq, neretinTensor_one_add_mulVec,
      colligationProdRight_mulVec, colligationProdLeft_mulVec]
  rw [hLR_calc, hx_eq] at hLR
  have h2_eq : (g₂ *ᵥ Sum.elim 0 (U₂ *ᵥ x₂)) ∘ Sum.inr = x₂ := by
    ext c
    have h := congrFun hLR (Sum.inr ((neretinSumEquiv i j m).symm (Sum.inr c)))
    simpa only [Sum.elim_inr, Function.comp_apply, Equiv.apply_symm_apply] using h
  have hx2_zero : x₂ = 0 := by
    refine mulVec_eq_zero_of_det_ne_zero h₂ ?_
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero]
    conv_lhs => rw [← h2_eq]
    conv_lhs => rw [← g₂.fromBlocks_toBlocks, fromBlocks_mulVec]
    ext c; simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hg2_inl : (g₂ *ᵥ Sum.elim 0 (U₂ *ᵥ x₂)) ∘ Sum.inl = 0 := by
    have hzero : Sum.elim (0 : Fin α → ℂ) (0 : Fin (j * m) → ℂ) = 0 := by ext (a | c) <;> rfl
    rw [hx2_zero, mulVec_zero, hzero, mulVec_zero]; rfl
  have h1_eq : (g₁ *ᵥ Sum.elim 0 (U₁ *ᵥ x₁)) ∘ Sum.inr = x₁ := by
    ext b
    have h := congrFun hLR (Sum.inr ((neretinSumEquiv i j m).symm (Sum.inl b)))
    rw [hg2_inl] at h
    simpa only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply, Equiv.apply_symm_apply] using h
  have hx1_zero : x₁ = 0 := by
    refine mulVec_eq_zero_of_det_ne_zero h₁ ?_
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero]
    conv_lhs => rw [← h1_eq]
    conv_lhs => rw [← g₁.fromBlocks_toBlocks, fromBlocks_mulVec]
    ext b; simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hx_eq, hx1_zero, hx2_zero]
  ext k; simp only [Function.comp_apply, Pi.zero_apply]
  rcases neretinSumEquiv i j m k with b | c <;> rfl

/-- Characteristic function of `colligationProd g₁ g₂` equals the pointwise product
`charFun g₁ S * charFun g₂ S` whenever both denominators are invertible. -/
theorem charFun_colligationProd {α m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ)
    (h₁ : (1 - g₁.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S).det ≠ 0)
    (h₂ : (1 - g₂.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S).det ≠ 0) :
    charFun (colligationProd g₁ g₂) S = charFun g₁ S * charFun g₂ S := by
  have hdet := det_one_sub_colligationProd_ne_zero g₁ g₂ S h₁ h₂
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun q ↦ ?_
  change charFun (colligationProd g₁ g₂) S *ᵥ q = (charFun g₁ S * charFun g₂ S) *ᵥ q
  set U₁ := neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S
  set U₂ := neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S
  let r : Fin α → ℂ := charFun g₂ S *ᵥ q
  let x₂ : Fin (j * m) → ℂ := ((1 - g₂.toBlocks₂₂ * U₂)⁻¹ * g₂.toBlocks₂₁) *ᵥ q
  let p : Fin α → ℂ := charFun g₁ S *ᵥ r
  let x₁ : Fin (i * m) → ℂ := ((1 - g₁.toBlocks₂₂ * U₁)⁻¹ * g₁.toBlocks₂₁) *ᵥ r
  let x : Fin ((i + j) * m) → ℂ := Sum.elim x₁ x₂ ∘ neretinSumEquiv i j m
  have hg₂_elim : g₂ *ᵥ Sum.elim q (U₂ *ᵥ x₂) = Sum.elim r x₂ :=
    (charFun_eq_of_elim g₂ S h₂ r q x₂).mpr ⟨rfl, rfl⟩
  have hg₁_elim : g₁ *ᵥ Sum.elim r (U₁ *ᵥ x₁) = Sum.elim p x₁ :=
    (charFun_eq_of_elim g₁ S h₁ p r x₁).mpr ⟨rfl, rfl⟩
  have hprod_elim : colligationProd g₁ g₂ *ᵥ
      Sum.elim q (neretinTensor (1 : Matrix (Fin (i + j)) (Fin (i + j)) ℂ) S *ᵥ x) =
      Sum.elim p x := by
    rw [colligationProd_def, ← mulVec_mulVec]
    dsimp only [x]
    rw [neretinTensor_one_add_mulVec, colligationProdRight_mulVec, hg₂_elim]
    have hcomp_inl : Sum.elim r x₂ ∘ Sum.inl = r := by ext a; rfl
    have hcomp_inr : Sum.elim r x₂ ∘ Sum.inr = x₂ := by ext c; rfl
    rw [hcomp_inl, hcomp_inr, colligationProdLeft_mulVec, hg₁_elim]
    have hcomp_inl' : Sum.elim p x₁ ∘ Sum.inl = p := by ext a; rfl
    have hcomp_inr' : Sum.elim p x₁ ∘ Sum.inr = x₁ := by ext b; rfl
    rw [hcomp_inl', hcomp_inr']
  have hp_eq := ((charFun_eq_of_elim (colligationProd g₁ g₂) S hdet p q x).mp hprod_elim).1
  rw [← hp_eq]
  dsimp only [p, r]
  rw [mulVec_mulVec]

/-- The class `charSet m α` is closed under pointwise matrix multiplication. -/
theorem thm_1_3 {m α : ℕ}
    {F₁ F₂ : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF₁ : F₁ ∈ charSet m α) (hF₂ : F₂ ∈ charSet m α) :
    (fun z : matrixBall m ↦ F₁ z * F₂ z) ∈ charSet m α := by
  obtain ⟨i, g₁, h₁⟩ := mem_charSet_iff.mp hF₁
  obtain ⟨j, g₂, h₂⟩ := mem_charSet_iff.mp hF₂
  refine mem_charSet_iff.mpr ⟨i + j, ⟨colligationProd g₁.1 g₂.1,
    colligationProd_mem_unitaryGroup g₁.2 g₂.2⟩, fun z ↦ ?_⟩
  rw [h₁ z, h₂ z, charFun_colligationProd g₁.1 g₂.1 z.1
    (det_one_sub_charFun_ne_zero g₁.2 z.2) (det_one_sub_charFun_ne_zero g₂.2 z.2)]

end PointwiseProducts

/-! ### 3. Pointwise Tensor Products — Theorem 1.4 (Subsection 3.3) -/
section PointwiseTensors

/-- Rectangular colexicographic left tensoring $1_\alpha \otimes M$ of a $p \times q$ matrix
$M \in \mathrm{Mat}_{p \times q}(\mathbb{C})$. -/
def neretinOneTensorLeft (α : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin (α * p)) (Fin (α * q)) ℂ :=
  (M ⊗ₖ (1 : Matrix (Fin α) (Fin α) ℂ)).submatrix
    (neretinProdEquiv α p).symm (neretinProdEquiv α q).symm

/-- Definitional unfolding of `neretinOneTensorLeft`. -/
lemma neretinOneTensorLeft_def (α : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    neretinOneTensorLeft α M =
      (M ⊗ₖ (1 : Matrix (Fin α) (Fin α) ℂ)).submatrix
        (neretinProdEquiv α p).symm (neretinProdEquiv α q).symm := by rfl

/-- Entrywise formula for `neretinOneTensorLeft`. -/
@[simp, grind =] lemma neretinOneTensorLeft_apply (α : ℕ) {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℂ) (r : Fin (α * p)) (s : Fin (α * q)) :
    neretinOneTensorLeft α M r s =
      M ((neretinProdEquiv α p).symm r).1 ((neretinProdEquiv α q).symm s).1 *
        (1 : Matrix (Fin α) (Fin α) ℂ)
          ((neretinProdEquiv α p).symm r).2 ((neretinProdEquiv α q).symm s).2 := by rfl

/-- For square matrices, `neretinOneTensorLeft α A` coincides with `neretinTensor 1 A`. -/
theorem neretinOneTensorLeft_eq_neretinTensor (α : ℕ) {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    neretinOneTensorLeft α A = neretinTensor (1 : Matrix (Fin α) (Fin α) ℂ) A := by
  rw [neretinOneTensorLeft_def, neretinTensor_def]

/-- `neretinOneTensorLeft` maps `1` to `1`. -/
@[simp] theorem neretinOneTensorLeft_one (α p : ℕ) :
    neretinOneTensorLeft α (1 : Matrix (Fin p) (Fin p) ℂ) = 1 := by
  rw [neretinOneTensorLeft_eq_neretinTensor, neretinTensor_one_one]

/-- `neretinOneTensorLeft` maps `0` to `0`. -/
@[simp] theorem neretinOneTensorLeft_zero (α p q : ℕ) :
    neretinOneTensorLeft α (0 : Matrix (Fin p) (Fin q) ℂ) = 0 := by
  ext r s; simp

/-- Additivity of `neretinOneTensorLeft`. -/
theorem neretinOneTensorLeft_add (α : ℕ) {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) :
    neretinOneTensorLeft α (A + B) = neretinOneTensorLeft α A + neretinOneTensorLeft α B := by
  ext r s; simp [add_mul]

/-- Subtraction compatibility of `neretinOneTensorLeft`. -/
theorem neretinOneTensorLeft_sub (α : ℕ) {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) :
    neretinOneTensorLeft α (A - B) = neretinOneTensorLeft α A - neretinOneTensorLeft α B := by
  ext r s; simp [sub_mul]

/-- Multiplicativity of `neretinOneTensorLeft`. -/
theorem neretinOneTensorLeft_mul (α : ℕ) {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin r) ℂ) :
    neretinOneTensorLeft α (A * B) = neretinOneTensorLeft α A * neretinOneTensorLeft α B := by
  rw [neretinOneTensorLeft_def, neretinOneTensorLeft_def, neretinOneTensorLeft_def,
    ← submatrix_mul _ _ _ _ _ (neretinProdEquiv α q).symm.bijective, ← mul_kronecker_mul,
    Matrix.mul_one]

/-- Conjugate transpose of `neretinOneTensorLeft`. -/
theorem neretinOneTensorLeft_conjTranspose (α : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    (neretinOneTensorLeft α M)ᴴ = neretinOneTensorLeft α Mᴴ := by
  rw [neretinOneTensorLeft_def, neretinOneTensorLeft_def, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one]

/-- Inverse compatibility of `neretinOneTensorLeft` on square matrices. -/
theorem neretinOneTensorLeft_inv (α : ℕ) {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    (neretinOneTensorLeft α A)⁻¹ = neretinOneTensorLeft α A⁻¹ := by
  rcases eq_or_ne α 0 with rfl | hα
  · ext r s; exact Fin.elim0 (finCongr (Nat.zero_mul p) r)
  by_cases hA : A.det = 0
  · have hdet0 : (neretinOneTensorLeft α A).det = 0 := by
      rw [neretinOneTensorLeft_def, det_submatrix_equiv_self, det_kronecker, hA,
        Fintype.card_fin, zero_pow hα, zero_mul]
    have hAinv : A⁻¹ = 0 := by rw [inv_def, hA, Ring.inverse_zero, zero_smul]
    rw [inv_def, hdet0, Ring.inverse_zero, zero_smul, hAinv, neretinOneTensorLeft_zero]
  · refine inv_eq_right_inv ?_
    rw [← neretinOneTensorLeft_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      neretinOneTensorLeft_one]

/-- Rectangular colexicographic right tensoring $M \otimes 1_\beta$ of a $p \times q$ matrix
$M \in \mathrm{Mat}_{p \times q}(\mathbb{C})$. -/
def neretinTensorRightOne (β : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin (p * β)) (Fin (q * β)) ℂ :=
  ((1 : Matrix (Fin β) (Fin β) ℂ) ⊗ₖ M).submatrix
    (neretinProdEquiv p β).symm (neretinProdEquiv q β).symm

/-- Definitional unfolding of `neretinTensorRightOne`. -/
lemma neretinTensorRightOne_def (β : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    neretinTensorRightOne β M =
      ((1 : Matrix (Fin β) (Fin β) ℂ) ⊗ₖ M).submatrix
        (neretinProdEquiv p β).symm (neretinProdEquiv q β).symm := by rfl

/-- Entrywise formula for `neretinTensorRightOne`. -/
@[simp, grind =] lemma neretinTensorRightOne_apply (β : ℕ) {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℂ) (r : Fin (p * β)) (s : Fin (q * β)) :
    neretinTensorRightOne β M r s =
      (1 : Matrix (Fin β) (Fin β) ℂ)
          ((neretinProdEquiv p β).symm r).1 ((neretinProdEquiv q β).symm s).1 *
        M ((neretinProdEquiv p β).symm r).2 ((neretinProdEquiv q β).symm s).2 := by rfl

/-- For square matrices, `neretinTensorRightOne β A` coincides with `neretinTensor A 1`. -/
theorem neretinTensorRightOne_eq_neretinTensor (β : ℕ) {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    neretinTensorRightOne β A = neretinTensor A (1 : Matrix (Fin β) (Fin β) ℂ) := by
  rw [neretinTensorRightOne_def, neretinTensor_def]

/-- `neretinTensorRightOne` maps `1` to `1`. -/
@[simp] theorem neretinTensorRightOne_one (β p : ℕ) :
    neretinTensorRightOne β (1 : Matrix (Fin p) (Fin p) ℂ) = 1 := by
  rw [neretinTensorRightOne_eq_neretinTensor, neretinTensor_one_one]

/-- `neretinTensorRightOne` maps `0` to `0`. -/
@[simp] theorem neretinTensorRightOne_zero (β p q : ℕ) :
    neretinTensorRightOne β (0 : Matrix (Fin p) (Fin q) ℂ) = 0 := by
  ext r s; simp

/-- Additivity of `neretinTensorRightOne`. -/
theorem neretinTensorRightOne_add (β : ℕ) {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) :
    neretinTensorRightOne β (A + B) = neretinTensorRightOne β A + neretinTensorRightOne β B := by
  ext r s; simp [mul_add]

/-- Subtraction compatibility of `neretinTensorRightOne`. -/
theorem neretinTensorRightOne_sub (β : ℕ) {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) :
    neretinTensorRightOne β (A - B) = neretinTensorRightOne β A - neretinTensorRightOne β B := by
  ext r s; simp [mul_sub]

/-- Multiplicativity of `neretinTensorRightOne`. -/
theorem neretinTensorRightOne_mul (β : ℕ) {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin r) ℂ) :
    neretinTensorRightOne β (A * B) = neretinTensorRightOne β A * neretinTensorRightOne β B := by
  rw [neretinTensorRightOne_def, neretinTensorRightOne_def, neretinTensorRightOne_def,
    ← submatrix_mul _ _ _ _ _ (neretinProdEquiv q β).symm.bijective, ← mul_kronecker_mul,
    Matrix.mul_one]

/-- Conjugate transpose of `neretinTensorRightOne`. -/
theorem neretinTensorRightOne_conjTranspose (β : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    (neretinTensorRightOne β M)ᴴ = neretinTensorRightOne β Mᴴ := by
  rw [neretinTensorRightOne_def, neretinTensorRightOne_def, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one]

/-- Inverse compatibility of `neretinTensorRightOne` on square matrices. -/
theorem neretinTensorRightOne_inv (β : ℕ) {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    (neretinTensorRightOne β A)⁻¹ = neretinTensorRightOne β A⁻¹ := by
  rcases eq_or_ne β 0 with rfl | hβ
  · ext r s; exact Fin.elim0 (finCongr (Nat.mul_zero p) r)
  by_cases hA : A.det = 0
  · have hdet0 : (neretinTensorRightOne β A).det = 0 := by
      rw [neretinTensorRightOne_def, det_submatrix_equiv_self, det_kronecker, det_one,
        one_pow, one_mul, hA, Fintype.card_fin, zero_pow hβ]
    have hAinv : A⁻¹ = 0 := by rw [inv_def, hA, Ring.inverse_zero, zero_smul]
    rw [inv_def, hdet0, Ring.inverse_zero, zero_smul, hAinv, neretinTensorRightOne_zero]
  · refine inv_eq_right_inv ?_
    rw [← neretinTensorRightOne_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      neretinTensorRightOne_one]

/-- Block-wise left tensoring $1_j \otimes f$ of a $2 \times 2$ block matrix
$f \in \mathrm{Mat}(\beta + k, \mathbb{C})$. -/
def kreinShmulyanLeftTensor (j : ℕ) {β k : ℕ}
    (f : Matrix (Fin β ⊕ Fin k) (Fin β ⊕ Fin k) ℂ) :
    Matrix (Fin (j * β) ⊕ Fin (j * k)) (Fin (j * β) ⊕ Fin (j * k)) ℂ :=
  Matrix.fromBlocks (neretinOneTensorLeft j f.toBlocks₁₁) (neretinOneTensorLeft j f.toBlocks₁₂)
    (neretinOneTensorLeft j f.toBlocks₂₁) (neretinOneTensorLeft j f.toBlocks₂₂)

/-- Definitional unfolding of `kreinShmulyanLeftTensor`. -/
lemma kreinShmulyanLeftTensor_def (j : ℕ) {β k : ℕ}
    (f : Matrix (Fin β ⊕ Fin k) (Fin β ⊕ Fin k) ℂ) :
    kreinShmulyanLeftTensor j f =
      Matrix.fromBlocks (neretinOneTensorLeft j f.toBlocks₁₁)
        (neretinOneTensorLeft j f.toBlocks₁₂)
        (neretinOneTensorLeft j f.toBlocks₂₁)
        (neretinOneTensorLeft j f.toBlocks₂₂) := by rfl

/-- `kreinShmulyanLeftTensor` preserves membership in the unitary group. -/
theorem kreinShmulyanLeftTensor_mem_unitaryGroup (j : ℕ) {β k : ℕ}
    {f : Matrix (Fin β ⊕ Fin k) (Fin β ⊕ Fin k) ℂ}
    (hf : f ∈ Matrix.unitaryGroup (Fin β ⊕ Fin k) ℂ) :
    kreinShmulyanLeftTensor j f ∈ Matrix.unitaryGroup (Fin (j * β) ⊕ Fin (j * k)) ℂ := by
  have hf1 : fᴴ * f = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hf
  have hblocks : (Matrix.fromBlocks f.toBlocks₁₁ f.toBlocks₁₂ f.toBlocks₂₁ f.toBlocks₂₂)ᴴ *
      Matrix.fromBlocks f.toBlocks₁₁ f.toBlocks₁₂ f.toBlocks₂₁ f.toBlocks₂₂ =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [fromBlocks_toBlocks, fromBlocks_one, hf1]
  rw [fromBlocks_conjTranspose, fromBlocks_multiply] at hblocks
  have h11 : f.toBlocks₁₁ᴴ * f.toBlocks₁₁ + f.toBlocks₂₁ᴴ * f.toBlocks₂₁ = 1 := by
    simpa only [toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hblocks
  have h12 : f.toBlocks₁₁ᴴ * f.toBlocks₁₂ + f.toBlocks₂₁ᴴ * f.toBlocks₂₂ = 0 := by
    simpa only [toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ hblocks
  have h21 : f.toBlocks₁₂ᴴ * f.toBlocks₁₁ + f.toBlocks₂₂ᴴ * f.toBlocks₂₁ = 0 := by
    simpa only [toBlocks_fromBlocks₂₁] using congrArg Matrix.toBlocks₂₁ hblocks
  have h22 : f.toBlocks₁₂ᴴ * f.toBlocks₁₂ + f.toBlocks₂₂ᴴ * f.toBlocks₂₂ = 1 := by
    simpa only [toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hblocks
  have hmul : (kreinShmulyanLeftTensor j f)ᴴ * kreinShmulyanLeftTensor j f = 1 := by
    rw [kreinShmulyanLeftTensor_def, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [neretinOneTensorLeft_conjTranspose, ← neretinOneTensorLeft_mul,
      ← neretinOneTensorLeft_add, h11, h12, h21, h22, neretinOneTensorLeft_one,
      neretinOneTensorLeft_zero, fromBlocks_one]
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨hmul, mul_eq_one_comm.mp hmul⟩

/-- Krein–Shmul'yan identity for `kreinShmulyanLeftTensor`:
$\sigma[1_j \otimes f; 1_j \otimes u] = 1_j \otimes \sigma[f; u]$. -/
theorem kreinShmulyan_kreinShmulyanLeftTensor (j : ℕ) {β k : ℕ}
    (f : Matrix (Fin β ⊕ Fin k) (Fin β ⊕ Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    kreinShmulyan (kreinShmulyanLeftTensor j f)
        (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) u) =
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) (kreinShmulyan f u) := by
  rw [kreinShmulyan_def, kreinShmulyan_def, kreinShmulyanLeftTensor_def, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    ← neretinOneTensorLeft_eq_neretinTensor j u,
    ← neretinOneTensorLeft_eq_neretinTensor j,
    ← neretinOneTensorLeft_one j k,
    ← neretinOneTensorLeft_mul, ← neretinOneTensorLeft_mul, ← neretinOneTensorLeft_sub,
    neretinOneTensorLeft_inv, ← neretinOneTensorLeft_mul, ← neretinOneTensorLeft_mul,
    ← neretinOneTensorLeft_add]

private lemma neretinTensor_one_mul_assoc (j i α : ℕ) (S : Matrix (Fin α) (Fin α) ℂ) :
    neretinTensor (1 : Matrix (Fin (j * i)) (Fin (j * i)) ℂ) S =
      (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ)
        (neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S)).submatrix
        (finCongr (Nat.mul_assoc j i α)) (finCongr (Nat.mul_assoc j i α)) := by
  have hval : ∀ (r : Fin ((j * i) * α)),
      let p := (neretinProdEquiv (j * i) α).symm r
      let q := (neretinProdEquiv j i).symm p.2
      (neretinProdEquiv j (i * α)).symm (finCongr (Nat.mul_assoc j i α) r) =
        (neretinProdEquiv i α (p.1, q.1), q.2) := by
    intro r p q
    apply (neretinProdEquiv j (i * α)).injective
    rw [Equiv.apply_symm_apply]
    ext
    have hr : (neretinProdEquiv (j * i) α p).val = r.val := by simp [p]
    have hp2 : (neretinProdEquiv j i q).val = p.2.val := by simp [q]
    simp only [neretinProdEquiv_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finProdFinEquiv, Equiv.coe_fn_mk] at hr hp2 ⊢
    rw [← hr, ← hp2]
    ring
  ext r s
  rw [neretinTensor_apply, Matrix.submatrix_apply, neretinTensor_apply, hval r, hval s,
    neretinTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  set p₁ := (neretinProdEquiv (j * i) α).symm r
  set p₂ := (neretinProdEquiv (j * i) α).symm s
  set q₁ := (neretinProdEquiv j i).symm p₁.2
  set q₂ := (neretinProdEquiv j i).symm p₂.2
  have hiff : p₁.2 = p₂.2 ↔ q₁.1 = q₂.1 ∧ q₁.2 = q₂.2 := by
    rw [← (neretinProdEquiv j i).symm.injective.eq_iff]
    exact Prod.ext_iff
  by_cases h1 : q₁.1 = q₂.1 <;> by_cases h2 : q₁.2 = q₂.2 <;>
    simp [Matrix.one_apply, hiff, h1, h2]

/-- Coordinate equivalence intertwining `Fin ((i * β) * m)` and `Fin ((i * m) * β)`. -/
def neretinSwapRightEquiv (i β m : ℕ) : Fin ((i * β) * m) ≃ Fin ((i * m) * β) :=
  (neretinProdEquiv (i * β) m).symm.trans <|
    (Equiv.prodCongr (Equiv.refl (Fin m)) (neretinProdEquiv i β).symm).trans <|
      (Equiv.prodAssoc (Fin m) (Fin β) (Fin i)).symm.trans <|
        (Equiv.prodCongr (Equiv.prodComm (Fin m) (Fin β)) (Equiv.refl (Fin i))).trans <|
          (Equiv.prodAssoc (Fin β) (Fin m) (Fin i)).trans <|
            (Equiv.prodCongr (Equiv.refl (Fin β)) (neretinProdEquiv i m)).trans <|
              neretinProdEquiv (i * m) β

private lemma neretinTensor_one_mul_right_swap (i β m : ℕ) (S : Matrix (Fin m) (Fin m) ℂ) :
    neretinTensor (1 : Matrix (Fin (i * β)) (Fin (i * β)) ℂ) S =
      (neretinTensor (neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S)
        (1 : Matrix (Fin β) (Fin β) ℂ)).submatrix
        (neretinSwapRightEquiv i β m) (neretinSwapRightEquiv i β m) := by
  ext r s
  simp only [neretinTensor_apply, Matrix.submatrix_apply, neretinSwapRightEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.prodComm_apply, Prod.map_apply,
    Prod.swap_prod_mk]
  set p₁ := (neretinProdEquiv (i * β) m).symm r
  set p₂ := (neretinProdEquiv (i * β) m).symm s
  set q₁ := (neretinProdEquiv i β).symm p₁.2
  set q₂ := (neretinProdEquiv i β).symm p₂.2
  have hiff : p₁.2 = p₂.2 ↔ q₁.1 = q₂.1 ∧ q₁.2 = q₂.2 := by
    rw [← (neretinProdEquiv i β).symm.injective.eq_iff]
    exact Prod.ext_iff
  by_cases h1 : q₁.1 = q₂.1 <;> by_cases h2 : q₁.2 = q₂.2 <;>
    simp [Matrix.one_apply, hiff, h1, h2, q₁, q₂]

/-- Block-wise right tensoring $g \otimes 1_\beta$ of a $2 \times 2$ block matrix
$g \in \mathrm{Mat}(\alpha + k, \mathbb{C})$. -/
def kreinShmulyanRightTensor (β : ℕ) {α k : ℕ}
    (g : Matrix (Fin α ⊕ Fin k) (Fin α ⊕ Fin k) ℂ) :
    Matrix (Fin (α * β) ⊕ Fin (k * β)) (Fin (α * β) ⊕ Fin (k * β)) ℂ :=
  Matrix.fromBlocks (neretinTensorRightOne β g.toBlocks₁₁) (neretinTensorRightOne β g.toBlocks₁₂)
    (neretinTensorRightOne β g.toBlocks₂₁) (neretinTensorRightOne β g.toBlocks₂₂)

/-- Definitional unfolding of `kreinShmulyanRightTensor`. -/
lemma kreinShmulyanRightTensor_def (β : ℕ) {α k : ℕ}
    (g : Matrix (Fin α ⊕ Fin k) (Fin α ⊕ Fin k) ℂ) :
    kreinShmulyanRightTensor β g =
      Matrix.fromBlocks (neretinTensorRightOne β g.toBlocks₁₁)
        (neretinTensorRightOne β g.toBlocks₁₂)
        (neretinTensorRightOne β g.toBlocks₂₁)
        (neretinTensorRightOne β g.toBlocks₂₂) := by rfl

/-- `kreinShmulyanRightTensor` preserves membership in the unitary group. -/
theorem kreinShmulyanRightTensor_mem_unitaryGroup (β : ℕ) {α k : ℕ}
    {g : Matrix (Fin α ⊕ Fin k) (Fin α ⊕ Fin k) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin k) ℂ) :
    kreinShmulyanRightTensor β g ∈ Matrix.unitaryGroup (Fin (α * β) ⊕ Fin (k * β)) ℂ := by
  have hg1 : gᴴ * g = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hg
  have hblocks : (Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂)ᴴ *
      Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂ =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [fromBlocks_toBlocks, fromBlocks_one, hg1]
  rw [fromBlocks_conjTranspose, fromBlocks_multiply] at hblocks
  have h11 : g.toBlocks₁₁ᴴ * g.toBlocks₁₁ + g.toBlocks₂₁ᴴ * g.toBlocks₂₁ = 1 := by
    simpa only [toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hblocks
  have h12 : g.toBlocks₁₁ᴴ * g.toBlocks₁₂ + g.toBlocks₂₁ᴴ * g.toBlocks₂₂ = 0 := by
    simpa only [toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ hblocks
  have h21 : g.toBlocks₁₂ᴴ * g.toBlocks₁₁ + g.toBlocks₂₂ᴴ * g.toBlocks₂₁ = 0 := by
    simpa only [toBlocks_fromBlocks₂₁] using congrArg Matrix.toBlocks₂₁ hblocks
  have h22 : g.toBlocks₁₂ᴴ * g.toBlocks₁₂ + g.toBlocks₂₂ᴴ * g.toBlocks₂₂ = 1 := by
    simpa only [toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hblocks
  have hmul : (kreinShmulyanRightTensor β g)ᴴ * kreinShmulyanRightTensor β g = 1 := by
    rw [kreinShmulyanRightTensor_def, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [neretinTensorRightOne_conjTranspose, ← neretinTensorRightOne_mul,
      ← neretinTensorRightOne_add, h11, h12, h21, h22, neretinTensorRightOne_one,
      neretinTensorRightOne_zero, fromBlocks_one]
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨hmul, mul_eq_one_comm.mp hmul⟩

/-- Krein–Shmul'yan identity for `kreinShmulyanRightTensor`:
$\sigma[g \otimes 1_\beta; u \otimes 1_\beta] = \sigma[g; u] \otimes 1_\beta$. -/
theorem kreinShmulyan_kreinShmulyanRightTensor (β : ℕ) {α k : ℕ}
    (g : Matrix (Fin α ⊕ Fin k) (Fin α ⊕ Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    kreinShmulyan (kreinShmulyanRightTensor β g)
        (neretinTensor u (1 : Matrix (Fin β) (Fin β) ℂ)) =
      neretinTensor (kreinShmulyan g u) (1 : Matrix (Fin β) (Fin β) ℂ) := by
  rw [kreinShmulyan_def, kreinShmulyan_def, kreinShmulyanRightTensor_def, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    ← neretinTensorRightOne_eq_neretinTensor β u,
    ← neretinTensorRightOne_eq_neretinTensor β,
    ← neretinTensorRightOne_one β k,
    ← neretinTensorRightOne_mul, ← neretinTensorRightOne_mul, ← neretinTensorRightOne_sub,
    neretinTensorRightOne_inv, ← neretinTensorRightOne_mul, ← neretinTensorRightOne_mul,
    ← neretinTensorRightOne_add]

/-- Colligation operation corresponding to $\Theta[g; S] \otimes 1_\beta$. -/
def colligationTensorRightOne {α m i : ℕ} (β : ℕ)
    (g : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ) :
    Matrix (Fin (α * β) ⊕ Fin ((i * β) * m)) (Fin (α * β) ⊕ Fin ((i * β) * m)) ℂ :=
  let e : Fin (α * β) ⊕ Fin ((i * β) * m) ≃ Fin (α * β) ⊕ Fin ((i * m) * β) :=
    Equiv.sumCongr (Equiv.refl (Fin (α * β))) (neretinSwapRightEquiv i β m)
  (kreinShmulyanRightTensor β g).submatrix e e

/-- Definitional unfolding of `colligationTensorRightOne`. -/
lemma colligationTensorRightOne_def {α m i : ℕ} (β : ℕ)
    (g : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ) :
    colligationTensorRightOne β g =
      (kreinShmulyanRightTensor β g).submatrix
        (Equiv.sumCongr (Equiv.refl (Fin (α * β))) (neretinSwapRightEquiv i β m))
        (Equiv.sumCongr (Equiv.refl (Fin (α * β))) (neretinSwapRightEquiv i β m)) := by rfl

/-- `colligationTensorRightOne` preserves membership in the unitary group. -/
theorem colligationTensorRightOne_mem_unitaryGroup {α m i : ℕ} (β : ℕ)
    {g : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (i * m)) ℂ) :
    colligationTensorRightOne β g ∈
      Matrix.unitaryGroup (Fin (α * β) ⊕ Fin ((i * β) * m)) ℂ :=
  submatrix_equiv_mem_unitary.mpr (kreinShmulyanRightTensor_mem_unitaryGroup β hg)

/-- Identity $\Theta[g \otimes 1_\beta; S] = \Theta[g; S] \otimes 1_\beta$. -/
theorem charFun_colligationTensorRightOne {α m i : ℕ} (β : ℕ)
    (g : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ) (S : Matrix (Fin m) (Fin m) ℂ) :
    charFun (colligationTensorRightOne β g) S =
      neretinTensor (charFun g S) (1 : Matrix (Fin β) (Fin β) ℂ) := by
  rw [charFun_def, colligationTensorRightOne_def, neretinTensor_one_mul_right_swap,
    kreinShmulyan_submatrix_inr, kreinShmulyan_kreinShmulyanRightTensor, charFun_def]

/-- Colligation operation corresponding to $1_\alpha \otimes \Theta[g; S]$. -/
def colligationOneTensorLeft (α : ℕ) {β m j : ℕ}
    (g : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ) :
    Matrix (Fin (α * β) ⊕ Fin ((α * j) * m)) (Fin (α * β) ⊕ Fin ((α * j) * m)) ℂ :=
  let e : Fin (α * β) ⊕ Fin ((α * j) * m) ≃ Fin (α * β) ⊕ Fin (α * (j * m)) :=
    Equiv.sumCongr (Equiv.refl (Fin (α * β))) (finCongr (Nat.mul_assoc α j m))
  (kreinShmulyanLeftTensor α g).submatrix e e

/-- Definitional unfolding of `colligationOneTensorLeft`. -/
lemma colligationOneTensorLeft_def (α : ℕ) {β m j : ℕ}
    (g : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ) :
    colligationOneTensorLeft α g =
      (kreinShmulyanLeftTensor α g).submatrix
        (Equiv.sumCongr (Equiv.refl (Fin (α * β))) (finCongr (Nat.mul_assoc α j m)))
        (Equiv.sumCongr (Equiv.refl (Fin (α * β))) (finCongr (Nat.mul_assoc α j m))) := by rfl

/-- `colligationOneTensorLeft` preserves membership in the unitary group. -/
theorem colligationOneTensorLeft_mem_unitaryGroup (α : ℕ) {β m j : ℕ}
    {g : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (j * m)) ℂ) :
    colligationOneTensorLeft α g ∈
      Matrix.unitaryGroup (Fin (α * β) ⊕ Fin ((α * j) * m)) ℂ :=
  submatrix_equiv_mem_unitary.mpr (kreinShmulyanLeftTensor_mem_unitaryGroup α hg)

/-- Identity $\Theta[1_\alpha \otimes g; S] = 1_\alpha \otimes \Theta[g; S]$. -/
theorem charFun_colligationOneTensorLeft (α : ℕ) {β m j : ℕ}
    (g : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ) (S : Matrix (Fin m) (Fin m) ℂ) :
    charFun (colligationOneTensorLeft α g) S =
      neretinTensor (1 : Matrix (Fin α) (Fin α) ℂ) (charFun g S) := by
  rw [charFun_def, colligationOneTensorLeft_def, neretinTensor_one_mul_assoc,
    kreinShmulyan_submatrix_inr, kreinShmulyan_kreinShmulyanLeftTensor, charFun_def]

/-- Tensor product of two colligations realizing the pointwise tensor product
$\Theta[g_1; S] \otimes \Theta[g_2; S] = (\Theta[g_1; S] \otimes 1_\beta)
(1_\alpha \otimes \Theta[g_2; S])$. -/
def colligationTensor {α β m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ) :
    Matrix (Fin (α * β) ⊕ Fin ((i * β + α * j) * m))
      (Fin (α * β) ⊕ Fin ((i * β + α * j) * m)) ℂ :=
  colligationProd (colligationTensorRightOne β g₁) (colligationOneTensorLeft α g₂)

/-- Definitional unfolding of `colligationTensor`. -/
lemma colligationTensor_def {α β m i j : ℕ}
    (g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ)
    (g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ) :
    colligationTensor g₁ g₂ =
      colligationProd (colligationTensorRightOne β g₁) (colligationOneTensorLeft α g₂) := by rfl

/-- `colligationTensor` preserves membership in the unitary group. -/
theorem colligationTensor_mem_unitaryGroup {α β m i j : ℕ}
    {g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ}
    {g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ}
    (hg₁ : g₁ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (i * m)) ℂ)
    (hg₂ : g₂ ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (j * m)) ℂ) :
    colligationTensor g₁ g₂ ∈
      Matrix.unitaryGroup (Fin (α * β) ⊕ Fin ((i * β + α * j) * m)) ℂ :=
  colligationProd_mem_unitaryGroup (colligationTensorRightOne_mem_unitaryGroup β hg₁)
    (colligationOneTensorLeft_mem_unitaryGroup α hg₂)

/-- Characteristic function of `colligationTensor g₁ g₂` on `matrixBall m` equals the pointwise
tensor product `neretinTensor (charFun g₁ S) (charFun g₂ S)`. -/
theorem charFun_colligationTensor {α β m i j : ℕ}
    {g₁ : Matrix (Fin α ⊕ Fin (i * m)) (Fin α ⊕ Fin (i * m)) ℂ}
    {g₂ : Matrix (Fin β ⊕ Fin (j * m)) (Fin β ⊕ Fin (j * m)) ℂ}
    (hg₁ : g₁ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (i * m)) ℂ)
    (hg₂ : g₂ ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (j * m)) ℂ)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S ∈ matrixBall m) :
    charFun (colligationTensor g₁ g₂) S = neretinTensor (charFun g₁ S) (charFun g₂ S) := by
  rw [colligationTensor_def, charFun_colligationProd _ _ S
      (det_one_sub_charFun_ne_zero (colligationTensorRightOne_mem_unitaryGroup β hg₁) hS)
      (det_one_sub_charFun_ne_zero (colligationOneTensorLeft_mem_unitaryGroup α hg₂) hS),
    charFun_colligationTensorRightOne, charFun_colligationOneTensorLeft,
    neretinTensor_one_mul_one_neretinTensor]

/-- The class of characteristic functions is closed under pointwise tensor products. -/
theorem thm_1_4 {m α β : ℕ}
    {F₁ : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    {F₂ : matrixBall m → Matrix (Fin β) (Fin β) ℂ}
    (hF₁ : F₁ ∈ charSet m α) (hF₂ : F₂ ∈ charSet m β) :
    (fun z : matrixBall m ↦ neretinTensor (F₁ z) (F₂ z)) ∈ charSet m (α * β) := by
  obtain ⟨i, g₁, h₁⟩ := mem_charSet_iff.mp hF₁
  obtain ⟨j, g₂, h₂⟩ := mem_charSet_iff.mp hF₂
  refine mem_charSet_iff.mpr ⟨i * β + α * j, ⟨colligationTensor g₁.1 g₂.1,
    colligationTensor_mem_unitaryGroup g₁.2 g₂.2⟩, fun z ↦ ?_⟩
  rw [h₁ z, h₂ z, charFun_colligationTensor g₁.2 g₂.2 z.2]

end PointwiseTensors

/-! ### 4. Compositions and Automorphism Invariance — Theorem 1.5 and Corollary 3.1 -/
section Compositions

/-- Colligation composition realizing $G \circ F$ via the isotropic star product
$g \circledast (1_j \otimes f)$ reindexed along `Fin ((j * i) * α) ≃ Fin (j * (i * α))`. -/
noncomputable def colligationComp {α β γ i j : ℕ}
    (g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ)
    (f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ) :
    Matrix (Fin γ ⊕ Fin ((j * i) * α)) (Fin γ ⊕ Fin ((j * i) * α)) ℂ :=
  let e : Fin γ ⊕ Fin ((j * i) * α) ≃ Fin γ ⊕ Fin (j * (i * α)) :=
    Equiv.sumCongr (Equiv.refl (Fin γ)) (finCongr (Nat.mul_assoc j i α))
  (isotropicStar g (kreinShmulyanLeftTensor j f)).submatrix e e

/-- Definitional unfolding of `colligationComp`. -/
lemma colligationComp_def {α β γ i j : ℕ}
    (g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ)
    (f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ) :
    colligationComp g f =
      (isotropicStar g (kreinShmulyanLeftTensor j f)).submatrix
        (Equiv.sumCongr (Equiv.refl (Fin γ)) (finCongr (Nat.mul_assoc j i α)))
        (Equiv.sumCongr (Equiv.refl (Fin γ)) (finCongr (Nat.mul_assoc j i α))) := by rfl

/-- When `det (1 - g.toBlocks₂₂ * (1_j ⊗ f.toBlocks₁₁)) ≠ 0`, `colligationComp g f` is unitary. -/
theorem colligationComp_mem_unitaryGroup {α β γ i j : ℕ}
    {g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ}
    {f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin γ ⊕ Fin (j * β)) ℂ)
    (hf : f ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (i * α)) ℂ)
    (hcond1 : (1 - g.toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f.toBlocks₁₁).det ≠ 0) :
    colligationComp g f ∈ Matrix.unitaryGroup (Fin γ ⊕ Fin ((j * i) * α)) ℂ := by
  have hdet' : (1 - (kreinShmulyanLeftTensor j f).toBlocks₁₁ * g.toBlocks₂₂).det ≠ 0 := by
    rw [det_one_sub_mul_comm, kreinShmulyanLeftTensor_def, toBlocks_fromBlocks₁₁,
      neretinOneTensorLeft_eq_neretinTensor]
    exact hcond1
  exact submatrix_equiv_mem_unitary.mpr
    (isotropicStar_mem_unitaryGroup hg (kreinShmulyanLeftTensor_mem_unitaryGroup j hf) hdet')

/-- When `det (1 - g.toBlocks₂₂ * (1_j ⊗ f.toBlocks₁₁)) ≠ 0`, the composition denominator is
nonvanishing on all of `matrixBall α`. -/
theorem det_one_sub_charFun_comp_ne_zero {α β γ i j : ℕ}
    {g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ}
    {f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin γ ⊕ Fin (j * β)) ℂ)
    (hf : f ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (i * α)) ℂ)
    (hcond1 : (1 - g.toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f.toBlocks₁₁).det ≠ 0)
    {S : Matrix (Fin α) (Fin α) ℂ} (hS : S ∈ matrixBall α) :
    (1 - g.toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) (charFun f S)).det ≠ 0 := by
  have hdet' : (1 - (kreinShmulyanLeftTensor j f).toBlocks₁₁ * g.toBlocks₂₂).det ≠ 0 := by
    rw [det_one_sub_mul_comm, kreinShmulyanLeftTensor_def, toBlocks_fromBlocks₁₁,
      neretinOneTensorLeft_eq_neretinTensor]
    exact hcond1
  have hu : ‖neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ)
      (neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S)‖ < 1 :=
    (l2_opNorm_one_neretinTensor_le _).trans_lt (l2_opNorm_one_neretinTensor_lt_one hS)
  have hres := det_one_sub_toBlocks₂₂_mul_kreinShmulyan_ne_zero hg
    (kreinShmulyanLeftTensor_mem_unitaryGroup j hf) hdet' hu
  rwa [kreinShmulyan_kreinShmulyanLeftTensor, ← charFun_def] at hres

/-- When `det (1 - g.toBlocks₂₂ * (1_j ⊗ f.toBlocks₁₁)) ≠ 0`,
`charFun g (charFun f S) = charFun (colligationComp g f) S` for every `S ∈ matrixBall α`. -/
theorem charFun_colligationComp {α β γ i j : ℕ}
    {g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ}
    {f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin γ ⊕ Fin (j * β)) ℂ)
    (hf : f ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (i * α)) ℂ)
    (hcond1 : (1 - g.toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f.toBlocks₁₁).det ≠ 0)
    {S : Matrix (Fin α) (Fin α) ℂ} (hS : S ∈ matrixBall α) :
    charFun g (charFun f S) = charFun (colligationComp g f) S := by
  have hdet' : (1 - (kreinShmulyanLeftTensor j f).toBlocks₁₁ * g.toBlocks₂₂).det ≠ 0 := by
    rw [det_one_sub_mul_comm, kreinShmulyanLeftTensor_def, toBlocks_fromBlocks₁₁,
      neretinOneTensorLeft_eq_neretinTensor]
    exact hcond1
  have hu : ‖neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ)
      (neretinTensor (1 : Matrix (Fin i) (Fin i) ℂ) S)‖ < 1 :=
    (l2_opNorm_one_neretinTensor_le _).trans_lt (l2_opNorm_one_neretinTensor_lt_one hS)
  rw [charFun_def g, charFun_def f, ← kreinShmulyan_kreinShmulyanLeftTensor,
    kreinShmulyan_kreinShmulyan hg (kreinShmulyanLeftTensor_mem_unitaryGroup j hf) hdet' hu,
    charFun_def (colligationComp g f), colligationComp_def, neretinTensor_one_mul_assoc,
    kreinShmulyan_submatrix_inr]

/-- If `g ∈ U(γ + j β)` and `f ∈ U(β + i α)` satisfy
`det (1 - g.toBlocks₂₂ * (1_j ⊗ f.toBlocks₁₁)) ≠ 0`, then the composition denominator is
nonvanishing on `matrixBall α` and `charFun g ∘ charFun f ∈ charSet α γ`. -/
theorem thm_1_5_cond1 {α β γ i j : ℕ}
    {g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ}
    {f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin γ ⊕ Fin (j * β)) ℂ)
    (hf : f ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (i * α)) ℂ)
    (hcond1 : (1 - g.toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f.toBlocks₁₁).det ≠ 0) :
    (∀ S : matrixBall α,
      (1 - g.toBlocks₂₂ *
        neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) (charFun f S.1)).det ≠ 0) ∧
      (fun S : matrixBall α ↦ charFun g (charFun f S.1)) ∈ charSet α γ :=
  ⟨fun S ↦ det_one_sub_charFun_comp_ne_zero hg hf hcond1 S.2,
    mem_charSet_iff.mpr ⟨j * i, ⟨colligationComp g f,
      colligationComp_mem_unitaryGroup hg hf hcond1⟩,
      fun S ↦ charFun_colligationComp hg hf hcond1 S.2⟩⟩

/-- The composition condition `det (1 - g.toBlocks₂₂ * (1_j ⊗ f.toBlocks₁₁)) ≠ 0` holds whenever
`‖g.toBlocks₂₂‖ < 1` or `‖f.toBlocks₁₁‖ < 1`. -/
theorem cond1_of_norm_lt_one {α β γ i j : ℕ}
    {g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ}
    {f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin γ ⊕ Fin (j * β)) ℂ)
    (hf : f ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (i * α)) ℂ)
    (hnorm : ‖g.toBlocks₂₂‖ < 1 ∨ ‖f.toBlocks₁₁‖ < 1) :
    (1 - g.toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f.toBlocks₁₁).det ≠ 0 := by
  have hd : ‖g.toBlocks₂₂‖ ≤ 1 := norm_toBlocks₂₂_le_one hg
  have hp : ‖neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f.toBlocks₁₁‖ ≤ ‖f.toBlocks₁₁‖ :=
    l2_opNorm_one_neretinTensor_le f.toBlocks₁₁
  have hp1 : ‖f.toBlocks₁₁‖ ≤ 1 := norm_toBlocks₁₁_le_one hf
  have hprod : ‖g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f.toBlocks₁₁‖ < 1 := by
    refine (l2_opNorm_mul _ _).trans_lt ?_
    rcases hnorm with hd_lt | hp_lt
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hp.trans hp1)).trans_lt hd_lt
    · exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans_lt (hp.trans_lt hp_lt)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hprod)).ne_zero

/-- Post-composition of `F ∈ charSet m α` with a linear fractional automorphism `linFrac h`
(`h ∈ pseudoUnitarySet α`) lies in `charSet m α`. -/
theorem cor_3_1_a {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ charSet m α) {h : Matrix (Fin α ⊕ Fin α) (Fin α ⊕ Fin α) ℂ}
    (hh : h ∈ pseudoUnitarySet α) :
    (fun z : matrixBall m ↦ linFrac h (F z)) ∈ charSet m α := by
  obtain ⟨i, f, hf⟩ := mem_charSet_iff.mp hF
  let g := liftKreinShmulyanToColligation (potapovGinzburg h)
  have hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (1 * α)) ℂ :=
    liftKreinShmulyanToColligation_mem_unitaryGroup (potapovGinzburg_mem_unitaryGroup hh)
  have hg22 : ‖g.toBlocks₂₂‖ < 1 := by
    have hsub : g.toBlocks₂₂ = (potapovGinzburg h).toBlocks₂₂.submatrix
        (finCongr (Nat.one_mul α)) (finCongr (Nat.one_mul α)) := by
      ext r s; change (liftKreinShmulyanToColligation (potapovGinzburg h)) _ _ = _
      rw [liftKreinShmulyanToColligation_def]; rfl
    rw [hsub, l2_opNorm_submatrix_equiv]
    exact norm_toBlocks₂₂_potapovGinzburg_lt_one hh
  have hcond1 := cond1_of_norm_lt_one hg f.2 (Or.inl hg22)
  have hcomp := (thm_1_5_cond1 hg f.2 hcond1).2
  convert hcomp using 1
  ext z r s
  rw [hf z, charFun_liftKreinShmulyanToColligation,
    kreinShmulyan_potapovGinzburg hh (charFun_mem_closedMatrixBall f.2 z.2)]

/-- Pre-composition of `F ∈ charSet m α` with a linear fractional automorphism `linFrac h'`
(`h' ∈ pseudoUnitarySet m`) lies in `charSet m α`. -/
theorem cor_3_1_b {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ charSet m α) {h' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ}
    (hh' : h' ∈ pseudoUnitarySet m) :
    (fun z : matrixBall m ↦ F ⟨linFrac h' z.1, linFrac_mem_matrixBall hh' z.2⟩) ∈ charSet m α := by
  obtain ⟨j, g, hg⟩ := mem_charSet_iff.mp hF
  let f := liftKreinShmulyanToColligation (potapovGinzburg h')
  have hf : f ∈ Matrix.unitaryGroup (Fin m ⊕ Fin (1 * m)) ℂ :=
    liftKreinShmulyanToColligation_mem_unitaryGroup (potapovGinzburg_mem_unitaryGroup hh')
  have hf11 : ‖f.toBlocks₁₁‖ < 1 := by
    have hsub : f.toBlocks₁₁ = (potapovGinzburg h').toBlocks₁₁ := by
      ext r s; change (liftKreinShmulyanToColligation (potapovGinzburg h')) _ _ = _
      rw [liftKreinShmulyanToColligation_def]; rfl
    rw [hsub]
    exact norm_toBlocks₁₁_potapovGinzburg_lt_one hh'
  have hcond1 := cond1_of_norm_lt_one g.2 hf (Or.inr hf11)
  have hcomp := (thm_1_5_cond1 g.2 hf hcond1).2
  convert hcomp using 1
  ext z r s
  rw [hg ⟨linFrac h' z.1, linFrac_mem_matrixBall hh' z.2⟩, charFun_liftKreinShmulyanToColligation,
    kreinShmulyan_potapovGinzburg hh' (matrixBall_subset_closedMatrixBall m z.2)]

/-- Conjugation of `F ∈ charSet m α` by a constant unitary matrix `U ∈ U(α)` remains in
`charSet m α`. -/
theorem unitary_conj_mem_charSet {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ charSet m α) {U : Matrix (Fin α) (Fin α) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin α) ℂ) :
    (fun z : matrixBall m ↦ U * F z * Uᴴ) ∈ charSet m α :=
  thm_1_3 (thm_1_3 (const_unitary_mem_charSet hU) hF)
    (const_unitary_mem_charSet (Unitary.star_mem hU))

/-- If `g ∈ U(γ + j β)` and `f ∈ U(β + i α)` satisfy
`det (1 - g.toBlocks₂₂ * (1_j ⊗ charFun f S₀)) ≠ 0` for some `S₀ ∈ matrixBall α`, then the
determinant is nonzero on all of `matrixBall α` and `charFun g ∘ charFun f ∈ charSet α γ`. -/
theorem thm_1_5_cond2 {α β γ i j : ℕ}
    {g : Matrix (Fin γ ⊕ Fin (j * β)) (Fin γ ⊕ Fin (j * β)) ℂ}
    {f : Matrix (Fin β ⊕ Fin (i * α)) (Fin β ⊕ Fin (i * α)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin γ ⊕ Fin (j * β)) ℂ)
    (hf : f ∈ Matrix.unitaryGroup (Fin β ⊕ Fin (i * α)) ℂ)
    (hcond2 : ∃ S₀ : matrixBall α,
      (1 - g.toBlocks₂₂ *
        neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) (charFun f S₀.1)).det ≠ 0) :
    (∀ S : matrixBall α,
      (1 - g.toBlocks₂₂ *
        neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) (charFun f S.1)).det ≠ 0) ∧
      (fun S : matrixBall α ↦ charFun g (charFun f S.1)) ∈ charSet α γ := by
  obtain ⟨S₀, hS₀⟩ := hcond2
  obtain ⟨h, hh, hh0⟩ := exists_mem_pseudoUnitarySet_linFrac_zero_eq S₀.2
  let φ := liftKreinShmulyanToColligation (potapovGinzburg h)
  have hφ : φ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (1 * α)) ℂ :=
    liftKreinShmulyanToColligation_mem_unitaryGroup (potapovGinzburg_mem_unitaryGroup hh)
  have hφ11 : ‖φ.toBlocks₁₁‖ < 1 := by
    have hsub : φ.toBlocks₁₁ = (potapovGinzburg h).toBlocks₁₁ := by
      ext r s; change (liftKreinShmulyanToColligation (potapovGinzburg h)) _ _ = _
      rw [liftKreinShmulyanToColligation_def]; rfl
    rw [hsub]
    exact norm_toBlocks₁₁_potapovGinzburg_lt_one hh
  have hfφ_cond := cond1_of_norm_lt_one hf hφ (Or.inr hφ11)
  let f' := colligationComp f φ
  have hf' : f' ∈ Matrix.unitaryGroup (Fin β ⊕ Fin ((i * 1) * α)) ℂ :=
    colligationComp_mem_unitaryGroup hf hφ hfφ_cond
  have hf'_char : ∀ w : matrixBall α, charFun f' w.1 = charFun f (linFrac h w.1) := fun w ↦ by
    rw [← charFun_colligationComp hf hφ hfφ_cond w.2, charFun_liftKreinShmulyanToColligation,
      kreinShmulyan_potapovGinzburg hh (matrixBall_subset_closedMatrixBall α w.2)]
  have hf'11 : f'.toBlocks₁₁ = charFun f S₀.1 := by
    have h0 := hf'_char ⟨0, zero_mem_matrixBall α⟩
    rwa [charFun_zero, hh0] at h0
  have hcond1' : (1 - g.toBlocks₂₂ *
      neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) f'.toBlocks₁₁).det ≠ 0 := by
    rwa [hf'11]
  obtain ⟨hdet_all, hcomp_char⟩ := thm_1_5_cond1 hg hf' hcond1'
  have hcomp_linFrac :
      (fun w : matrixBall α ↦ charFun g (charFun f (linFrac h w.1))) ∈ charSet α γ := by
    convert hcomp_char using 1
    funext w
    rw [hf'_char w]
  refine ⟨fun S ↦ ?_, ?_⟩
  · let w : matrixBall α :=
      ⟨linFrac h⁻¹ S.1, linFrac_mem_matrixBall (inv_mem_pseudoUnitarySet hh) S.2⟩
    have hw := hdet_all w
    rw [hf'_char w, show linFrac h w.1 = S.1 from
      linFrac_apply_inv hh (matrixBall_subset_closedMatrixBall α S.2)] at hw
    exact hw
  · have hback := cor_3_1_b hcomp_linFrac (inv_mem_pseudoUnitarySet hh)
    convert hback using 1
    funext S
    rw [linFrac_apply_inv hh (matrixBall_subset_closedMatrixBall α S.2)]

end Compositions

end Papers.arxiv_2109_09168
