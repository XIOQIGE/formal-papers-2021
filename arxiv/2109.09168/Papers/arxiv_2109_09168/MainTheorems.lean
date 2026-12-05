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

public import Papers.arxiv_2109_09168.BoundaryRestrictions
public import Papers.arxiv_2109_09168.CharacteristicOperations
public import Papers.arxiv_2109_09168.TensorPowerSplitting

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Splitting Direct Summands, Polynomial Representations, and Boundary Restrictions

This module formalizes Subsections 3.5, 3.6, and 3.7 (together with Theorem 1.2(b), Theorem 1.6,
Corollary 1.7, and Theorem 1.9(a, b)) of Yury A. Neretin, *Inner functions of matrix argument and
conjugacy classes in unitary groups* (`arXiv:2109.09168v1`), plus a joint intended-domain
non-vacuity witness, all proved under standard Lean axioms.

## Main declarations

* `splitSummandUnitary`, `splitSummandUnitary_mem_unitaryGroup`,
  `kreinShmulyan_splitSummandUnitary`, `thm_1_2_b_left`, `thm_1_2_b`: splitting direct summands
  from characteristic functions.
* `isPolyUnitaryMatrixMap_comp_mem_innSet`, `iteratedKroneckerMat_comp_mem_charSet`,
  `thm_1_6_char`, `thm_1_6_inn`, `detMatrixRep`, `cor_1_7_char`, `cor_1_7_inn`: compositions of
  characteristic and rational inner functions with polynomial unitary representations and the
  determinant.
* `thm_1_9_a`, `canonicalBoundaryEmbedUnitary`, `canonicalBoundaryEmbed_mem_charSet`,
  `thm_1_9_b`: boundary-component factorization and boundary restriction of characteristic
  functions.
* `nonvacuityWitnessColligation`, `intended_domain_nonvacuity`: concrete non-constant,
  non-diagonal colligation on `matrixBall 2` jointly witnessing the main closure, representation,
  and boundary-restriction theorems.

## Source correspondence

* Theorem 1.2(b) and Subsection 3.5:
  `splitSummandUnitary`, `kreinShmulyan_splitSummandUnitary`, `thm_1_2_b_left`, `thm_1_2_b`.
* Theorem 1.6, Corollary 1.7, and Subsection 3.6: `isPolyUnitaryMatrixMap_comp_mem_innSet`,
  `iteratedKroneckerMat_comp_mem_charSet`, `thm_1_6_char`, `thm_1_6_inn`, `detMatrixRep`,
  `cor_1_7_char`, `cor_1_7_inn`.
* Theorem 1.9(a, b) and Subsection 3.7:
  `thm_1_9_a`, `canonicalBoundaryEmbedUnitary`, `canonicalBoundaryEmbed_mem_charSet`, `thm_1_9_b`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09168

open Matrix MvPolynomial Set TauCeti TauCeti.Matrix.GeneralLinearGroup
open scoped InnerProductSpace Kronecker Matrix.Norms.L2Operator

/-! ### Private Matrix and Reindexing Helpers -/
section Helpers

private lemma inv_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hdet : (M.submatrix e e).det = M.det := det_submatrix_equiv_self e M
  by_cases hM : M.det = 0
  · rw [inv_def, inv_def, hdet.trans hM, hM, Ring.inverse_zero, zero_smul, zero_smul]
    ext i j; rfl
  · refine inv_eq_right_inv ?_
    rw [← submatrix_mul _ _ _ _ _ e.bijective, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      submatrix_one_equiv]

private lemma fromBlocks_diag_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := by
  refine inv_eq_right_inv ?_
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), fromBlocks_one]

private lemma neretinTensor_one_left_eq_submatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) :
    neretinTensor (1 : Matrix (Fin 1) (Fin 1) ℂ) S =
      S.submatrix (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul n)) := by
  let e := finCongr (Nat.one_mul n)
  have heq : ∀ i : Fin (1 * n), ((neretinProdEquiv 1 n).symm i).1 = e i := fun i ↦ by
    have h1 : neretinProdEquiv 1 n (e i, 0) = i := by
      ext; simp [neretinProdEquiv_def, finProdFinEquiv, e]
    have h2 := congrArg (neretinProdEquiv 1 n).symm h1
    rw [Equiv.symm_apply_apply] at h2
    exact (congrArg Prod.fst h2).symm
  ext r s
  simp only [neretinTensor_apply, Matrix.submatrix_apply, heq]
  have h2 : ((neretinProdEquiv 1 n).symm r).2 = ((neretinProdEquiv 1 n).symm s).2 :=
    Subsingleton.elim _ _
  simp only [Matrix.one_apply, h2, ↓reduceIte, mul_one, e]

private lemma submatrix_equiv_mem_charSet {m n n' : ℕ} (e : Fin n' ≃ Fin n)
    {F : matrixBall m → Matrix (Fin n) (Fin n) ℂ} (hF : F ∈ charSet m n) :
    (fun z : matrixBall m ↦ (F z).submatrix e e) ∈ charSet m n' := by
  have hnn : n' = n := Fin.equiv_iff_eq.mp ⟨e⟩
  subst hnn
  let P : Matrix (Fin n') (Fin n') ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hP : P ∈ Matrix.unitaryGroup (Fin n') ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [P, Matrix.mul_apply, conjTranspose_apply]
    · simp [P, Matrix.mul_apply, conjTranspose_apply, hij, eq_comm]
  have hconj : ∀ A : Matrix (Fin n') (Fin n') ℂ, A.submatrix e e = P * A * Pᴴ := fun A ↦ by
    ext i j; simp [P, Matrix.mul_apply, conjTranspose_apply]
  simpa only [hconj] using unitary_conj_mem_charSet hF hP

end Helpers

/-! ### 1. Splitting off Direct Summands (Theorem 1.2(b), Subsection 3.5) -/
section SplitSummands

/-- Unitary block matrix `[[0, 1_α, 0], [1_α, 0, 0], [0, 0, lam • 1_β]]` used to split off the
upper-left `α × α` direct summand via the Krein–Shmul'yan map. -/
def splitSummandUnitary (α β : ℕ) (lam : ℂ) :
    Matrix (Fin α ⊕ Fin (α + β)) (Fin α ⊕ Fin (α + β)) ℂ :=
  let e : Fin α ⊕ Fin (α + β) ≃ Fin α ⊕ (Fin α ⊕ Fin β) :=
    Equiv.sumCongr (Equiv.refl (Fin α)) finSumFinEquiv.symm
  let b12 : Matrix (Fin α) (Fin α ⊕ Fin β) ℂ :=
    Matrix.of fun i c ↦ Sum.elim (fun j ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) c
  let b21 : Matrix (Fin α ⊕ Fin β) (Fin α) ℂ :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) r
  (Matrix.fromBlocks (0 : Matrix (Fin α) (Fin α) ℂ) b12 b21
    (Matrix.fromBlocks (0 : Matrix (Fin α) (Fin α) ℂ) 0 0
      (lam • (1 : Matrix (Fin β) (Fin β) ℂ)))).submatrix e e

/-- Definitional unfolding of `splitSummandUnitary`. -/
lemma splitSummandUnitary_def (α β : ℕ) (lam : ℂ) :
    splitSummandUnitary α β lam =
      (Matrix.fromBlocks (0 : Matrix (Fin α) (Fin α) ℂ)
        (Matrix.of fun i c ↦ Sum.elim (fun j ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) c)
        (Matrix.of fun r j ↦ Sum.elim (fun i ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) r)
        (Matrix.fromBlocks (0 : Matrix (Fin α) (Fin α) ℂ) 0 0
          (lam • (1 : Matrix (Fin β) (Fin β) ℂ)))).submatrix
        (Equiv.sumCongr (Equiv.refl (Fin α)) finSumFinEquiv.symm)
        (Equiv.sumCongr (Equiv.refl (Fin α)) finSumFinEquiv.symm) := by rfl

/-- When `‖lam‖ = 1`, `splitSummandUnitary α β lam` is unitary. -/
theorem splitSummandUnitary_mem_unitaryGroup (α β : ℕ) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    splitSummandUnitary α β lam ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (α + β)) ℂ := by
  rw [splitSummandUnitary_def]
  refine submatrix_equiv_mem_unitary.mpr ?_
  have hstar : starRingEnd ℂ lam * lam = 1 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, hlam, one_pow, Complex.ofReal_one]
  set b12 : Matrix (Fin α) (Fin α ⊕ Fin β) ℂ :=
    Matrix.of fun i c ↦ Sum.elim (fun j ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) c
  set b21 : Matrix (Fin α ⊕ Fin β) (Fin α) ℂ :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) r
  set M := Matrix.fromBlocks (0 : Matrix (Fin α) (Fin α) ℂ) b12 b21
    (Matrix.fromBlocks (0 : Matrix (Fin α) (Fin α) ℂ) 0 0 (lam • (1 : Matrix (Fin β) (Fin β) ℂ)))
  have hmul : Mᴴ * M = 1 := by
    ext (i | (i | i)) (j | (j | j)) <;>
      simp [M, b12, b21, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, eq_comm]
    by_cases hij : i = j
    · simp [hij, hstar]
    · simp [hij]
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨hmul, mul_eq_one_comm.mp hmul⟩

/-- The Krein–Shmul'yan map of `splitSummandUnitary α β lam` applied to a direct sum `A ⊕ B` has
invertible denominator and recovers `A` whenever `(1 - lam • B).det ≠ 0`. -/
theorem kreinShmulyan_splitSummandUnitary {α β : ℕ} (lam : ℂ)
    (A : Matrix (Fin α) (Fin α) ℂ) (B : Matrix (Fin β) (Fin β) ℂ)
    (hB : (1 - lam • B).det ≠ 0) :
    (1 - (splitSummandUnitary α β lam).toBlocks₂₂ * matDirectSum A B).det ≠ 0 ∧
      kreinShmulyan (splitSummandUnitary α β lam) (matDirectSum A B) = A := by
  let e₂ : Fin (α + β) ≃ Fin α ⊕ Fin β := finSumFinEquiv.symm
  let b12 : Matrix (Fin α) (Fin α ⊕ Fin β) ℂ :=
    Matrix.of fun i c ↦ Sum.elim (fun j ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) c
  let b21 : Matrix (Fin α ⊕ Fin β) (Fin α) ℂ :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ (1 : Matrix (Fin α) (Fin α) ℂ) i j) (fun _ ↦ 0) r
  have hb11 : (splitSummandUnitary α β lam).toBlocks₁₁ = 0 := by ext i j; rfl
  have hb12 : (splitSummandUnitary α β lam).toBlocks₁₂ = b12.submatrix id e₂ := by ext i j; rfl
  have hb21 : (splitSummandUnitary α β lam).toBlocks₂₁ = b21.submatrix e₂ id := by ext i j; rfl
  have hb22 : (splitSummandUnitary α β lam).toBlocks₂₂ =
      (Matrix.fromBlocks (0 : Matrix (Fin α) (Fin α) ℂ) 0 0
        (lam • (1 : Matrix (Fin β) (Fin β) ℂ))).submatrix e₂ e₂ := by ext i j; rfl
  have hdenom : (1 : Matrix (Fin (α + β)) (Fin (α + β)) ℂ) -
      (splitSummandUnitary α β lam).toBlocks₂₂ * matDirectSum A B =
      (Matrix.fromBlocks (1 : Matrix (Fin α) (Fin α) ℂ) 0 0 (1 - lam • B)).submatrix e₂ e₂ := by
    rw [hb22, matDirectSum_def, ← submatrix_mul _ _ _ _ _ e₂.bijective, ← submatrix_one_equiv e₂,
      ← fromBlocks_one, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_mul_assoc, Matrix.one_mul]
    ext r s
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    rcases e₂ r with a | b <;> rcases e₂ s with c | d <;> simp
  have hdet : (1 - (splitSummandUnitary α β lam).toBlocks₂₂ * matDirectSum A B).det ≠ 0 := by
    rw [hdenom, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul]
    exact hB
  refine ⟨hdet, ?_⟩
  rw [kreinShmulyan_def, hdenom, hb11, hb12, hb21, zero_add, matDirectSum_def,
    inv_submatrix_equiv e₂, fromBlocks_diag_inv (by simp) hB,
    ← submatrix_mul _ _ _ _ _ e₂.bijective, ← submatrix_mul _ _ _ _ _ e₂.bijective,
    ← submatrix_mul _ _ _ _ _ e₂.bijective, submatrix_id_id]
  ext i j
  simp [b12, b21, Matrix.mul_apply, Matrix.one_apply]

private lemma thm_1_2_b_left_of_det_ne_zero {m α β : ℕ}
    {F₁ : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    {F₂ : matrixBall m → Matrix (Fin β) (Fin β) ℂ}
    (hF : (fun z : matrixBall m ↦ matDirectSum (F₁ z) (F₂ z)) ∈ charSet m (α + β))
    {lam : ℂ} (hlam : ‖lam‖ = 1)
    (hdet : ∀ z : matrixBall m, (1 - lam • F₂ z).det ≠ 0) :
    F₁ ∈ charSet m α := by
  obtain ⟨i, f, hf⟩ := mem_charSet_iff.mp hF
  let ζ := splitSummandUnitary α β lam
  let g := liftKreinShmulyanToColligation ζ
  have hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (1 * (α + β))) ℂ :=
    liftKreinShmulyanToColligation_mem_unitaryGroup (splitSummandUnitary_mem_unitaryGroup α β hlam)
  let z₀ : matrixBall m := ⟨0, zero_mem_matrixBall m⟩
  have hcond2 : ∃ S₀ : matrixBall m,
      (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (charFun f.1 S₀.1)).det ≠ 0 := by
    refine ⟨z₀, ?_⟩
    let e := finCongr (Nat.one_mul (α + β))
    have hb22 : g.toBlocks₂₂ = ζ.toBlocks₂₂.submatrix e e := by
      ext r s; change (liftKreinShmulyanToColligation ζ) _ _ = _
      rw [liftKreinShmulyanToColligation_def]; rfl
    rw [← hf z₀, hb22, neretinTensor_one_left_eq_submatrix, ← submatrix_mul _ _ _ _ _ e.bijective,
      ← submatrix_one_equiv e]
    have hsub : (1 : Matrix (Fin (α + β)) (Fin (α + β)) ℂ).submatrix e e -
        (ζ.toBlocks₂₂ * matDirectSum (F₁ z₀) (F₂ z₀)).submatrix e e =
        (1 - ζ.toBlocks₂₂ * matDirectSum (F₁ z₀) (F₂ z₀)).submatrix e e := by ext r s; rfl
    rw [hsub, det_submatrix_equiv_self]
    exact (kreinShmulyan_splitSummandUnitary lam (F₁ z₀) (F₂ z₀) (hdet z₀)).1
  have hcomp := (thm_1_5_cond2 hg f.2 hcond2).2
  convert hcomp using 1
  funext z
  rw [← hf z, charFun_liftKreinShmulyanToColligation,
    (kreinShmulyan_splitSummandUnitary lam (F₁ z) (F₂ z) (hdet z)).2]

/-- If a direct sum `F₁ ⊕ F₂` is a characteristic function and `F₂` is a rational inner map, then
the left summand `F₁` is a characteristic function. -/
theorem thm_1_2_b_left {m α β : ℕ}
    {F₁ : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    {F₂ : matrixBall m → Matrix (Fin β) (Fin β) ℂ}
    (hF : (fun z : matrixBall m ↦ matDirectSum (F₁ z) (F₂ z)) ∈ charSet m (α + β))
    (hF₂ : F₂ ∈ innSet m β) :
    F₁ ∈ charSet m α := by
  by_cases h₂ : F₂ ∈ innCircSet m β
  · refine thm_1_2_b_left_of_det_ne_zero hF (by simp : ‖(1 : ℂ)‖ = 1) fun z ↦ ?_
    rw [one_smul]
    exact det_one_sub_ne_zero_of_norm_lt_one
      (mem_matrixBall_iff.mp ((mem_innCircSet_iff.mp h₂).2 z))
  · obtain ⟨W, ⟨hW, _, _, hred_all⟩, _⟩ := prop_1_8_a hF₂ h₂
    obtain ⟨U₁, hU₁, U₂, hU₂, hg₀, -, hred, -⟩ :=
      exists_unitary_fromBlocks_reduce_boundaryComponent hW
    set k := Module.finrank ℂ W
    have hk : k ≤ β := finrank_le_of_isIsotropicSubspace hW
    obtain ⟨hEq, hR_circ⟩ := hred_all (Matrix.fromBlocks U₁ 0 0 U₂) hg₀ hk hred
    let R : matrixBall m → Matrix (Fin (β - k)) (Fin (β - k)) ℂ :=
      fun z ↦ canonicalBoundaryProj β k hk (linFrac (Matrix.fromBlocks U₁ 0 0 U₂) (F₂ z))
    let F₂' : matrixBall m → Matrix (Fin β) (Fin β) ℂ :=
      fun z ↦ canonicalBoundaryEmbed β k hk (R z)
    have hU₁_inv : U₁⁻¹ = U₁ᴴ := by
      refine inv_eq_left_inv ?_
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem hU₁
    have hlin : ∀ z : matrixBall m, U₁ᴴ * F₂ z * U₂ = F₂' z := fun z ↦ by
      have hz := hEq z
      rw [linFrac_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, zero_add, hU₁_inv,
        ← Matrix.mul_assoc] at hz
      exact hz
    have hF' : (fun z : matrixBall m ↦ matDirectSum (F₁ z) (F₂' z)) ∈ charSet m (α + β) := by
      have hleft : matDirectSum (1 : Matrix (Fin α) (Fin α) ℂ) U₁ᴴ ∈
          Matrix.unitaryGroup (Fin (α + β)) ℂ :=
        matDirectSum_mem_unitaryGroup (one_mem _) (Unitary.star_mem hU₁)
      have hright : matDirectSum (1 : Matrix (Fin α) (Fin α) ℂ) U₂ ∈
          Matrix.unitaryGroup (Fin (α + β)) ℂ :=
        matDirectSum_mem_unitaryGroup (one_mem _) hU₂
      have hprod := thm_1_3 (thm_1_3 (const_unitary_mem_charSet hleft) hF)
        (const_unitary_mem_charSet hright)
      convert hprod using 1
      funext z
      rw [← matDirectSum_mul, ← matDirectSum_mul, Matrix.one_mul, Matrix.mul_one, hlin z]
    refine thm_1_2_b_left_of_det_ne_zero hF' (by simp : ‖(-1 : ℂ)‖ = 1) fun z ↦ ?_
    let e := boundaryBlockEquiv β k hk
    have hmat : (1 : Matrix (Fin β) (Fin β) ℂ) - (-1 : ℂ) • F₂' z =
        (Matrix.fromBlocks (1 - (-R z)) 0 0 ((2 : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))).submatrix
          e e := by
      simp only [F₂', canonicalBoundaryEmbed_def, neg_smul, one_smul, sub_neg_eq_add]
      rw [← submatrix_one_equiv e, ← fromBlocks_one]
      ext r s
      simp only [Matrix.add_apply, Matrix.submatrix_apply]
      rcases e r with a | b <;> rcases e s with c | d <;> simp [two_smul]
    rw [hmat, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one,
      Fintype.card_fin]
    have hR_lt : ‖-R z‖ < 1 := by
      rw [norm_neg]
      exact mem_matrixBall_iff.mp ((mem_innCircSet_iff.mp hR_circ).2 z)
    exact mul_ne_zero (det_one_sub_ne_zero_of_norm_lt_one hR_lt) (pow_ne_zero k (by norm_num))

/-- **Theorem 1.2(b)** (Subsect. 3.5): if a characteristic function decomposes as a direct sum
`F₁ ⊕ F₂` of rational inner maps `F₁ ∈ innSet m α` and `F₂ ∈ innSet m β`, then both summands
`F₁ ∈ charSet m α` and `F₂ ∈ charSet m β` are characteristic functions. -/
theorem thm_1_2_b {m α β : ℕ}
    {F₁ : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    {F₂ : matrixBall m → Matrix (Fin β) (Fin β) ℂ}
    (hF : (fun z : matrixBall m ↦ matDirectSum (F₁ z) (F₂ z)) ∈ charSet m (α + β))
    (hF₁ : F₁ ∈ innSet m α) (hF₂ : F₂ ∈ innSet m β) :
    F₁ ∈ charSet m α ∧ F₂ ∈ charSet m β := by
  refine ⟨thm_1_2_b_left hF hF₂, ?_⟩
  let e : Fin (β + α) ≃ Fin (α + β) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin β) (Fin α)).trans finSumFinEquiv)
  have hswap : (fun z : matrixBall m ↦ matDirectSum (F₂ z) (F₁ z)) ∈ charSet m (β + α) := by
    have hsub := submatrix_equiv_mem_charSet e hF
    convert hsub using 1
    funext z
    ext r s
    simp only [matDirectSum_def, Matrix.submatrix_apply, e, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    rcases finSumFinEquiv.symm r with b | a <;> rcases finSumFinEquiv.symm s with b' | a' <;> rfl
  exact thm_1_2_b_left hswap hF₁

end SplitSummands

/-! ### 2. Polynomial Representations and Determinant (Theorem 1.6 & Corollary 1.7, Subsect. 3.6) -/
section PolynomialRepresentations

private lemma eval_clearDenom {m α : ℕ}
    (P : Fin α → Fin α → MvPolynomial (Fin m × Fin m) ℂ)
    (Q : MvPolynomial (Fin m × Fin m) ℂ)
    (D : ℕ) (r : MvPolynomial (Fin α × Fin α) ℂ) (hr : r.totalDegree ≤ D)
    (w : Matrix (Fin m) (Fin m) ℂ) (hq : mvEvalMat w Q ≠ 0) :
    let clear : MvPolynomial (Fin m × Fin m) ℂ :=
      ∑ s ∈ r.support, MvPolynomial.C (r.coeff s) *
        (∏ ab ∈ s.support, (P ab.1 ab.2) ^ (s ab)) * Q ^ (D - s.degree)
    let W : Matrix (Fin α) (Fin α) ℂ :=
      Matrix.of fun a b ↦ mvEvalMat w (P a b) / mvEvalMat w Q
    mvEvalMat w clear = MvPolynomial.eval (fun ab ↦ W ab.1 ab.2) r * (mvEvalMat w Q) ^ D := by
  intro clear W
  dsimp only [clear]
  conv_rhs => rw [MvPolynomial.eval_eq']
  rw [mvEvalMat_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s.degree ≤ D := (MvPolynomial.le_totalDegree hs).trans hr
  simp only [map_mul, map_prod, map_pow, MvPolynomial.eval_C]
  have hprod : (∏ ab ∈ s.support, MvPolynomial.eval (fun ij ↦ w ij.1 ij.2) (P ab.1 ab.2) ^ s ab) =
      (∏ ab ∈ s.support, W ab.1 ab.2 ^ s ab) * (mvEvalMat w Q) ^ s.degree := by
    have hterm : ∀ ab ∈ s.support,
        MvPolynomial.eval (fun ij ↦ w ij.1 ij.2) (P ab.1 ab.2) ^ s ab =
          W ab.1 ab.2 ^ s ab * (mvEvalMat w Q) ^ s ab := fun ab _ ↦ by
      rw [← mul_pow]
      congr 1
      simp only [W, Matrix.of_apply, mvEvalMat_def]
      exact (div_mul_cancel₀ _ (by rwa [← mvEvalMat_def])).symm
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, ← mvEvalMat_def]
  calc r.coeff s * ((∏ ab ∈ s.support, W ab.1 ab.2 ^ s ab) * mvEvalMat w Q ^ s.degree) *
        mvEvalMat w Q ^ (D - s.degree)
      = r.coeff s * (∏ ab ∈ s.support, W ab.1 ab.2 ^ s ab) *
          (mvEvalMat w Q ^ s.degree * mvEvalMat w Q ^ (D - s.degree)) := by ring
    _ = r.coeff s * (∏ ab ∈ s.support, W ab.1 ab.2 ^ s ab) * mvEvalMat w Q ^ D := by
        rw [← pow_add, Nat.add_sub_of_le hs_le]
    _ = r.coeff s * (∏ ab, W ab.1 ab.2 ^ s ab) * mvEvalMat w Q ^ D := by
        congr 2
        exact Finset.prod_subset (Finset.subset_univ _) fun ab _ hab ↦ by
          simp [Finsupp.notMem_support_iff.mp hab]

/-- Composing a polynomial unitary contraction map with a rational inner map yields a rational
inner map. -/
theorem isPolyUnitaryMatrixMap_comp_mem_innSet {m α n : ℕ}
    {M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ}
    {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hM : IsPolyUnitaryMatrixMap M) (hF : F ∈ innSet m α) :
    (fun z : matrixBall m ↦ M (F z)) ∈ innSet m n := by
  obtain ⟨⟨R, hR⟩, hcontr, hunit⟩ := (isPolyUnitaryMatrixMap_iff M).mp hM
  rw [mem_innSet_iff, isRationalInnerMap_def] at hF ⊢
  obtain ⟨hF_cl, P, Q, hQ, hPQ, hU⟩ := hF
  let D : ℕ := (Finset.univ.sup fun ij : Fin n × Fin n ↦ (R ij.1 ij.2).totalDegree) + 1
  let Q' : MvPolynomial (Fin m × Fin m) ℂ := Q ^ D
  let P' : Fin n → Fin n → MvPolynomial (Fin m × Fin m) ℂ := fun i j ↦
    ∑ s ∈ (R i j).support, MvPolynomial.C ((R i j).coeff s) *
      (∏ ab ∈ s.support, (P ab.1 ab.2) ^ (s ab)) * Q ^ (D - s.degree)
  have hdeg : ∀ i j : Fin n, (R i j).totalDegree ≤ D := fun i j ↦
    (Finset.le_sup (f := fun ij : Fin n × Fin n ↦ (R ij.1 ij.2).totalDegree)
      (Finset.mem_univ (i, j))).trans (Nat.le_succ _)
  have heval : ∀ (w : Matrix (Fin m) (Fin m) ℂ) (hq : mvEvalMat w Q ≠ 0) (i j : Fin n),
      let W : Matrix (Fin α) (Fin α) ℂ :=
        Matrix.of fun a b ↦ mvEvalMat w (P a b) / mvEvalMat w Q
      mvEvalMat w (P' i j) / mvEvalMat w Q' = M W i j := fun w hq i j ↦ by
    intro W
    have hnum := eval_clearDenom P Q D (R i j) (hdeg i j) w hq
    have hqD : mvEvalMat w Q' = (mvEvalMat w Q) ^ D := by simp [Q', mvEvalMat_def]
    rw [hqD, hnum, mul_div_cancel_right₀ _ (pow_ne_zero D hq), hR]
  refine ⟨fun z ↦ mem_closedMatrixBall_iff.mpr
      (hcontr (F z) (mem_closedMatrixBall_iff.mp (hF_cl z))),
    P', Q', fun z ↦ by simpa [Q', mvEvalMat_def] using pow_ne_zero D (hQ z), fun z i j ↦ ?_,
    fun u hu huQ' ↦ ?_⟩
  · have hW : (Matrix.of fun a b ↦ mvEvalMat z.1 (P a b) / mvEvalMat z.1 Q) = F z :=
      Matrix.ext fun a b ↦ (hPQ z a b).symm
    rw [heval z.1 (hQ z) i j, hW]
  · have huQ : mvEvalMat u Q ≠ 0 := by
      intro h0
      apply huQ'
      rw [mvEvalMat_def] at h0
      simp [Q', mvEvalMat_def, h0, D]
    have hmat : (Matrix.of fun i j ↦ mvEvalMat u (P' i j) / mvEvalMat u Q') =
        M (Matrix.of fun a b ↦ mvEvalMat u (P a b) / mvEvalMat u Q) :=
      Matrix.ext fun i j ↦ heval u huQ i j
    rw [hmat]
    exact hunit _ (hU u hu huQ)

/-- Iterated Kronecker powers `z ↦ (F z)^{⊗ d}` of a characteristic function remain characteristic
functions. -/
theorem iteratedKroneckerMat_comp_mem_charSet {m α : ℕ}
    {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ} (hF : F ∈ charSet m α) (d : ℕ) :
    (fun z : matrixBall m ↦ iteratedKroneckerMat α d (F z)) ∈ charSet m (α ^ d) := by
  induction d with
  | zero =>
    simpa only [iteratedKroneckerMat_zero_apply] using const_unitary_mem_charSet (one_mem _)
  | succ d ih =>
    let e₀ : Fin (α ^ d * α) ≃ Fin (α ^ d * α) :=
      finProdFinEquiv.symm.trans
        ((Equiv.prodComm (Fin (α ^ d)) (Fin α)).trans (neretinProdEquiv (α ^ d) α))
    let e : Fin (α ^ (d + 1)) ≃ Fin (α ^ d * α) := (finCongr (pow_succ α d)).trans e₀
    have hsub := submatrix_equiv_mem_charSet e (thm_1_4 ih hF)
    convert hsub using 1
    funext z
    ext i j
    have he : ∀ k : Fin (α ^ d * α),
        (neretinProdEquiv (α ^ d) α).symm (e₀ k) = (finProdFinEquiv.symm k).swap := fun k ↦ by
      simp [e₀]
    rw [iteratedKroneckerMat_succ_apply, Matrix.submatrix_apply]
    change ((iteratedKroneckerMat α d (F z)) ⊗ₖ F z)
        (finProdFinEquiv.symm (finCongr (pow_succ α d) i))
        (finProdFinEquiv.symm (finCongr (pow_succ α d) j)) =
      neretinTensor (iteratedKroneckerMat α d (F z)) (F z)
        (e₀ (finCongr (pow_succ α d) i)) (e₀ (finCongr (pow_succ α d) j))
    rw [Matrix.kroneckerMap_apply, neretinTensor_apply, he, he, Prod.fst_swap, Prod.snd_swap]
    exact mul_comm _ _

/-- **Theorem 1.6 (characteristic-function version)** (Subsect. 3.6): composing `F ∈ charSet m α`
with the semigroup extension of any finite-dimensional polynomial unitary representation `ρ` of
`GL (Fin α) ℂ` yields a characteristic function in `charSet m N`. -/
theorem thm_1_6_char {m α N : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (GL (Fin α) ℂ) W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) (b : OrthonormalBasis (Fin N) ℂ W)
    {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ} (hF : F ∈ charSet m α) :
    (fun z : matrixBall m ↦ polyMatrixRepExt b.toBasis hρ (F z)) ∈ charSet m N := by
  refine polyUnitaryRep_induction
    (P := fun n M ↦ (fun z : matrixBall m ↦ M (F z)) ∈ charSet m n)
    (fun M ↦ ?_)
    (fun _ _ U hM ↦ unitary_conj_mem_charSet hM U.2)
    (fun _ _ M₁ M₂ hM₁ hM₂ ↦ by simpa only [← matDirectSum_def] using thm_1_2_a hM₁ hM₂)
    (fun d ↦ iteratedKroneckerMat_comp_mem_charSet hF d)
    (fun _ _ M₁ M₂ hM₁₂ _ hM₂ ↦
      thm_1_2_b_left (by simpa only [← matDirectSum_def] using hM₁₂)
        (isPolyUnitaryMatrixMap_comp_mem_innSet hM₂ (charSet_subset_innSet _ _ hF)))
    ρ hρ hu b
  have h1 : (fun z : matrixBall m ↦ M (F z)) = fun _ ↦ (1 : Matrix (Fin 0) (Fin 0) ℂ) :=
    funext fun _ ↦ Matrix.ext fun i _ ↦ Fin.elim0 i
  rw [h1]
  exact const_unitary_mem_charSet (one_mem _)

/-- **Theorem 1.6 (rational-inner version)** (Subsect. 1.5, Subsect. 3.6): composing
`F ∈ innSet m α` with the semigroup extension of any finite-dimensional polynomial unitary
representation `ρ` of `GL (Fin α) ℂ` yields a rational inner map in `innSet m N`. -/
theorem thm_1_6_inn {m α N : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (ρ : Representation ℂ (GL (Fin α) ℂ) W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) (b : OrthonormalBasis (Fin N) ℂ W)
    {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ} (hF : F ∈ innSet m α) :
    (fun z : matrixBall m ↦ polyMatrixRepExt b.toBasis hρ (F z)) ∈ innSet m N :=
  isPolyUnitaryMatrixMap_comp_mem_innSet (isPolyUnitaryMatrixMap_polyMatrixRepExt b hρ hu) hF

/-- One-dimensional determinant representation `g ↦ det(g) • id` of `GL (Fin α) ℂ` on
`EuclideanSpace ℂ (Fin 1)`. -/
noncomputable def detMatrixRep (α : ℕ) :
    Representation ℂ (GL (Fin α) ℂ) (EuclideanSpace ℂ (Fin 1)) where
  toFun g := g.val.det • LinearMap.id
  map_one' := by ext x : 1; simp
  map_mul' g₁ g₂ := by ext x : 1; simp [Units.val_mul, Matrix.det_mul, smul_smul, mul_comm]

/-- Definitional unfolding of `detMatrixRep`. -/
lemma detMatrixRep_def (α : ℕ) (g : GL (Fin α) ℂ) :
    detMatrixRep α g = g.val.det • LinearMap.id := by rfl

/-- Evaluation of `detMatrixRep`. -/
@[simp, grind =] lemma detMatrixRep_apply (α : ℕ) (g : GL (Fin α) ℂ)
    (x : EuclideanSpace ℂ (Fin 1)) :
    detMatrixRep α g x = g.val.det • x := by rfl

/-- The determinant representation `detMatrixRep α` is a polynomial representation. -/
theorem isPolynomialRep_detMatrixRep (α : ℕ) : IsPolynomialRep (detMatrixRep α) := by
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis).mpr fun i j ↦ ?_
  let detPoly : MvPolynomial (Fin α × Fin α) ℂ :=
    Matrix.det (Matrix.of fun a b : Fin α ↦ MvPolynomial.X (a, b))
  refine mem_polynomialFunctions.mpr ⟨detPoly, fun g ↦ ?_⟩
  rw [Fin.eq_zero i, Fin.eq_zero j]
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis (detMatrixRep α g) 0 0 = g.val.det := by
    simp [LinearMap.toMatrix_apply]
  rw [hmat]
  let ev : MvPolynomial (Fin α × Fin α) ℂ →+* ℂ := MvPolynomial.eval (fun p ↦ g.val p.1 p.2)
  change g.val.det = ev (Matrix.det (Matrix.of fun a b : Fin α ↦ MvPolynomial.X (a, b)))
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [ev]

/-- The determinant representation `detMatrixRep α` is unitary on `U(α)`. -/
theorem isUnitaryOnUnitaryGroup_detMatrixRep (α : ℕ) :
    IsUnitaryOnUnitaryGroup (detMatrixRep α) := by
  refine (isUnitaryOnUnitaryGroup_iff _).mpr fun u x y ↦ ?_
  have hu1 : u.1ᴴ * u.1 = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem u.2
  have hdet : u.1.det * starRingEnd ℂ u.1.det = 1 := by
    have h := congrArg Matrix.det hu1
    rw [det_mul, det_conjTranspose, det_one, mul_comm] at h
    exact h
  simp only [detMatrixRep_apply, inner_smul_left, inner_smul_right, ← mul_assoc]
  rw [show (Unitary.toUnits u : Matrix (Fin α) (Fin α) ℂ).det *
      starRingEnd ℂ (Unitary.toUnits u : Matrix (Fin α) (Fin α) ℂ).det = 1 from hdet, one_mul]

/-- The semigroup extension of `detMatrixRep α` in the standard orthonormal basis of
`EuclideanSpace ℂ (Fin 1)` sends every matrix `A` to the `1 × 1` matrix `[[A.det]]`. -/
theorem polyMatrixRepExt_detMatrixRep (α : ℕ) (A : Matrix (Fin α) (Fin α) ℂ) :
    polyMatrixRepExt (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
        (isPolynomialRep_detMatrixRep α) A =
      Matrix.of fun (_ _ : Fin 1) ↦ A.det := by
  have heq := eq_polyMatrixRepExt_of_continuous (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
    (isPolynomialRep_detMatrixRep α)
    (continuous_matrix fun (_ _ : Fin 1) ↦ Continuous.matrix_det continuous_id)
    (fun g ↦ Matrix.ext fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [LinearMap.toMatrix_apply])
  exact (congrFun heq A).symm

/-- **Corollary 1.7 (characteristic-function version)**: the pointwise determinant of a
characteristic function in `charSet m α` belongs to `charSet m 1`. -/
theorem cor_1_7_char {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ charSet m α) :
    (fun z : matrixBall m ↦ Matrix.of fun (_ _ : Fin 1) ↦ (F z).det) ∈ charSet m 1 := by
  simpa only [polyMatrixRepExt_detMatrixRep] using
    thm_1_6_char (detMatrixRep α) (isPolynomialRep_detMatrixRep α)
      (isUnitaryOnUnitaryGroup_detMatrixRep α) (EuclideanSpace.basisFun (Fin 1) ℂ) hF

/-- **Corollary 1.7 (rational-inner version)**: the pointwise determinant of a rational inner map
in `innSet m α` belongs to `innSet m 1`. -/
theorem cor_1_7_inn {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ innSet m α) :
    (fun z : matrixBall m ↦ Matrix.of fun (_ _ : Fin 1) ↦ (F z).det) ∈ innSet m 1 := by
  simpa only [polyMatrixRepExt_detMatrixRep] using
    thm_1_6_inn (detMatrixRep α) (isPolynomialRep_detMatrixRep α)
      (isUnitaryOnUnitaryGroup_detMatrixRep α) (EuclideanSpace.basisFun (Fin 1) ℂ) hF

end PolynomialRepresentations

/-! ### 3. Boundary Components (Theorem 1.9(a, b), Subsection 3.7) -/
section BoundaryComponents

/-- **Theorem 1.9(a)** (Subsect. 3.7): if a characteristic function `F ∈ charSet m α` maps
`matrixBall m` into a boundary component `boundaryComponent α W`, then in any `U(α, α)` chart
reducing `boundaryComponent α W` to the canonical component `canonicalBoundaryComponent α k hk`,
its projected map lies in `charCircSet m (α - k)`. -/
theorem thm_1_9_a {m α : ℕ} {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ}
    (hF : F ∈ charSet m α) {W : Submodule ℂ (Fin α ⊕ Fin α → ℂ)}
    (hW : IsIsotropicSubspace α W)
    {g : Matrix (Fin α ⊕ Fin α) (Fin α ⊕ Fin α) ℂ} (hg : g ∈ pseudoUnitarySet α)
    (hred : linFrac g '' boundaryComponent α W =
      canonicalBoundaryComponent α (Module.finrank ℂ W) (finrank_le_of_isIsotropicSubspace hW))
    (himg : ∀ z : matrixBall m, F z ∈ boundaryComponent α W) :
    let k := Module.finrank ℂ W
    let hk := finrank_le_of_isIsotropicSubspace hW
    (∀ z : matrixBall m,
      linFrac g (F z) =
        canonicalBoundaryEmbed α k hk (canonicalBoundaryProj α k hk (linFrac g (F z)))) ∧
      (fun z : matrixBall m ↦ canonicalBoundaryProj α k hk (linFrac g (F z))) ∈
        charCircSet m (α - k) := by
  intro k hk
  let G : matrixBall m → Matrix (Fin α) (Fin α) ℂ := fun z ↦ linFrac g (F z)
  let R : matrixBall m → Matrix (Fin (α - k)) (Fin (α - k)) ℂ :=
    fun z ↦ canonicalBoundaryProj α k hk (G z)
  have hG_char : G ∈ charSet m α := cor_3_1_a hF hg
  have hG_mem : ∀ z : matrixBall m, G z ∈ canonicalBoundaryComponent α k hk := fun z ↦
    hred ▸ ⟨F z, himg z, rfl⟩
  have hG_eq : ∀ z : matrixBall m, G z = canonicalBoundaryEmbed α k hk (R z) := fun z ↦ by
    obtain ⟨u, _, hu⟩ := (canonicalBoundaryComponent_def α k hk ▸ hG_mem z)
    dsimp only [R]
    rw [← hu, canonicalBoundaryProj_canonicalBoundaryEmbed]
  have hR_ball : ∀ z : matrixBall m, R z ∈ matrixBall (α - k) := fun z ↦ by
    obtain ⟨u, hu_ball, hu⟩ := (canonicalBoundaryComponent_def α k hk ▸ hG_mem z)
    change canonicalBoundaryProj α k hk (G z) ∈ matrixBall (α - k)
    rw [← hu, canonicalBoundaryProj_canonicalBoundaryEmbed]
    exact hu_ball
  let e : Fin ((α - k) + k) ≃ Fin α :=
    finSumFinEquiv.symm.trans (boundaryBlockEquiv α k hk).symm
  have hsum_char :
      (fun z : matrixBall m ↦ matDirectSum (R z) (1 : Matrix (Fin k) (Fin k) ℂ)) ∈
        charSet m ((α - k) + k) := by
    have hsub := submatrix_equiv_mem_charSet e hG_char
    convert hsub using 1
    funext z
    rw [hG_eq z, canonicalBoundaryEmbed_def, matDirectSum_def]
    ext r s
    simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hR_char : R ∈ charSet m (α - k) :=
    thm_1_2_b_left hsum_char (charSet_subset_innSet m k (const_unitary_mem_charSet (one_mem _)))
  exact ⟨hG_eq, mem_charCircSet_iff.mpr ⟨hR_char, hR_ball⟩⟩

/-- Unitary block matrix `[[0, 0, 1_{m-k}], [0, 1_k, 0], [1_{m-k}, 0, 0]]` realizing the
canonical boundary embedding `u ↦ diag(u, 1_k)` as a Krein–Shmul'yan map. -/
def canonicalBoundaryEmbedUnitary (m k : ℕ) (hk : k ≤ m) :
    Matrix (Fin m ⊕ Fin (m - k)) (Fin m ⊕ Fin (m - k)) ℂ :=
  let e : Fin m ⊕ Fin (m - k) ≃ (Fin (m - k) ⊕ Fin k) ⊕ Fin (m - k) :=
    Equiv.sumCongr (boundaryBlockEquiv m k hk) (Equiv.refl (Fin (m - k)))
  let b12 : Matrix (Fin (m - k) ⊕ Fin k) (Fin (m - k)) ℂ :=
    Matrix.of fun r j ↦
      Sum.elim (fun i ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) r
  let b21 : Matrix (Fin (m - k)) (Fin (m - k) ⊕ Fin k) ℂ :=
    Matrix.of fun i c ↦
      Sum.elim (fun j ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) c
  (Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) 0 0
      (1 : Matrix (Fin k) (Fin k) ℂ))
    b12 b21
    (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ)).submatrix e e

/-- Definitional unfolding of `canonicalBoundaryEmbedUnitary`. -/
lemma canonicalBoundaryEmbedUnitary_def (m k : ℕ) (hk : k ≤ m) :
    canonicalBoundaryEmbedUnitary m k hk =
      (Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) 0 0
          (1 : Matrix (Fin k) (Fin k) ℂ))
        (Matrix.of fun r j ↦
          Sum.elim (fun i ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) r)
        (Matrix.of fun i c ↦
          Sum.elim (fun j ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) c)
        (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ)).submatrix
        (Equiv.sumCongr (boundaryBlockEquiv m k hk) (Equiv.refl (Fin (m - k))))
        (Equiv.sumCongr (boundaryBlockEquiv m k hk) (Equiv.refl (Fin (m - k)))) := by rfl

/-- `canonicalBoundaryEmbedUnitary m k hk` belongs to the unitary group. -/
theorem canonicalBoundaryEmbedUnitary_mem_unitaryGroup (m k : ℕ) (hk : k ≤ m) :
    canonicalBoundaryEmbedUnitary m k hk ∈
      Matrix.unitaryGroup (Fin m ⊕ Fin (m - k)) ℂ := by
  rw [canonicalBoundaryEmbedUnitary_def]
  refine submatrix_equiv_mem_unitary.mpr ?_
  set b12 : Matrix (Fin (m - k) ⊕ Fin k) (Fin (m - k)) ℂ :=
    Matrix.of fun r j ↦
      Sum.elim (fun i ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) r
  set b21 : Matrix (Fin (m - k)) (Fin (m - k) ⊕ Fin k) ℂ :=
    Matrix.of fun i c ↦
      Sum.elim (fun j ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) c
  set M := Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) 0 0
      (1 : Matrix (Fin k) (Fin k) ℂ))
    b12 b21
    (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ)
  have hmul : Mᴴ * M = 1 := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [M, b12, b21, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, eq_comm]
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨hmul, mul_eq_one_comm.mp hmul⟩

/-- The Krein–Shmul'yan map of `canonicalBoundaryEmbedUnitary m k hk` equals
`canonicalBoundaryEmbed m k hk`. -/
theorem kreinShmulyan_canonicalBoundaryEmbedUnitary (m k : ℕ) (hk : k ≤ m)
    (u : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) :
    kreinShmulyan (canonicalBoundaryEmbedUnitary m k hk) u =
      canonicalBoundaryEmbed m k hk u := by
  let e := boundaryBlockEquiv m k hk
  let b12 : Matrix (Fin (m - k) ⊕ Fin k) (Fin (m - k)) ℂ :=
    Matrix.of fun r j ↦
      Sum.elim (fun i ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) r
  let b21 : Matrix (Fin (m - k)) (Fin (m - k) ⊕ Fin k) ℂ :=
    Matrix.of fun i c ↦
      Sum.elim (fun j ↦ (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) i j) (fun _ ↦ 0) c
  have hb11 : (canonicalBoundaryEmbedUnitary m k hk).toBlocks₁₁ =
      (Matrix.fromBlocks (0 : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) 0 0
        (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix e e := by ext r s; rfl
  have hb12 : (canonicalBoundaryEmbedUnitary m k hk).toBlocks₁₂ = b12.submatrix e id := by
    ext r s; rfl
  have hb21 : (canonicalBoundaryEmbedUnitary m k hk).toBlocks₂₁ = b21.submatrix id e := by
    ext r s; rfl
  have hb22 : (canonicalBoundaryEmbedUnitary m k hk).toBlocks₂₂ = 0 := by ext r s; rfl
  rw [kreinShmulyan_def, hb11, hb12, hb21, hb22, Matrix.zero_mul, sub_zero, inv_one,
    Matrix.mul_one, canonicalBoundaryEmbed_def]
  ext r s
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  rcases e r with i | i <;> rcases e s with j | j <;>
    simp [b12, b21, Matrix.one_apply]

/-- The canonical boundary embedding `u ↦ canonicalBoundaryEmbed m k hk u.1` belongs to
`charSet (m - k) m`. -/
theorem canonicalBoundaryEmbed_mem_charSet (m k : ℕ) (hk : k ≤ m) :
    (fun u : matrixBall (m - k) ↦ canonicalBoundaryEmbed m k hk u.1) ∈ charSet (m - k) m := by
  simpa only [kreinShmulyan_canonicalBoundaryEmbedUnitary m k hk] using
    kreinShmulyan_mem_charSet (canonicalBoundaryEmbedUnitary_mem_unitaryGroup m k hk)

/-- **Theorem 1.9(b)** (Subsect. 3.7): if the characteristic function of a colligation
`g ∈ U(α + j m)` has nonvanishing denominator at one point `S₀` of a boundary component
`boundaryComponent m W`, then the denominator is nonvanishing on all of `boundaryComponent m W`
and the pullback of `charFun g` along any `U(m, m)` boundary chart belongs to
`charSet (m - k) α`. -/
theorem thm_1_9_b {m α j : ℕ}
    {g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ)
    {W : Submodule ℂ (Fin m ⊕ Fin m → ℂ)} (hW : IsIsotropicSubspace m W)
    {h : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ} (hh : h ∈ pseudoUnitarySet m)
    (hred : linFrac h '' boundaryComponent m W =
      canonicalBoundaryComponent m (Module.finrank ℂ W) (finrank_le_of_isIsotropicSubspace hW))
    (hS₀ : ∃ S₀ ∈ boundaryComponent m W,
      (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S₀).det ≠ 0) :
    let k := Module.finrank ℂ W
    let hk := finrank_le_of_isIsotropicSubspace hW
    (∀ S ∈ boundaryComponent m W,
      (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S).det ≠ 0) ∧
      (fun u : matrixBall (m - k) ↦
        charFun g (linFrac h⁻¹ (canonicalBoundaryEmbed m k hk u.1))) ∈ charSet (m - k) α := by
  intro k hk
  let φ : matrixBall (m - k) → Matrix (Fin m) (Fin m) ℂ :=
    fun u ↦ linFrac h⁻¹ (canonicalBoundaryEmbed m k hk u.1)
  have hφ_char : φ ∈ charSet (m - k) m :=
    cor_3_1_a (canonicalBoundaryEmbed_mem_charSet m k hk) (inv_mem_pseudoUnitarySet hh)
  obtain ⟨i, f, hf⟩ := mem_charSet_iff.mp hφ_char
  have hsurj : ∀ S ∈ boundaryComponent m W, ∃ u : matrixBall (m - k), φ u = S := fun S hS ↦ by
    have hmem : linFrac h S ∈ canonicalBoundaryComponent m k hk := hred ▸ ⟨S, hS, rfl⟩
    obtain ⟨u, hu_ball, hu_eq⟩ := (canonicalBoundaryComponent_def m k hk ▸ hmem)
    refine ⟨⟨u, hu_ball⟩, ?_⟩
    change linFrac h⁻¹ (canonicalBoundaryEmbed m k hk u) = S
    rw [hu_eq, linFrac_inv_apply hh (mem_boundaryComponent_iff.mp hS).1]
  obtain ⟨S₀, hS₀_mem, hS₀_det⟩ := hS₀
  obtain ⟨u₀, hu₀_eq⟩ := hsurj S₀ hS₀_mem
  have hcond2 : ∃ u : matrixBall (m - k),
      (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ)
        (charFun f.1 u.1)).det ≠ 0 := by
    refine ⟨u₀, ?_⟩
    rw [← hf u₀, hu₀_eq]
    exact hS₀_det
  obtain ⟨hdet_all, hcomp⟩ := thm_1_5_cond2 hg f.2 hcond2
  refine ⟨fun S hS ↦ ?_, ?_⟩
  · obtain ⟨u, hu_eq⟩ := hsurj S hS
    have hdu := hdet_all u
    rw [← hf u, hu_eq] at hdu
    exact hdu
  · convert hcomp using 1
    funext u
    rw [← hf u]

end BoundaryComponents

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/
section NonVacuity

private noncomputable def witnessRot : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 5 : ℂ), -(4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)]

private lemma witnessRot_mem_unitaryGroup :
    witnessRot ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hmul : witnessRotᴴ * witnessRot = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRot, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, map_ofNat] <;>
      norm_num
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨hmul, mul_eq_one_comm.mp hmul⟩

/-- Concrete non-diagonal unitary colligation in `U(2 + 1 * 2)` with `‖toBlocks₁₁‖ = 3/5 < 1`
and `‖toBlocks₂₂‖ = 3/5 < 1`, built from a Pythagorean rotation. -/
noncomputable def nonvacuityWitnessColligation :
    Matrix (Fin 2 ⊕ Fin (1 * 2)) (Fin 2 ⊕ Fin (1 * 2)) ℂ :=
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![(3 / 5 : ℂ), -(4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)]
  liftKreinShmulyanToColligation <|
    Matrix.fromBlocks ((3 / 5 : ℂ) • R) ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (-(3 / 5 : ℂ) • Rᴴ)

/-- Definitional unfolding of `nonvacuityWitnessColligation`. -/
lemma nonvacuityWitnessColligation_def :
    nonvacuityWitnessColligation =
      liftKreinShmulyanToColligation
        (Matrix.fromBlocks ((3 / 5 : ℂ) • !![(3 / 5 : ℂ), -(4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)])
          ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (-(3 / 5 : ℂ) • !![(3 / 5 : ℂ), -(4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)]ᴴ)) := by rfl

/-- `nonvacuityWitnessColligation` is unitary. -/
theorem nonvacuityWitnessColligation_mem_unitaryGroup :
    nonvacuityWitnessColligation ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin (1 * 2)) ℂ := by
  rw [nonvacuityWitnessColligation_def]
  refine liftKreinShmulyanToColligation_mem_unitaryGroup ?_
  have hRR : witnessRotᴴ * witnessRot = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem witnessRot_mem_unitaryGroup
  have hRR' : witnessRot * witnessRotᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem witnessRot_mem_unitaryGroup
  set ζ := Matrix.fromBlocks ((3 / 5 : ℂ) • witnessRot)
    ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (-(3 / 5 : ℂ) • witnessRotᴴ)
  have hmul : ζᴴ * ζ = 1 := by
    dsimp only [ζ]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp only [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        hRR, Matrix.mul_one, ← add_smul]
      norm_num
    · simp only [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        Matrix.mul_one, Matrix.one_mul, ← add_smul]
      norm_num
    · simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose, smul_mul_assoc,
        mul_smul_comm, smul_smul, Matrix.mul_one, Matrix.one_mul, ← add_smul]
      norm_num
    · simp only [conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose, smul_mul_assoc,
        mul_smul_comm, smul_smul, hRR', Matrix.mul_one, ← add_smul]
      norm_num
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨hmul, mul_eq_one_comm.mp hmul⟩

/-- **Joint intended-domain non-vacuity witness**: the concrete colligation
`g = nonvacuityWitnessColligation ∈ U(2 + 1 * 2)` produces a non-constant, non-diagonal
characteristic function `F ∈ charCircSet 2 2` on `matrixBall 2` on which Theorems 1.2(a), 1.3,
1.4, 1.5, 1.6, Corollary 1.7, and Theorem 1.9(b) (along the canonical rank-1 boundary component
`canonicalIsoSubspace 2 1`) all jointly hold. -/
theorem intended_domain_nonvacuity :
    let g := nonvacuityWitnessColligation
    let F : matrixBall 2 → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ charFun g z.1
    let z₁ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
    let W := canonicalIsoSubspace 2 1 (by omega)
    let hW : IsIsotropicSubspace 2 W := by
      dsimp only [W]; rw [canonicalIsoSubspace_def]; exact isIsotropicSubspace_isoKernel 2 _
    let k := Module.finrank ℂ W
    let hk : k ≤ 2 := finrank_le_of_isIsotropicSubspace hW
    g ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin (1 * 2)) ℂ ∧
      F ∈ charCircSet 2 2 ∧
      charFun g 0 0 1 ≠ 0 ∧
      z₁ ∈ matrixBall 2 ∧
      charFun g 0 ≠ charFun g z₁ ∧
      (fun z : matrixBall 2 ↦ matDirectSum (F z) (F z)) ∈ charSet 2 (2 + 2) ∧
      (fun z : matrixBall 2 ↦ F z * F z) ∈ charSet 2 2 ∧
      (fun z : matrixBall 2 ↦ neretinTensor (F z) (F z)) ∈ charSet 2 (2 * 2) ∧
      (fun z : matrixBall 2 ↦ charFun g (charFun g z.1)) ∈ charSet 2 2 ∧
      (fun z : matrixBall 2 ↦
        polyMatrixRepExt (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
          (isPolynomialRep_detMatrixRep 2) (F z)) ∈ charSet 2 1 ∧
      (fun z : matrixBall 2 ↦ Matrix.of fun (_ _ : Fin 1) ↦ (F z).det) ∈ charSet 2 1 ∧
      (∀ S ∈ boundaryComponent 2 W,
        (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin 1) (Fin 1) ℂ) S).det ≠ 0) ∧
      (fun u : matrixBall (2 - k) ↦
        charFun g (linFrac (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)⁻¹
          (canonicalBoundaryEmbed 2 k hk u.1))) ∈ charSet (2 - k) 2 := by
  intro g F z₁ W hW k hk
  have hg : g ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin (1 * 2)) ℂ :=
    nonvacuityWitnessColligation_mem_unitaryGroup
  have hnorm_rot : ‖witnessRot‖ ≤ 1 :=
    mem_closedMatrixBall_iff.mp (unitaryGroup_subset_closedMatrixBall 2 witnessRot_mem_unitaryGroup)
  have hnorm_rot_star : ‖witnessRotᴴ‖ ≤ 1 :=
    mem_closedMatrixBall_iff.mp
      (unitaryGroup_subset_closedMatrixBall 2 (Unitary.star_mem witnessRot_mem_unitaryGroup))
  have hg11_eq : g.toBlocks₁₁ = (3 / 5 : ℂ) • witnessRot := by
    ext i j
    change nonvacuityWitnessColligation (Sum.inl i) (Sum.inl j) = _
    rw [nonvacuityWitnessColligation_def, liftKreinShmulyanToColligation_def]
    rfl
  have hg11_lt : ‖g.toBlocks₁₁‖ < 1 := by
    rw [hg11_eq, norm_smul]
    have h35 : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by norm_num
    rw [h35]
    nlinarith [norm_nonneg witnessRot]
  have hg22_lt : ‖g.toBlocks₂₂‖ < 1 := by
    let e := finCongr (Nat.one_mul 2)
    have hsub : g.toBlocks₂₂ = (-(3 / 5 : ℂ) • witnessRotᴴ).submatrix e e := by
      ext i j
      change nonvacuityWitnessColligation (Sum.inr i) (Sum.inr j) = _
      rw [nonvacuityWitnessColligation_def, liftKreinShmulyanToColligation_def]
      rfl
    rw [hsub, l2_opNorm_submatrix_equiv, norm_smul]
    have h35 : ‖-(3 / 5 : ℂ)‖ = 3 / 5 := by norm_num
    rw [h35]
    nlinarith [norm_nonneg witnessRotᴴ]
  have hF_circ : F ∈ charCircSet 2 2 :=
    (charFun_mem_charCircSet_iff ⟨g, hg⟩).mpr hg11_lt
  have hF_char : F ∈ charSet 2 2 := (mem_charCircSet_iff.mp hF_circ).1
  have hnondiag : charFun g 0 0 1 ≠ 0 := by
    rw [charFun_zero, hg11_eq]
    simp [witnessRot]
  have hz₁_mem : z₁ ∈ matrixBall 2 := by
    rw [mem_matrixBall_iff]
    change ‖(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ < 1
    rw [norm_smul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := l2_opNorm_one_le
    rw [h12]
    nlinarith [norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ)]
  have hnonconst : charFun g 0 ≠ charFun g z₁ := by
    intro hEq
    rw [charFun_zero, hg11_eq] at hEq
    change (3 / 5 : ℂ) • witnessRot = charFun nonvacuityWitnessColligation z₁ at hEq
    rw [nonvacuityWitnessColligation_def, charFun_liftKreinShmulyanToColligation,
      kreinShmulyan_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂] at hEq
    have hterm : ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * z₁ *
        (1 - (-(3 / 5 : ℂ) • witnessRotᴴ) * z₁)⁻¹ *
        ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
      have hsub := congrArg (fun M ↦ M - (3 / 5 : ℂ) • witnessRot) hEq
      simpa [witnessRot] using hsub.symm
    have hnorm_dz : ‖(-(3 / 5 : ℂ) • witnessRotᴴ) * z₁‖ < 1 := by
      refine (l2_opNorm_mul _ _).trans_lt ?_
      have hd : ‖-(3 / 5 : ℂ) • witnessRotᴴ‖ < 1 := by
        rw [norm_smul]; have : ‖-(3 / 5 : ℂ)‖ = 3 / 5 := by norm_num
        rw [this]; nlinarith [norm_nonneg witnessRotᴴ]
      have hz : ‖z₁‖ < 1 := mem_matrixBall_iff.mp hz₁_mem
      nlinarith [norm_nonneg (-(3 / 5 : ℂ) • witnessRotᴴ), norm_nonneg z₁]
    have hdet_dz : (1 - (-(3 / 5 : ℂ) • witnessRotᴴ) * z₁).det ≠ 0 :=
      det_one_sub_ne_zero_of_norm_lt_one hnorm_dz
    have hsmul : (8 / 25 : ℂ) • (1 - (-(3 / 5 : ℂ) • witnessRotᴴ) * z₁)⁻¹ = 0 := by
      simpa only [z₁, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul,
        show (4 / 5 : ℂ) * ((1 / 2 : ℂ) * (4 / 5 : ℂ)) = 8 / 25 by norm_num] using hterm
    have hmul := congrArg (fun M ↦ (1 - (-(3 / 5 : ℂ) • witnessRotᴴ) * z₁) * M) hsmul
    rw [mul_smul_comm, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_dz), Matrix.mul_zero] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    simp at h00
  have hcomp_char : (fun z : matrixBall 2 ↦ charFun g (charFun g z.1)) ∈ charSet 2 2 :=
    (thm_1_5_cond1 hg hg (cond1_of_norm_lt_one hg hg (Or.inl hg22_lt))).2
  have hk_eq : k = 1 := finrank_canonicalIsoSubspace 2 1 (by omega)
  have hred : linFrac (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) '' boundaryComponent 2 W =
      canonicalBoundaryComponent 2 k hk := by
    have h1 : linFrac (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) '' boundaryComponent 2 W =
        boundaryComponent 2 W := by
      ext z; simp
    rw [h1, boundaryComponent_canonicalIsoSubspace]
    have hcast : ∀ (k' : ℕ) (hk' : k' ≤ 2), k' = 1 →
        canonicalBoundaryComponent 2 1 (by omega) = canonicalBoundaryComponent 2 k' hk' := by
      rintro _ _ rfl; rfl
    exact hcast k hk hk_eq
  have hS₀ : ∃ S₀ ∈ boundaryComponent 2 W,
      (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin 1) (Fin 1) ℂ) S₀).det ≠ 0 := by
    refine ⟨canonicalBoundaryRep 2 1 (by omega), ?_, ?_⟩
    · rw [boundaryComponent_canonicalIsoSubspace, canonicalBoundaryComponent_def]
      exact ⟨0, zero_mem_matrixBall _, (canonicalBoundaryRep_def 2 1 (by omega)).symm⟩
    · have hS₀_cl : canonicalBoundaryRep 2 1 (by omega) ∈ closedMatrixBall 2 := by
        rw [canonicalBoundaryRep_def]
        exact canonicalBoundaryEmbed_mem_closedMatrixBall_of_mem_matrixBall (by omega)
          (zero_mem_matrixBall _)
      have hnorm_prod : ‖g.toBlocks₂₂ *
          neretinTensor (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (canonicalBoundaryRep 2 1 (by omega))‖ < 1 := by
        refine (l2_opNorm_mul _ _).trans_lt ?_
        have hle : ‖neretinTensor (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (canonicalBoundaryRep 2 1 (by omega))‖ ≤ 1 := by
          rw [neretinTensor_one_left_eq_submatrix, l2_opNorm_submatrix_equiv]
          exact mem_closedMatrixBall_iff.mp hS₀_cl
        exact (mul_le_of_le_one_right (norm_nonneg _) hle).trans_lt hg22_lt
      exact det_one_sub_ne_zero_of_norm_lt_one hnorm_prod
  obtain ⟨hbd_det, hbd_char⟩ := thm_1_9_b hg hW (one_mem_pseudoUnitarySet 2) hred hS₀
  exact ⟨hg, hF_circ, hnondiag, hz₁_mem, hnonconst,
    thm_1_2_a hF_char hF_char,
    thm_1_3 hF_char hF_char,
    thm_1_4 hF_char hF_char,
    hcomp_char,
    thm_1_6_char (detMatrixRep 2) (isPolynomialRep_detMatrixRep 2)
      (isUnitaryOnUnitaryGroup_detMatrixRep 2) (EuclideanSpace.basisFun (Fin 1) ℂ) hF_char,
    cor_1_7_char hF_char,
    hbd_det, hbd_char⟩

end NonVacuity

end Papers.arxiv_2109_09168
