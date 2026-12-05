module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12082.Orderenergetic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Orthonormal Block Quotient Decomposition for Symmetric Superpaths

Equitable-partition reduction of the adjacency characteristic polynomial of
`SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` to the `(2m) × (2m)` symmetric tridiagonal quotient
matrix `superpathQuotMatrix m` plus `m * (m - 1)` zero eigenvalues (used in
`Papers.arxiv_2104_12082.Superpaths` for Theorem 3.4).

## Main declarations

- `superpathQuotMatrix`, `superpathQuotMatrix_apply`: The `(2m) × (2m)` quotient matrix of
  `symmSuperpathGraph m`.
- `charpoly_symmSuperpathGraph_eq_charpoly_quot`: Factorization
  `χ_{symmSuperpathGraph m}(X) = χ_{superpathQuotMatrix m}(X) * X ^ (m * (m - 1))`.

## Source correspondence

Supports the characteristic polynomial and integrality theorem (Theorem 3.4) of Section 3 in
`order_and_hypo_modified.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Matrix Polynomial

section SymmSuperpathQuotient

private noncomputable def superpathPartVec (m : ℕ) (i : Fin (2 * m)) :
    EuclideanSpace ℝ (Σ k : Fin (2 * m), Fin (symmSuperpathSizes m k)) :=
  WithLp.toLp 2 fun u ↦
    if u.1 = i then 1 / Real.sqrt (symmSuperpathSizes m i : ℝ) else 0

private lemma orthonormal_superpathPartVec (m : ℕ) :
    Orthonormal ℝ (superpathPartVec m) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_sigma]
  simp only [superpathPartVec, WithLp.ofLp_toLp]
  by_cases hij : i = j
  · subst hij
    have hi_pos : (0 : ℝ) < (symmSuperpathSizes m i : ℝ) :=
      Nat.cast_pos.mpr (one_le_symmSuperpathSizes m i)
    have hsq : Real.sqrt (symmSuperpathSizes m i : ℝ) ^ 2 = (symmSuperpathSizes m i : ℝ) :=
      Real.sq_sqrt hi_pos.le
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Real.sqrt_ne_zero'.mpr hi_pos]
      exact hsq.symm
    · intro k _ hki
      simp [hki]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

/-- The `(2m) × (2m)` symmetric tridiagonal equitable-quotient matrix of `symmSuperpathGraph m`.
-/
noncomputable def superpathQuotMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then
      Real.sqrt ((symmSuperpathSizes m i : ℝ) * (symmSuperpathSizes m j : ℝ))
    else 0

/-- Entrywise evaluation of `superpathQuotMatrix m`. -/
theorem superpathQuotMatrix_apply (m : ℕ) (i j : Fin (2 * m)) :
    superpathQuotMatrix m i j =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        Real.sqrt ((symmSuperpathSizes m i : ℝ) * (symmSuperpathSizes m j : ℝ))
      else 0 := by
  rfl

private lemma adjMatrix_mulVec_superpathPartVec (m : ℕ) (i j : Fin (2 * m))
    (y : Fin (symmSuperpathSizes m j)) :
    ((symmSuperpathGraph m).adjMatrix ℝ *ᵥ ⇑(superpathPartVec m i)) ⟨j, y⟩ =
      if j.val + 1 = i.val ∨ i.val + 1 = j.val then
        Real.sqrt (symmSuperpathSizes m i : ℝ)
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · have hi_pos : (0 : ℝ) < (symmSuperpathSizes m i : ℝ) :=
      Nat.cast_pos.mpr (one_le_symmSuperpathSizes m i)
    have hadj_iff (x : Fin (symmSuperpathSizes m i)) :
        (symmSuperpathGraph m).Adj ⟨j, y⟩ ⟨i, x⟩ ↔ j.val + 1 = i.val ∨ i.val + 1 = j.val := by
      rw [symmSuperpathGraph_adj, superpathGraph_adj]
    by_cases h : j.val + 1 = i.val ∨ i.val + 1 = j.val
    · simp only [h, ↓reduceIte]
      have hterm (x : Fin (symmSuperpathSizes m i)) :
          (symmSuperpathGraph m).adjMatrix ℝ ⟨j, y⟩ ⟨i, x⟩ * superpathPartVec m i ⟨i, x⟩ =
            1 / Real.sqrt (symmSuperpathSizes m i : ℝ) := by
        rw [SimpleGraph.adjMatrix_apply]
        simp only [superpathPartVec, WithLp.ofLp_toLp, ↓reduceIte, (hadj_iff x).mpr h, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      calc
        (symmSuperpathSizes m i : ℝ) * (Real.sqrt (symmSuperpathSizes m i : ℝ))⁻¹
            = (Real.sqrt (symmSuperpathSizes m i : ℝ) *
                Real.sqrt (symmSuperpathSizes m i : ℝ)) *
                (Real.sqrt (symmSuperpathSizes m i : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt hi_pos.le]
        _ = Real.sqrt (symmSuperpathSizes m i : ℝ) :=
          mul_inv_cancel_right₀ (Real.sqrt_ne_zero'.mpr hi_pos) _
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [SimpleGraph.adjMatrix_apply]
      simp [mt (hadj_iff x).mp h]
  · intro k _ hki
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [superpathPartVec, hki]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

private lemma inner_superpathPartVec_adj (m : ℕ) (i j : Fin (2 * m)) :
    inner ℝ (superpathPartVec m i)
        (Matrix.toEuclideanLin ((symmSuperpathGraph m).adjMatrix ℝ) (superpathPartVec m j)) =
      superpathQuotMatrix m i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_sigma,
    Finset.sum_eq_single i]
  · have hi_pos : (0 : ℝ) < (symmSuperpathSizes m i : ℝ) :=
      Nat.cast_pos.mpr (one_le_symmSuperpathSizes m i)
    have hterm (x : Fin (symmSuperpathSizes m i)) :
        (Matrix.toEuclideanLin ((symmSuperpathGraph m).adjMatrix ℝ)
            (superpathPartVec m j)) ⟨i, x⟩ * superpathPartVec m i ⟨i, x⟩ =
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then
            (1 / Real.sqrt (symmSuperpathSizes m i : ℝ)) *
              Real.sqrt (symmSuperpathSizes m j : ℝ)
          else 0 := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      change ((symmSuperpathGraph m).adjMatrix ℝ *ᵥ ⇑(superpathPartVec m j)) ⟨i, x⟩ *
          superpathPartVec m i ⟨i, x⟩ = _
      rw [adjMatrix_mulVec_superpathPartVec]
      simp only [superpathPartVec, WithLp.ofLp_toLp, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [superpathQuotMatrix_apply]
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · simp only [h, ↓reduceIte, one_div]
      calc
        (symmSuperpathSizes m i : ℝ) *
            ((Real.sqrt (symmSuperpathSizes m i : ℝ))⁻¹ * Real.sqrt (symmSuperpathSizes m j : ℝ))
            = Real.sqrt (symmSuperpathSizes m i : ℝ) * Real.sqrt (symmSuperpathSizes m j : ℝ) := by
          field_simp [Real.sqrt_ne_zero'.mpr hi_pos]
          rw [Real.sq_sqrt hi_pos.le]
        _ = Real.sqrt ((symmSuperpathSizes m i : ℝ) * (symmSuperpathSizes m j : ℝ)) :=
          (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
    · simp [h]
  · intro k _ hki
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [superpathPartVec, hki]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

private lemma mulVec_eq_zero_of_mem_orthogonal_superpathPartVec (m : ℕ)
    (w : EuclideanSpace ℝ (Σ k : Fin (2 * m), Fin (symmSuperpathSizes m k)))
    (hw : w ∈ (Submodule.span ℝ (Set.range (superpathPartVec m)))ᗮ) :
    (symmSuperpathGraph m).adjMatrix ℝ *ᵥ ⇑w = 0 := by
  have hsum_zero (i : Fin (2 * m)) :
      ∑ x : Fin (symmSuperpathSizes m i), w ⟨i, x⟩ = 0 := by
    have hi_orth : inner ℝ (superpathPartVec m i) w = 0 :=
      (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_sigma,
      Finset.sum_eq_single i] at hi_orth
    · simp only [superpathPartVec, WithLp.ofLp_toLp, ↓reduceIte, one_div, ← Finset.sum_mul]
        at hi_orth
      have hinv : (Real.sqrt (symmSuperpathSizes m i : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (one_le_symmSuperpathSizes m i)))
      exact (mul_eq_zero.mp hi_orth).resolve_right hinv
    · intro k _ hki
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [superpathPartVec, hki]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  ext ⟨i, x⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hconst (y : Fin (symmSuperpathSizes m k)) :
      (symmSuperpathGraph m).adjMatrix ℝ ⟨i, x⟩ ⟨k, y⟩ =
        if i.val + 1 = k.val ∨ k.val + 1 = i.val then (1 : ℝ) else 0 := by
    simp only [SimpleGraph.adjMatrix_apply, symmSuperpathGraph_adj, superpathGraph_adj]
  simp_rw [hconst, ← Finset.mul_sum, hsum_zero k, mul_zero]

/-- The adjacency characteristic polynomial of `symmSuperpathGraph m` factors into the
characteristic polynomial of the `(2m) × (2m)` equitable quotient matrix `superpathQuotMatrix m`
and `X ^ (m * (m - 1))`. -/
theorem charpoly_symmSuperpathGraph_eq_charpoly_quot (m : ℕ) :
    ((symmSuperpathGraph m).adjMatrix ℝ).charpoly =
      (superpathQuotMatrix m).charpoly * Polynomial.X ^ (m * (m - 1)) := by
  let V := Σ k : Fin (2 * m), Fin (symmSuperpathSizes m k)
  let W : Submodule ℝ (EuclideanSpace ℝ V) :=
    Submodule.span ℝ (Set.range (superpathPartVec m))
  let K := Wᗮ
  let d := Module.finrank ℝ K
  have hW_dim : Module.finrank ℝ W = 2 * m := by
    rw [finrank_span_eq_card (orthonormal_superpathPartVec m).linearIndependent, Fintype.card_fin]
  have hV_card : Fintype.card V = m * (m + 1) := card_symmSuperpath_vertex m
  have hE : Module.finrank ℝ (EuclideanSpace ℝ V) = m * (m + 1) := by
    rw [finrank_euclideanSpace, hV_card]
  have hd_eq : d = m * (m - 1) := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [hE, hW_dim] at hsum
    have hm1 : 2 * m + m * (m - 1) = m * (m + 1) := by
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    change 2 * m + d = m * (m + 1) at hsum
    omega
  let f : Fin d → EuclideanSpace ℝ V := fun j ↦ (stdOrthonormalBasis ℝ K j : EuclideanSpace ℝ V)
  let vec : Fin (2 * m) ⊕ Fin d → EuclideanSpace ℝ V := Sum.elim (superpathPartVec m) f
  have hvec_ortho : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro p q
    rcases p with i | j <;> rcases q with i' | j'
    · simpa [vec] using (orthonormal_iff_ite.mp (orthonormal_superpathPartVec m)) i i'
    · simp only [vec, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Sum.inl_ne_inr]
      exact (Submodule.mem_orthogonal W _).mp (Submodule.coe_mem _) _
        (Submodule.subset_span ⟨i, rfl⟩)
    · simp only [vec, Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl, ↓reduceIte]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp (Submodule.coe_mem _) _
        (Submodule.subset_span ⟨i', rfl⟩)
    · have hf := (orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ K).orthonormal) j j'
      simpa [vec, f, Submodule.coe_inner] using hf
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card (Fin (2 * m) ⊕ Fin d) := by
    rw [hE, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hd_eq]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  let b : OrthonormalBasis (Fin (2 * m) ⊕ Fin d) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hvec_ortho
      (hvec_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' hfinrank.symm).ge
  have hb_apply (p : Fin (2 * m) ⊕ Fin d) : b p = vec p :=
    OrthonormalBasis.coe_mk hvec_ortho _ ▸ rfl
  let A := (symmSuperpathGraph m).adjMatrix ℝ
  have hAf_zero (j : Fin d) : Matrix.toEuclideanLin A (f j) = 0 := by
    ext v
    have hmul := mulVec_eq_zero_of_mem_orthogonal_superpathPartVec m (f j) (Submodule.coe_mem _)
    change (A *ᵥ ⇑(f j)) v = 0
    exact congrFun hmul v
  have hmat :
      LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin A) =
        Matrix.fromBlocks (superpathQuotMatrix m) 0 0 0 := by
    ext p q
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      hb_apply p, hb_apply q]
    rcases p with i | j <;> rcases q with i' | j'
    · simpa [vec, Matrix.fromBlocks_apply₁₁] using inner_superpathPartVec_adj m i i'
    · simp [vec, Matrix.fromBlocks_apply₁₂, hAf_zero j']
    · simp only [vec, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      have hsymm : Aᵀ = A := (symmSuperpathGraph m).isSymm_adjMatrix
      have hmul0 : A *ᵥ ⇑(f j) = 0 :=
        mulVec_eq_zero_of_mem_orthogonal_superpathPartVec m (f j) (Submodule.coe_mem _)
      calc
        (A *ᵥ ⇑(superpathPartVec m i')) ⬝ᵥ ⇑(f j)
            = ⇑(f j) ⬝ᵥ (A *ᵥ ⇑(superpathPartVec m i')) := dotProduct_comm _ _
        _ = (⇑(f j) ᵥ* A) ⬝ᵥ ⇑(superpathPartVec m i') :=
          Matrix.dotProduct_mulVec ⇑(f j) A ⇑(superpathPartVec m i')
        _ = (Aᵀ *ᵥ ⇑(f j)) ⬝ᵥ ⇑(superpathPartVec m i') := by rw [Matrix.mulVec_transpose]
        _ = (A *ᵥ ⇑(f j)) ⬝ᵥ ⇑(superpathPartVec m i') := by rw [hsymm]
        _ = 0 := by rw [hmul0, zero_dotProduct]
    · simp [vec, Matrix.fromBlocks_apply₂₂, hAf_zero j']
  have hstd :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis (Matrix.toEuclideanLin A) = A := by
    ext p q
    simp [LinearMap.toMatrix_apply, Matrix.toLpLin_apply]
  change A.charpoly = _
  rw [← hstd, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix _ b.toBasis,
    hmat, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin, hd_eq]

end SymmSuperpathQuotient

end Papers.arxiv_2104_12082
