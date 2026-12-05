module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Wodraszka, Tucker Carrington,
   "Efficiently transforming from values of a function on a sparse grid to basis coefficients",
   arXiv:2110.00856, https://arxiv.org/abs/2110.00856. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00856.BlockChopping

import Mathlib.Data.Fintype.BigOperators

/-!
# Sequential Summation Algorithms for Tensor-Product and ZAPPL Sparse Grids

This module formalizes Section 3.1 and Section 3.2
(`\label{seqsumprun}`, Eqs. 18–22) of Wodraszka and Carrington (`arXiv:2110.00856`,
`sga.tex`):

- The multi-stage full tensor-product sequential summation algorithm `fullSeqStage` /
  `fullSeqTransform`, proving equivalence with `(⊗_k B^{(k)})⁻¹ *ᵥ f` and
  exact scalar multiplication cost `fullSeqMultCount D b = D (b + 1) N_full`.
- Explicit upper limits for pruned sequential summation: the general bounds `iMaxGeneral` and
  `aMaxGeneral` (Eqs. 19–20) and the sharpened ZAPPL lower-triangular bounds `aMaxZAPPL` and
  `iMaxZAPPL` (Eqs. 21–22).
- The multi-stage pruned ZAPPL sequential transform `zapplSeqStage` / `zapplSeqTransform`,
  operating exclusively on vectors indexed by `sparseGridSet D b`, and
  the main theorem `zapplSeqTransform_eq_inv_mulVec` proving exact recovery of the sparse-grid
  basis expansion coefficients `C = B⁻¹ f_S` and exact nodal interpolation on `sparseGridSet D b`.

## Main declarations

- `fullSeqStage`, `fullSeqTransform`, `fullSeqTransform_eq_kronMatrix_mulVec`,
  `fullSeqMultCount`, `fullSeqMultCount_eq`.
- `iMaxGeneral`, `aMaxGeneral`, `aMaxZAPPL`, `iMaxZAPPL`,
  `mem_sparseGridSet_iff_le_iMaxZAPPL`, `update_mem_sparseGridSet_of_le`.
- `zapplSeqStage`, `zapplSeqTransform`, `zapplSeqTransform_eq_of_isLowerTriangular`,
  `zapplSeqTransform_eq_inv_mulVec`, `tensorInterp_zapplSeqTransform_eval_node`.

## Source correspondence

- `sga.tex`, Section 3.1
  and Section 3.2 (`\label{seqsumprun}`, Eqs. 18–22).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00856

open scoped BigOperators Matrix

/-! ### 1. Full Tensor-Product Sequential Summation -/

/-- Stage `s` (`0 ≤ s ≤ D`) of the full tensor-product sequential summation algorithm,
contracting coordinates `0, ..., s - 1` sequentially with univariate matrices
`M^{(k)}`. -/
def fullSeqStage {D : ℕ} {n : Fin D → ℕ} {R : Type*} [CommRing R]
    (M : ∀ k : Fin D, Matrix (Fin (n k)) (Fin (n k)) R)
    (v : (∀ k : Fin D, Fin (n k)) → R) :
    (s : ℕ) → s ≤ D → (∀ k : Fin D, Fin (n k)) → R
  | 0, _, idx => v idx
  | s + 1, hs, idx =>
    let k : Fin D := ⟨s, Nat.lt_of_succ_le hs⟩
    ∑ a : Fin (n k),
      M k (idx k) a * fullSeqStage M v s (Nat.le_of_succ_le hs) (Function.update idx k a)

/-- The complete `D`-stage full tensor-product sequential summation transform. -/
def fullSeqTransform {D : ℕ} {n : Fin D → ℕ} {R : Type*} [CommRing R]
    (M : ∀ k : Fin D, Matrix (Fin (n k)) (Fin (n k)) R)
    (v : (∀ k : Fin D, Fin (n k)) → R) (idx : ∀ k : Fin D, Fin (n k)) : R :=
  fullSeqStage M v D (le_refl D) idx

section FullSeqTransform

variable {D : ℕ} {n : Fin D → ℕ} {R : Type*} [CommRing R]

private theorem fullSeqStage_eq
    (M : ∀ k : Fin D, Matrix (Fin (n k)) (Fin (n k)) R)
    (v : (∀ k : Fin D, Fin (n k)) → R) :
    ∀ (s : ℕ) (hs : s ≤ D) (idx : ∀ k : Fin D, Fin (n k)),
      fullSeqStage M v s hs idx =
        ∑ a : ∀ k : Fin D, Fin (n k),
          ((∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s), M k (idx k) (a k)) *
           (∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ s ≤ (k : ℕ)),
             if a k = idx k then (1 : R) else 0)) * v a
  | 0, _, idx => by
    simp only [fullSeqStage, Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, one_mul,
      Nat.zero_le, Finset.filter_true]
    have hdelta : ∀ a : ∀ k : Fin D, Fin (n k),
        (∏ k : Fin D, if a k = idx k then (1 : R) else 0) =
          if a = idx then 1 else 0 := by
      intro a
      simp [Fintype.prod_ite_zero, funext_iff]
    simp [hdelta]
  | s + 1, hs, idx => by
    let k0 : Fin D := ⟨s, Nat.lt_of_succ_le hs⟩
    change ∑ c : Fin (n k0),
      M k0 (idx k0) c * fullSeqStage M v s (Nat.le_of_succ_le hs) (Function.update idx k0 c) = _
    simp only [fullSeqStage_eq M v s (Nat.le_of_succ_le hs), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit_lt : Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s + 1) =
        insert k0 (Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k0, Fin.ext_iff]
      omega
    have hk0_not_lt : k0 ∉ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s) := by
      simp [k0]
    have hsplit_ge : Finset.univ.filter (fun k : Fin D ↦ s ≤ (k : ℕ)) =
        insert k0 (Finset.univ.filter (fun k : Fin D ↦ s + 1 ≤ (k : ℕ))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k0, Fin.ext_iff]
      omega
    have hk0_not_ge : k0 ∉ Finset.univ.filter (fun k : Fin D ↦ s + 1 ≤ (k : ℕ)) := by
      simp [k0]
    have hprod_lt : ∀ c : Fin (n k0),
        (∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s),
          M k (Function.update idx k0 c k) (a k)) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s), M k (idx k) (a k) := by
      intro c
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hne : k ≠ k0 := fun h ↦ by simp [h, k0] at hk
      simp [Function.update_of_ne hne]
    have hprod_ge : ∀ c : Fin (n k0),
        (∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ s ≤ (k : ℕ)),
          if a k = Function.update idx k0 c k then (1 : R) else 0) =
        (if a k0 = c then (1 : R) else 0) *
          ∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ s + 1 ≤ (k : ℕ)),
            if a k = idx k then (1 : R) else 0 := by
      intro c
      rw [hsplit_ge, Finset.prod_insert hk0_not_ge, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hne : k ≠ k0 := fun h ↦ by simp [h, k0] at hk
      simp [Function.update_of_ne hne]
    simp only [hprod_lt, hprod_ge, hsplit_lt, Finset.prod_insert hk0_not_lt]
    have hcollapse : (∑ c : Fin (n k0),
        M k0 (idx k0) c *
          ((∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s), M k (idx k) (a k)) *
            ((if a k0 = c then (1 : R) else 0) *
              ∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ s + 1 ≤ (k : ℕ)),
                if a k = idx k then (1 : R) else 0) * v a)) =
        M k0 (idx k0) (a k0) *
          ((∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s), M k (idx k) (a k)) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ s + 1 ≤ (k : ℕ)),
              if a k = idx k then (1 : R) else 0) * v a) := by
      have hite : ∀ c : Fin (n k0),
          M k0 (idx k0) c *
            ((∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s), M k (idx k) (a k)) *
              ((if a k0 = c then (1 : R) else 0) *
                ∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ s + 1 ≤ (k : ℕ)),
                  if a k = idx k then (1 : R) else 0) * v a) =
          if a k0 = c then
            M k0 (idx k0) (a k0) *
              ((∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < s), M k (idx k) (a k)) *
                (∏ k ∈ Finset.univ.filter (fun k : Fin D ↦ s + 1 ≤ (k : ℕ)),
                  if a k = idx k then (1 : R) else 0) * v a)
          else 0 := by
        intro c
        split_ifs with hca
        · subst hca; ring
        · simp
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hcollapse]
    ring

/-- **Full tensor-product sequential summation**: applying `fullSeqTransform`
with `M^{(k)} = (B^{(k)})⁻¹` computes `(⊗_k B^{(k)})⁻¹ *ᵥ v`. -/
theorem fullSeqTransform_eq_kronMatrix_mulVec
    (B : ∀ k : Fin D, Matrix (Fin (n k)) (Fin (n k)) R)
    [∀ k, Invertible (B k)]
    (v : (∀ k : Fin D, Fin (n k)) → R) :
    fullSeqTransform (fun k ↦ (B k)⁻¹) v =
      (kronMatrix B)⁻¹ *ᵥ v := by
  let _ := invertibleKronMatrix B
  ext idx
  rw [fullSeqTransform, fullSeqStage_eq, kronMatrix_inv, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hlt : Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < D) = Finset.univ := by
    ext k
    simp
  have hge : Finset.univ.filter (fun k : Fin D ↦ D ≤ (k : ℕ)) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact k.2
  simp [hge, kronMatrix_apply]

end FullSeqTransform

/-- Total scalar multiplications `N_mult^{(full)} = D (b + 1)^{D + 1}` for full tensor-product
sequential summation on `{0, ..., b}^D`. -/
def fullSeqMultCount (D b : ℕ) : ℕ :=
  D * (b + 1) ^ (D + 1)

/-- Factorization `N_mult^{(full)} = D (b + 1) N_full` where `N_full = (b + 1)^D`. -/
theorem fullSeqMultCount_eq (D b : ℕ) :
    fullSeqMultCount D b = D * (b + 1) * (b + 1) ^ D := by
  simp [fullSeqMultCount, pow_succ', mul_assoc]

/-! ### 2. Pruned Sequential Summation Upper Limits -/

/-- General upper limit `i_k^{(max)}` (Eq. 19) for the `k`-th basis index given prefix indices
`i_0, ..., i_{k-1}` when matrices are not lower triangular. -/
def iMaxGeneral {D : ℕ} (b : ℕ) (i : Fin D → Fin (b + 1)) (k : Fin D) : ℕ :=
  b - ∑ k' ∈ Finset.univ.filter (· < k), (i k' : ℕ)

/-- General upper limit `a_k^{(max)}` (Eq. 20) for the `k`-th grid index given suffix indices
`a_{k+1}, ..., a_{D-1}` when matrices are not lower triangular. -/
def aMaxGeneral {D : ℕ} (b : ℕ) (a : Fin D → Fin (b + 1)) (k : Fin D) : ℕ :=
  b - ∑ k' ∈ Finset.univ.filter (k < ·), (a k' : ℕ)

/-- Any `i ∈ sparseGridSet D b` satisfies the general prefix bound `(i k : ℕ) ≤ iMaxGeneral b i k`
(Eq. 19) and suffix bound `(i k : ℕ) ≤ aMaxGeneral b i k` (Eq. 20). -/
theorem le_general_limits_of_mem_sparseGridSet {D b : ℕ} {i : Fin D → Fin (b + 1)}
    (hi : i ∈ sparseGridSet D b) (k : Fin D) :
    (i k : ℕ) ≤ iMaxGeneral b i k ∧ (i k : ℕ) ≤ aMaxGeneral b i k := by
  rw [mem_sparseGridSet_iff] at hi
  have hsub_lt : insert k (Finset.univ.filter (· < k)) ⊆ Finset.univ := Finset.subset_univ _
  have hsub_gt : insert k (Finset.univ.filter (k < ·)) ⊆ Finset.univ := Finset.subset_univ _
  have h1 : (i k : ℕ) + ∑ k' ∈ Finset.univ.filter (· < k), (i k' : ℕ) ≤ b := by
    have hsum := Finset.sum_le_sum_of_subset hsub_lt (f := fun k' : Fin D ↦ (i k' : ℕ))
    rw [Finset.sum_insert (by simp)] at hsum
    exact le_trans hsum hi
  have h2 : (i k : ℕ) + ∑ k' ∈ Finset.univ.filter (k < ·), (i k' : ℕ) ≤ b := by
    have hsum := Finset.sum_le_sum_of_subset hsub_gt (f := fun k' : Fin D ↦ (i k' : ℕ))
    rw [Finset.sum_insert (by simp)] at hsum
    exact le_trans hsum hi
  exact ⟨Nat.le_sub_of_add_le h1, Nat.le_sub_of_add_le h2⟩

/-- ZAPPL lower-triangular grid-index upper limit `a_k^{(max)} = i_k` (Eq. 21). -/
def aMaxZAPPL {b : ℕ} (i : Fin (b + 1)) : Fin (b + 1) :=
  i

/-- ZAPPL lower-triangular basis-index upper limit
`i_k^{(max)} = b - ∑_{k' ≠ k} idx_{k'}` (Eq. 22). -/
def iMaxZAPPL {D : ℕ} (b : ℕ) (idx : Fin D → Fin (b + 1)) (k : Fin D) : ℕ :=
  b - ∑ k' ∈ Finset.univ.filter (· ≠ k), (idx k' : ℕ)

/-- Characterization of `sparseGridSet D b` via the ZAPPL upper limit `iMaxZAPPL` (Eq. 22):
`idx ∈ sparseGridSet D b` iff the complementary coordinate sum is at most `b` and
`(idx k : ℕ) ≤ iMaxZAPPL b idx k`. -/
theorem mem_sparseGridSet_iff_le_iMaxZAPPL {D b : ℕ} (idx : Fin D → Fin (b + 1)) (k : Fin D) :
    idx ∈ sparseGridSet D b ↔
      (∑ k' ∈ Finset.univ.filter (· ≠ k), (idx k' : ℕ)) ≤ b ∧
        (idx k : ℕ) ≤ iMaxZAPPL b idx k := by
  rw [mem_sparseGridSet_iff, iMaxZAPPL, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have herase : Finset.univ.erase k = Finset.univ.filter (· ≠ k) := by
    ext k'
    simp [eq_comm]
  rw [herase]
  omega

/-- Updating coordinate `k` of `idx ∈ sparseGridSet D b` with any `a ≤ idx k` remains inside
`sparseGridSet D b`. -/
theorem update_mem_sparseGridSet_of_le {D b : ℕ} {idx : Fin D → Fin (b + 1)}
    (hidx : idx ∈ sparseGridSet D b) {k : Fin D} {a : Fin (b + 1)} (ha : a ≤ idx k) :
    Function.update idx k a ∈ sparseGridSet D b := by
  refine sparseGridSet_downward_closed hidx fun k' ↦ ?_
  by_cases hk : k' = k
  · subst hk; simpa using ha
  · simp [Function.update_of_ne hk]

/-! ### 3. Pruned Multi-Stage ZAPPL Sequential Transform -/

/-- Stage `s` (`0 ≤ s ≤ D`) of the pruned ZAPPL sequential summation algorithm
(`\label{seqsumprun}`, Eq. 18), operating directly on vectors indexed by `sparseGridSet D b`
with inner summation truncated at `aMaxZAPPL (idx k) = idx k`. -/
def zapplSeqStage {D b : ℕ} {R : Type*} [CommRing R]
    (M : ∀ _ : Fin D, Matrix (Fin (b + 1)) (Fin (b + 1)) R)
    (v : sparseGridSet D b → R) :
    (s : ℕ) → s ≤ D → sparseGridSet D b → R
  | 0, _, idx => v idx
  | s + 1, hs, idx =>
    let k : Fin D := ⟨s, Nat.lt_of_succ_le hs⟩
    ∑ a ∈ (Finset.Iic (idx.1 k)).attach,
      M k (idx.1 k) a.1 *
        zapplSeqStage M v s (Nat.le_of_succ_le hs)
          ⟨Function.update idx.1 k a.1,
            update_mem_sparseGridSet_of_le idx.2 (Finset.mem_Iic.mp a.2)⟩

/-- The complete `D`-stage pruned ZAPPL sequential summation transform (`\label{seqsumprun}`,
Eq. 18) mapping sparse-grid function values `v : sparseGridSet D b → R` to sparse-grid
expansion coefficients on `sparseGridSet D b`. -/
def zapplSeqTransform {D b : ℕ} {R : Type*} [CommRing R]
    (M : ∀ _ : Fin D, Matrix (Fin (b + 1)) (Fin (b + 1)) R)
    (v : sparseGridSet D b → R) (idx : sparseGridSet D b) : R :=
  zapplSeqStage M v D (le_refl D) idx

section ZAPPLSeqTransform

variable {D b : ℕ} {R : Type*} [CommRing R]

private def extendSparseZero (v : sparseGridSet D b → R) (idx : Fin D → Fin (b + 1)) : R :=
  if h : idx ∈ sparseGridSet D b then v ⟨idx, h⟩ else 0

private theorem zapplSeqStage_eq_fullSeqStage
    (M : ∀ _ : Fin D, Matrix (Fin (b + 1)) (Fin (b + 1)) R)
    (hLower : ∀ k : Fin D, (M k).IsLowerTriangular)
    (v : sparseGridSet D b → R) :
    ∀ (s : ℕ) (hs : s ≤ D) (idx : sparseGridSet D b),
      zapplSeqStage M v s hs idx = fullSeqStage M (extendSparseZero v) s hs idx.1
  | 0, _, idx => by
    simp [zapplSeqStage, fullSeqStage, extendSparseZero, idx.2]
  | s + 1, hs, idx => by
    let k : Fin D := ⟨s, Nat.lt_of_succ_le hs⟩
    change ∑ a ∈ (Finset.Iic (idx.1 k)).attach,
      M k (idx.1 k) a.1 *
        zapplSeqStage M v s (Nat.le_of_succ_le hs)
          ⟨Function.update idx.1 k a.1,
            update_mem_sparseGridSet_of_le idx.2 (Finset.mem_Iic.mp a.2)⟩ =
      ∑ a : Fin (b + 1),
        M k (idx.1 k) a *
          fullSeqStage M (extendSparseZero v) s (Nat.le_of_succ_le hs)
            (Function.update idx.1 k a)
    simp only [zapplSeqStage_eq_fullSeqStage M hLower v s (Nat.le_of_succ_le hs)]
    rw [Finset.sum_attach (Finset.Iic (idx.1 k))
      (fun a ↦ M k (idx.1 k) a *
        fullSeqStage M (extendSparseZero v) s (Nat.le_of_succ_le hs)
          (Function.update idx.1 k a))]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot ↦ ?_
    have hlt : idx.1 k < a := lt_of_not_ge (Finset.mem_Iic.not.mp hnot)
    rw [hLower k hlt, zero_mul]

/-- When every univariate matrix `M^{(k)}` is lower triangular, `zapplSeqTransform M v` equals
the restricted Kronecker matrix-vector product on `sparseGridSet D b`. -/
theorem zapplSeqTransform_eq_of_isLowerTriangular
    (M : ∀ _ : Fin D, Matrix (Fin (b + 1)) (Fin (b + 1)) R)
    (hLower : ∀ k : Fin D, (M k).IsLowerTriangular)
    (v : sparseGridSet D b → R) (i : sparseGridSet D b) :
    zapplSeqTransform M v i =
      ∑ a : sparseGridSet D b, (∏ k : Fin D, M k (i.1 k) (a.1 k)) * v a := by
  rw [zapplSeqTransform, zapplSeqStage_eq_fullSeqStage M hLower v D (le_refl D) i,
    fullSeqStage_eq]
  have hlt : Finset.univ.filter (fun k : Fin D ↦ (k : ℕ) < D) = Finset.univ := by
    ext k; simp
  have hge : Finset.univ.filter (fun k : Fin D ↦ D ≤ (k : ℕ)) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact k.2
  simp only [hlt, hge, Finset.prod_empty, mul_one]
  have hsub : (∑ a : sparseGridSet D b, (∏ k : Fin D, M k (i.1 k) (a.1 k)) * v a) =
      ∑ a ∈ sparseGridSet D b, (∏ k : Fin D, M k (i.1 k) (a k)) * extendSparseZero v a := by
    have h1 := Finset.sum_coe_sort (sparseGridSet D b)
      (fun a ↦ (∏ k : Fin D, M k (i.1 k) (a k)) * extendSparseZero v a)
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [extendSparseZero, a.2]
  rw [hsub]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot ↦ ?_
  simp [extendSparseZero, hnot]

/-- **Main transformation theorem (`\label{seqsumprun}`, Eq. 18)**: when every univariate basis
satisfies `IsZAPPL (φ k) (r k)` and has invertible evaluation matrix `evalMatrix1D (φ k) (r k)`,
the pruned sequential summation `zapplSeqTransform` with `M^{(k)} = (B^{(k)})⁻¹` computes the
exact sparse-grid basis expansion coefficients `C = B⁻¹ f_S`. -/
theorem zapplSeqTransform_eq_inv_mulVec {X : Fin D → Type*}
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (hZAPPL : ∀ k : Fin D, IsZAPPL (φ k) (r k))
    [∀ k, Invertible (evalMatrix1D (φ k) (r k))]
    (fVals : sparseGridSet D b → R) :
    zapplSeqTransform (fun k ↦ (evalMatrix1D (φ k) (r k))⁻¹) fVals =
      (sparseCollocMatrix φ r)⁻¹ *ᵥ fVals := by
  ext i
  rw [zapplSeqTransform_eq_of_isLowerTriangular _
    (fun k ↦ evalMatrix1D_inv_isLowerTriangular (φ k) (r k) (hZAPPL k)),
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sparseCollocMatrix_inv_apply φ r hZAPPL i a]

/-- **End-to-end sparse-grid interpolation via sequential summation**: extending the coefficients
produced by `zapplSeqTransform` by zero outside `sparseGridSet D b` yields an interpolant
`tensorInterp` that reproduces `f` at every sparse grid point `r_a` (`a ∈ sparseGridSet D b`). -/
theorem tensorInterp_zapplSeqTransform_eval_node {X : Fin D → Type*}
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (hZAPPL : ∀ k : Fin D, IsZAPPL (φ k) (r k))
    [∀ k, Invertible (evalMatrix1D (φ k) (r k))]
    [Invertible (sparseCollocMatrix φ r)]
    (f : (∀ k : Fin D, X k) → R)
    {a : Fin D → Fin (b + 1)} (ha : a ∈ sparseGridSet D b) :
    tensorInterp φ (sparseGridSet D b)
        (fun i ↦ if hi : i ∈ sparseGridSet D b then
          zapplSeqTransform (fun k ↦ (evalMatrix1D (φ k) (r k))⁻¹)
            (fun c : sparseGridSet D b ↦ f (fun k ↦ r k (c.1 k))) ⟨i, hi⟩ else 0)
        (fun k ↦ r k (a k)) =
      f (fun k ↦ r k (a k)) := by
  let fVals : sparseGridSet D b → R := fun c ↦ f (fun k ↦ r k (c.1 k))
  let C : (Fin D → Fin (b + 1)) → R := fun i ↦
    if hi : i ∈ sparseGridSet D b then
      zapplSeqTransform (fun k ↦ (evalMatrix1D (φ k) (r k))⁻¹) fVals ⟨i, hi⟩
    else 0
  have hC : ∀ i : sparseGridSet D b, C i.1 = ((sparseCollocMatrix φ r)⁻¹ *ᵥ fVals) i := by
    intro i
    simp only [C, i.2, ↓reduceDIte]
    exact congrFun (zapplSeqTransform_eq_inv_mulVec φ r hZAPPL fVals) i
  exact (tensorInterp_eq_iff_eq_inv_mulVec φ r C f).mpr hC a ha

end ZAPPLSeqTransform

end Papers.arxiv_2110_00856
