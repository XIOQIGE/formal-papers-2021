module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Alizadeh, S. P. Glasby, Cheryl E.
   Praeger, "Sequences of linear codes where the rate times distance grows rapidly",
   arXiv:2110.01277 (v1), https://arxiv.org/abs/2110.01277. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The Recursive Matrix Family $\mathcal{A}_i$ and $\mathcal{B}_i$

This module constructs the square matrices `matA F i : Matrix (Fin (2 * i)) (Fin (2 * i)) F`
and rectangular matrices `matB F i : Matrix (Fin 2) (Fin (2 * i)) F`, proves `det (matA F i) = 1`,
and computes the Hamming weights and partial sums of the columns of `matA F i`.

## Main declarations

* `Papers.arxiv_2110_01277.matB` and `Papers.arxiv_2110_01277.matA`: the recursive matrix
  families $\mathcal{B}_i$ and $\mathcal{A}_i$.
* `Papers.arxiv_2110_01277.matB_block_apply`, `Papers.arxiv_2110_01277.matB_apply`,
  `Papers.arxiv_2110_01277.matB_transpose_mul_matA_one_mul_matB`,
  `Papers.arxiv_2110_01277.matB_transpose_mul_matA_one_inv_mul_matB`, and
  `Papers.arxiv_2110_01277.det_matA`: block-repetition, entry, null-product, and determinant
  identities for $\mathcal{B}_i$ and $\mathcal{A}_i$.
* `Papers.arxiv_2110_01277.hammingNorm_matA_col`,
  `Papers.arxiv_2110_01277.matA_col_pair_add`,
  `Papers.arxiv_2110_01277.sum_matA_col_init`, and
  `Papers.arxiv_2110_01277.hammingNorm_sum_matA_col_init`: column Hamming weights and column-sum
  identities for $\mathcal{A}_i$.

## Source correspondence

* Section 4.1, `Definition \ref{deff}` (`main.tex:443-472`, `arXiv:2110.01277v1`): `matA`, `matB`.
* Section 4.1, `Lemma \ref{lem:mx1}` (`main.tex:476-518`, `arXiv:2110.01277v1`):
  `matB_block_apply`, `matB_apply`, `matB_transpose_mul_matA_one_mul_matB`,
  `matB_transpose_mul_matA_one_inv_mul_matB`, `det_matA`.
* Section 4.1, `Lemma \ref{lem:mx2}` (`main.tex:523-578`, `arXiv:2110.01277v1`):
  `hammingNorm_matA_col`, `matA_col_pair_add`, `sum_matA_col_init`,
  `hammingNorm_sum_matA_col_init`.

## Formalization Notes

Lemma `lem:mx1`(a) (`main.tex:479, 485`) writes
$\mathcal{B}_i^T \mathcal{A}_1 \mathcal{B}_i = 0_{2 \times 2}$, whereas
$\mathcal{B}_i \in \mathbb{F}^{2 \times 2i}$ gives product shape $(2i) \times (2i)$
(`0_{2i \times 2i}`, with `2 * i ≠ 2` for `i ≥ 2`; see `matB_mul_size_ne_two`), matching the
$(2, 2)$-block in the proof of Lemma `lem:mx1`(b) (`main.tex:500`).
-/

public section

namespace Papers.arxiv_2110_01277

open Matrix

/-- Canonical equivalence splitting `Fin (2 * (i + 1))` into the leading `Fin 2` block and the
trailing `Fin (2 * i)` block. -/
def twoSumEquiv (i : ℕ) : Fin 2 ⊕ Fin (2 * i) ≃ Fin (2 * (i + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp]
theorem twoSumEquiv_inl (i : ℕ) (a : Fin 2) :
    (twoSumEquiv i (Sum.inl a)).1 = a.1 := by
  simp [twoSumEquiv]

@[simp]
theorem twoSumEquiv_inr (i : ℕ) (b : Fin (2 * i)) :
    (twoSumEquiv i (Sum.inr b)).1 = 2 + b.1 := by
  simp [twoSumEquiv]
  omega

@[simp]
theorem twoSumEquiv_symm_of_lt (i : ℕ) {r : Fin (2 * (i + 1))} (hr : r.1 < 2) :
    (twoSumEquiv i).symm r = Sum.inl ⟨r.1, hr⟩ := by
  apply (twoSumEquiv i).injective
  ext
  simp

@[simp]
theorem twoSumEquiv_symm_of_ge (i : ℕ) {r : Fin (2 * (i + 1))} (hr : 2 ≤ r.1) :
    (twoSumEquiv i).symm r = Sum.inr ⟨r.1 - 2, by omega⟩ := by
  apply (twoSumEquiv i).injective
  ext
  simp [Nat.add_sub_cancel' hr]

/-- The `2 × (2 * i)` matrix `matB F i` over `F`, with `matB F 1 = [[1, -1], [-1, 1]]` and
`matB F (i + 1) = [matB F 1 | matB F i]` for `1 ≤ i` (and the empty `2 × 0` matrix at `i = 0`). -/
def matB (F : Type*) [Ring F] : (i : ℕ) → Matrix (Fin 2) (Fin (2 * i)) F
  | 0 => 0
  | 1 => Matrix.of fun a b : Fin 2 ↦ (-1 : F) ^ (a.1 + b.1)
  | i + 2 =>
      (Matrix.fromCols (matB F 1) (matB F (i + 1))).reindex (Equiv.refl (Fin 2))
        (twoSumEquiv (i + 1))

/-- The `(2 * i) × (2 * i)` matrix `matA F i` over `F`, with `matA F 1 = [[0, -1], [1, 0]]` and
`matA F (i + 1) = [[matA F 1, matB F i], [-(matB F i)ᵀ, matA F i]]` for `1 ≤ i`. -/
def matA (F : Type*) [Ring F] : (i : ℕ) → Matrix (Fin (2 * i)) (Fin (2 * i)) F
  | 0 => 0
  | 1 => Matrix.of fun a b : Fin 2 ↦ if a = b then 0 else if a = 0 then -1 else 1
  | i + 2 =>
      (Matrix.fromBlocks (matA F 1) (matB F (i + 1)) (-(matB F (i + 1))ᵀ)
        (matA F (i + 1))).reindex (twoSumEquiv (i + 1)) (twoSumEquiv (i + 1))

section MatrixLemmas

variable {F : Type*} [CommRing F]

@[simp]
theorem matB_one_apply (a b : Fin 2) :
    matB F 1 a b = (-1 : F) ^ (a.1 + b.1) := by
  unfold matB
  rfl

@[simp]
theorem matA_one_apply (a b : Fin 2) :
    matA F 1 a b = if a = b then 0 else if a = 0 then -1 else 1 := by
  unfold matA
  rfl

/-- Recursive column-block decomposition `matB F (i + 1) = [matB F 1 | matB F i]` for `1 ≤ i`. -/
theorem matB_succ (i : ℕ) (hi : 1 ≤ i) :
    matB F (i + 1) =
      (Matrix.fromCols (matB F 1) (matB F i)).reindex (Equiv.refl (Fin 2)) (twoSumEquiv i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rcases m with _ | m
  · conv_lhs => unfold matB
  · conv_lhs => unfold matB

/-- Recursive `2 × 2` block decomposition of `matA F (i + 1)` for `1 ≤ i`. -/
theorem matA_succ (i : ℕ) (hi : 1 ≤ i) :
    matA F (i + 1) =
      (Matrix.fromBlocks (matA F 1) (matB F i) (-(matB F i)ᵀ) (matA F i)).reindex
        (twoSumEquiv i) (twoSumEquiv i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rcases m with _ | m
  · conv_lhs => unfold matA
  · conv_lhs => unfold matA

/-- Entry formula `matB F i a b = (-1) ^ (a + b)` for `1 ≤ i`. -/
theorem matB_apply {i : ℕ} (hi : 1 ≤ i) (a : Fin 2) (b : Fin (2 * i)) :
    matB F i a b = (-1 : F) ^ (a.1 + b.1) := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm : 1 ≤ m + 1 := Nat.succ_pos m
      rw [matB_succ (m + 1) hm]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
        id_eq]
      by_cases hb : b.1 < 2
      · rw [twoSumEquiv_symm_of_lt (m + 1) hb]
        simp [Matrix.fromCols_apply_inl]
      · have hb2 : 2 ≤ b.1 := by omega
        rw [twoSumEquiv_symm_of_ge (m + 1) hb2, Matrix.fromCols_apply_inr, ih hm]
        have hexp : a.1 + b.1 = a.1 + (b.1 - 2) + 2 := by omega
        rw [hexp, pow_add _ (a.1 + (b.1 - 2)) 2, pow_add]
        norm_num

/-- Horizontal repetition structure `matB F i = [matB F 1 ... matB F 1]`: each `2 × 2` column block
of `matB F i` equals `matB F 1`. -/
theorem matB_block_apply {i : ℕ} (hi : 1 ≤ i) (a : Fin 2) (k : Fin i) (c : Fin 2) :
    matB F i a ⟨2 * k.1 + c.1, by omega⟩ = matB F 1 a c := by
  rw [matB_apply hi, matB_one_apply]
  have hexp : a.1 + (2 * k.1 + c.1) = (a.1 + c.1) + 2 * k.1 := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

/-- `matA F 1 * (-matA F 1) = 1`, so `(matA F 1)⁻¹ = -matA F 1` over any commutative ring. -/
theorem matA_one_mul_neg_matA_one :
    matA F 1 * (-matA F 1) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `(-matA F 1) * matA F 1 = 1`. -/
theorem neg_matA_one_mul_matA_one :
    (-matA F 1) * matA F 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `matA F 1 * matA F 1 = -1`. -/
theorem matA_one_mul_matA_one :
    matA F 1 * matA F 1 = -1 := by
  have h := neg_matA_one_mul_matA_one (F := F)
  rw [Matrix.neg_mul] at h
  exact neg_eq_iff_eq_neg.mp h

/-- `matA F 1` has determinant `1`. -/
@[simp]
theorem det_matA_one : (matA F 1).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- `matA F 1` has nonsingular inverse `-matA F 1`. -/
theorem matA_one_inv : (matA F 1)⁻¹ = -matA F 1 := by
  have hunit : IsUnit (matA F 1).det := by
    rw [det_matA_one]
    exact isUnit_one
  calc
    (matA F 1)⁻¹ = (-matA F 1 * matA F 1) * (matA F 1)⁻¹ := by
        rw [neg_matA_one_mul_matA_one, Matrix.one_mul]
    _ = -matA F 1 * (matA F 1 * (matA F 1)⁻¹) := Matrix.mul_assoc _ _ _
    _ = -matA F 1 := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]

/-- For `1 ≤ i`, `(matB F i)ᵀ * matA F 1 * matB F i = 0` as a `(2 * i) × (2 * i)` matrix. -/
theorem matB_transpose_mul_matA_one_mul_matB {i : ℕ} (hi : 1 ≤ i) :
    (matB F i)ᵀ * matA F 1 * matB F i = 0 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, matB_apply hi,
    matA_one_apply, Fin.sum_univ_two]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add]
  simp only [↓reduceIte, mul_zero, Fin.isValue, one_ne_zero, mul_one, zero_add, zero_ne_one,
    mul_neg, add_zero, neg_mul]
  have hp1 : (-1 : F) ^ (1 + u.1) = -((-1 : F) ^ u.1) := by rw [pow_add]; ring
  have hp2 : (-1 : F) ^ (1 + v.1) = -((-1 : F) ^ v.1) := by rw [pow_add]; ring
  rw [hp1, hp2]
  ring

/-- For `1 ≤ i`, `(matB F i)ᵀ * (matA F 1)⁻¹ * matB F i = 0` as a `(2 * i) × (2 * i)` matrix. -/
theorem matB_transpose_mul_matA_one_inv_mul_matB {i : ℕ} (hi : 1 ≤ i) :
    (matB F i)ᵀ * (matA F 1)⁻¹ * matB F i = 0 := by
  rw [matA_one_inv]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero]
  exact matB_transpose_mul_matA_one_mul_matB hi

/-- For `2 ≤ i`, the index size `2 * i` of `(matB F i)ᵀ * matA F 1 * matB F i` is distinct from
`2`, so the product is `(2 * i) × (2 * i)` rather than `2 × 2`. -/
theorem matB_mul_size_ne_two {i : ℕ} (hi : 2 ≤ i) :
    Fintype.card (Fin (2 * i)) ≠ Fintype.card (Fin 2) := by
  rw [Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `1 ≤ i`, `det (matA F i) = 1`. -/
theorem det_matA {i : ℕ} (hi : 1 ≤ i) : (matA F i).det = 1 := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact det_matA_one
    · have hm : 1 ≤ m + 1 := Nat.succ_pos m
      rw [matA_succ (m + 1) hm, Matrix.det_reindex_self]
      let M : Matrix (Fin 2 ⊕ Fin (2 * (m + 1))) (Fin 2 ⊕ Fin (2 * (m + 1))) F :=
        Matrix.fromBlocks (matA F 1) (matB F (m + 1)) (-(matB F (m + 1))ᵀ) (matA F (m + 1))
      let U : Matrix (Fin 2 ⊕ Fin (2 * (m + 1))) (Fin 2 ⊕ Fin (2 * (m + 1))) F :=
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) (matA F 1 * matB F (m + 1))
          0 (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F)
      have hU : U.det = 1 := by
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
      have hMU : M * U =
          Matrix.fromBlocks (matA F 1) 0 (-(matB F (m + 1))ᵀ) (matA F (m + 1)) := by
        dsimp only [M, U]
        rw [Matrix.fromBlocks_multiply]
        congr 1
        · simp [Matrix.mul_zero, add_zero]
        · rw [Matrix.mul_one, ← Matrix.mul_assoc, matA_one_mul_matA_one]
          simp
        · simp [Matrix.mul_zero, add_zero]
        · rw [Matrix.mul_one, Matrix.neg_mul, ← Matrix.mul_assoc,
            matB_transpose_mul_matA_one_mul_matB hm, neg_zero, zero_add]
      calc
        M.det = M.det * U.det := by rw [hU, mul_one]
        _ = (M * U).det := (Matrix.det_mul M U).symm
        _ = (matA F 1).det * (matA F (m + 1)).det := by
            rw [hMU, Matrix.det_fromBlocks_zero₁₂]
        _ = 1 := by rw [det_matA_one, ih hm, mul_one]

/-- Diagonal entries of `A_i` are `0`. -/
theorem matA_diag {i : ℕ} (hi : 1 ≤ i) (r : Fin (2 * i)) :
    matA F i r r = 0 := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm : 1 ≤ m + 1 := Nat.succ_pos m
      rw [matA_succ (m + 1) hm, Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases hr : r.1 < 2
      · rw [twoSumEquiv_symm_of_lt (m + 1) hr, Matrix.fromBlocks_apply₁₁]
        simp
      · have hr2 : 2 ≤ r.1 := by omega
        rw [twoSumEquiv_symm_of_ge (m + 1) hr2, Matrix.fromBlocks_apply₂₂]
        exact ih hm ⟨r.1 - 2, by omega⟩

private lemma neg_one_pow_ne_zero [Nontrivial F] (k : ℕ) : (-1 : F) ^ k ≠ 0 := by
  intro hk
  have hsq : ((-1 : F) ^ k) * ((-1 : F) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hk, zero_mul] at hsq
  exact zero_ne_one hsq

/-- Off-diagonal entries of `A_i` are `±1`, hence nonzero whenever `Nontrivial F`. -/
theorem matA_ne_zero_of_ne [Nontrivial F] {i : ℕ} (hi : 1 ≤ i) {r c : Fin (2 * i)}
    (hrc : r ≠ c) : matA F i r c ≠ 0 := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · fin_cases r <;> fin_cases c
      · exact absurd rfl hrc
      · simp
      · simp
      · exact absurd rfl hrc
    · have hm : 1 ≤ m + 1 := Nat.succ_pos m
      rw [matA_succ (m + 1) hm, Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases hr : r.1 < 2 <;> by_cases hc : c.1 < 2
      · rw [twoSumEquiv_symm_of_lt (m + 1) hr, twoSumEquiv_symm_of_lt (m + 1) hc,
          Matrix.fromBlocks_apply₁₁]
        have hne : (⟨r.1, hr⟩ : Fin 2) ≠ ⟨c.1, hc⟩ := fun h ↦
          hrc (Fin.ext (by simpa using congrArg Fin.val h))
        simp only [matA_one_apply, hne, ↓reduceIte]
        split_ifs <;> simp
      · have hc2 : 2 ≤ c.1 := by omega
        rw [twoSumEquiv_symm_of_lt (m + 1) hr, twoSumEquiv_symm_of_ge (m + 1) hc2,
          Matrix.fromBlocks_apply₁₂, matB_apply hm]
        exact neg_one_pow_ne_zero _
      · have hr2 : 2 ≤ r.1 := by omega
        rw [twoSumEquiv_symm_of_ge (m + 1) hr2, twoSumEquiv_symm_of_lt (m + 1) hc,
          Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply, matB_apply hm]
        exact neg_ne_zero.mpr (neg_one_pow_ne_zero _)
      · have hr2 : 2 ≤ r.1 := by omega
        have hc2 : 2 ≤ c.1 := by omega
        rw [twoSumEquiv_symm_of_ge (m + 1) hr2, twoSumEquiv_symm_of_ge (m + 1) hc2,
          Matrix.fromBlocks_apply₂₂]
        have hne : (⟨r.1 - 2, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨c.1 - 2, by omega⟩ := by
          intro h
          apply hrc
          ext
          have := congrArg Fin.val h
          dsimp at this
          omega
        exact ih hm hne

/-- An entry `(r, c)` of `A_i` is zero iff `r = c` (when `Nontrivial F` and `1 ≤ i`). -/
theorem matA_eq_zero_iff [Nontrivial F] {i : ℕ} (hi : 1 ≤ i) (r c : Fin (2 * i)) :
    matA F i r c = 0 ↔ r = c :=
  ⟨fun h ↦ by_contra fun hne ↦ matA_ne_zero_of_ne hi hne h, fun h ↦ h ▸ matA_diag hi r⟩

/-- Every column of `matA F i` (`1 ≤ i`) has Hamming weight `2 * i - 1` when `Nontrivial F`. -/
theorem hammingNorm_matA_col [Nontrivial F] [DecidableEq F] {i : ℕ} (hi : 1 ≤ i)
    (j : Fin (2 * i)) :
    hammingNorm (fun r ↦ matA F i r j) = 2 * i - 1 := by
  rw [hammingNorm]
  have hfilt : (Finset.univ.filter fun r : Fin (2 * i) ↦ matA F i r j ≠ 0) =
      Finset.univ.erase j := by
    ext r
    simp [matA_eq_zero_iff hi]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ i` and `j : Fin i`, the sum of columns `2 * j` and `2 * j + 1` of `matA F i` has `-1`
at coordinate `2 * j`, `1` at coordinate `2 * j + 1`, and `0` elsewhere. -/
theorem matA_col_pair_add {i : ℕ} (hi : 1 ≤ i) (j : Fin i) :
    (fun r ↦ matA F i r ⟨2 * j.1, by omega⟩) +
      (fun r ↦ matA F i r ⟨2 * j.1 + 1, by omega⟩) =
      fun r ↦ if r.1 = 2 * j.1 then -1 else if r.1 = 2 * j.1 + 1 then 1 else 0 := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      ext r
      fin_cases r <;> simp
    · have hm : 1 ≤ m + 1 := Nat.succ_pos m
      ext r
      simp only [Pi.add_apply]
      rw [matA_succ (m + 1) hm]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases hj0 : j.1 = 0
      · have hlt0 : (⟨2 * j.1, by omega⟩ : Fin (2 * (m + 2))).1 < 2 := by dsimp; omega
        have hlt1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * (m + 2))).1 < 2 := by dsimp; omega
        rw [twoSumEquiv_symm_of_lt (m + 1) hlt0, twoSumEquiv_symm_of_lt (m + 1) hlt1]
        by_cases hr : r.1 < 2
        · rw [twoSumEquiv_symm_of_lt (m + 1) hr, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₁]
          rcases (show r.1 = 0 ∨ r.1 = 1 by omega) with h0 | h1
          · simp [hj0, h0]
          · simp [hj0, h1]
        · have hr2 : 2 ≤ r.1 := by omega
          rw [twoSumEquiv_symm_of_ge (m + 1) hr2, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.neg_apply,
            Matrix.transpose_apply, Matrix.transpose_apply, matB_apply hm, matB_apply hm]
          simp only [hj0, mul_zero, zero_add]
          have hpow : (-1 : F) ^ (1 + (r.1 - 2)) = -((-1 : F) ^ (r.1 - 2)) := by
            rw [pow_add]
            ring
          rw [hpow, add_neg_cancel]
          have hne0 : r ≠ 0 := Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
          have hne1 : r.1 ≠ 1 := by omega
          simp [hne0, hne1]
      · have hjge : 2 ≤ (⟨2 * j.1, by omega⟩ : Fin (2 * (m + 2))).1 := by dsimp; omega
        have hjge1 : 2 ≤ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * (m + 2))).1 := by dsimp; omega
        rw [twoSumEquiv_symm_of_ge (m + 1) hjge, twoSumEquiv_symm_of_ge (m + 1) hjge1]
        by_cases hr : r.1 < 2
        · rw [twoSumEquiv_symm_of_lt (m + 1) hr, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₁₂, matB_apply hm, matB_apply hm]
          have hpow : (-1 : F) ^ (r.1 + (2 * j.1 + 1 - 2)) =
              -((-1 : F) ^ (r.1 + (2 * j.1 - 2))) := by
            rw [show r.1 + (2 * j.1 + 1 - 2) = (r.1 + (2 * j.1 - 2)) + 1 by omega, pow_add]
            ring
          rw [hpow, add_neg_cancel]
          have hne0 : r.1 ≠ 2 * j.1 := by omega
          have hne1 : r.1 ≠ 2 * j.1 + 1 := by omega
          simp [hne0, hne1]
        · have hr2 : 2 ≤ r.1 := by omega
          rw [twoSumEquiv_symm_of_ge (m + 1) hr2, Matrix.fromBlocks_apply₂₂,
            Matrix.fromBlocks_apply₂₂]
          let j' : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
          have hih := congrFun (ih hm j') ⟨r.1 - 2, by omega⟩
          simp only [Pi.add_apply] at hih
          have hidx0 : (⟨2 * j'.1, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * j.1 - 2, by omega⟩ :=
            Fin.ext (by dsimp [j']; omega)
          have hidx1 : (⟨2 * j'.1 + 1, by omega⟩ : Fin (2 * (m + 1))) =
              ⟨2 * j.1 + 1 - 2, by omega⟩ :=
            Fin.ext (by dsimp [j']; omega)
          rw [hidx0, hidx1] at hih
          rw [hih]
          have h1 : (r.1 - 2 = 2 * j'.1) ↔ (r.1 = 2 * j.1) := by dsimp [j']; omega
          have h2 : (r.1 - 2 = 2 * j'.1 + 1) ↔ (r.1 = 2 * j.1 + 1) := by dsimp [j']; omega
          simp [h1, h2]

/-- For `1 ≤ i`, the sum of the first `2 * i - 1` columns of `matA F i` equals
`Pi.single ⟨2 * i - 1, _⟩ 1`. -/
theorem sum_matA_col_init {i : ℕ} (hi : 1 ≤ i) :
    (∑ j : Fin (2 * i - 1), fun r ↦ matA F i r ⟨j.1, by omega⟩) =
      Pi.single ⟨2 * i - 1, by omega⟩ (1 : F) := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · ext r
      fin_cases r <;> simp
    · have hm : 1 ≤ m + 1 := Nat.succ_pos m
      have heq_sum :
          (∑ j : Fin (2 * (m + 2) - 1), fun r ↦ matA F (m + 2) r ⟨j.1, by omega⟩) =
            ((fun r ↦ matA F (m + 2) r ⟨0, by omega⟩) +
              (fun r ↦ matA F (m + 2) r ⟨1, by omega⟩)) +
            ∑ l : Fin (2 * (m + 1) - 1), fun r ↦ matA F (m + 2) r ⟨l.1 + 2, by omega⟩ := by
        have hsplit : 2 * (m + 2) - 1 = 2 + (2 * (m + 1) - 1) := by omega
        ext r
        simp only [Finset.sum_apply, Pi.add_apply]
        let e : Fin 2 ⊕ Fin (2 * (m + 1) - 1) ≃ Fin (2 * (m + 2) - 1) :=
          finSumFinEquiv.trans (finCongr hsplit.symm)
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_two]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hval : (⟨(e (Sum.inr l)).1, by omega⟩ : Fin (2 * (m + 2))) = ⟨l.1 + 2, by omega⟩ :=
          Fin.ext (by simp [e])
        rw [hval]
      rw [heq_sum]
      have hpair := matA_col_pair_add (F := F) (show 1 ≤ m + 2 by omega) ⟨0, by omega⟩
      simp only [mul_zero, zero_add] at hpair
      ext r
      simp only [Pi.add_apply, Finset.sum_apply]
      have hpair_r := congrFun hpair r
      simp only [Pi.add_apply] at hpair_r
      rw [hpair_r]
      by_cases hr : r.1 < 2
      · have htail :
            (∑ l : Fin (2 * (m + 1) - 1), matA F (m + 2) r ⟨l.1 + 2, by omega⟩) =
              ∑ l : Fin (2 * (m + 1) - 1), (-1 : F) ^ (r.1 + l.1) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [matA_succ (m + 1) hm, Matrix.reindex_apply, Matrix.submatrix_apply,
            twoSumEquiv_symm_of_lt (m + 1) hr,
            twoSumEquiv_symm_of_ge (m + 1) (r := ⟨l.1 + 2, by omega⟩) (by dsimp; omega),
            Matrix.fromBlocks_apply₁₂, matB_apply hm]
          simp
        rw [htail]
        have hsum_alt :
            (∑ l : Fin (2 * (m + 1) - 1), (-1 : F) ^ (r.1 + l.1)) = (-1 : F) ^ r.1 := by
          have hs : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          let e' : Fin (2 * m + 1) ≃ Fin (2 * (m + 1) - 1) := finCongr hs.symm
          rw [← Equiv.sum_comp e', Fin.sum_univ_castSucc]
          have hcancel : (∑ k : Fin (2 * m), (-1 : F) ^ (r.1 + (e' k.castSucc).1)) = 0 := by
            let ep : Fin m × Fin 2 ≃ Fin (2 * m) :=
              finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
            rw [← Equiv.sum_comp ep]
            simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have h0 : (e' (ep (k, 0)).castSucc).1 = 2 * k.1 := by
              simp [e', ep, finProdFinEquiv]
            have h1 : (e' (ep (k, 1)).castSucc).1 = 2 * k.1 + 1 := by
              simp [e', ep, finProdFinEquiv]
              omega
            rw [h0, h1, show r.1 + (2 * k.1 + 1) = (r.1 + 2 * k.1) + 1 by omega, pow_add]
            ring
          rw [hcancel, zero_add]
          have hlast : (e' (Fin.last (2 * m))).1 = 2 * m := by simp [e']
          rw [hlast, show r.1 + 2 * m = 2 * m + r.1 by omega, pow_add, pow_mul]
          norm_num
        rw [hsum_alt]
        have hne : r ≠ ⟨2 * (m + 2) - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        rcases (show r.1 = 0 ∨ r.1 = 1 by omega) with h0 | h1
        · simp [hne, h0]
        · simp [hne, h1]
      · have hr2 : 2 ≤ r.1 := by omega
        have htail :
            (∑ l : Fin (2 * (m + 1) - 1), matA F (m + 2) r ⟨l.1 + 2, by omega⟩) =
              ∑ l : Fin (2 * (m + 1) - 1), matA F (m + 1) ⟨r.1 - 2, by omega⟩ ⟨l.1, by omega⟩ := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [matA_succ (m + 1) hm, Matrix.reindex_apply, Matrix.submatrix_apply,
            twoSumEquiv_symm_of_ge (m + 1) hr2,
            twoSumEquiv_symm_of_ge (m + 1) (r := ⟨l.1 + 2, by omega⟩) (by dsimp; omega),
            Matrix.fromBlocks_apply₂₂]
          simp
        rw [htail]
        have hih_r := congrFun (ih hm) ⟨r.1 - 2, by omega⟩
        simp only [Finset.sum_apply] at hih_r
        rw [hih_r]
        have hne0 : r.1 ≠ 0 := by omega
        have hne1 : r.1 ≠ 1 := by omega
        simp only [hne0, ↓reduceIte, hne1, zero_add, Pi.single_apply]
        have heq_idx :
            ((⟨r.1 - 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (m + 1) - 1, by omega⟩) ↔
              r = ⟨2 * (m + 2) - 1, by omega⟩ := by
          simp only [Fin.ext_iff]
          omega
        simp [heq_idx]

/-- For `1 ≤ i` and `Nontrivial F`, the sum of the first `2 * i - 1` columns of `matA F i` has
Hamming weight `1`. -/
theorem hammingNorm_sum_matA_col_init [Nontrivial F] [DecidableEq F] {i : ℕ} (hi : 1 ≤ i) :
    hammingNorm (∑ j : Fin (2 * i - 1), fun r ↦ matA F i r ⟨j.1, by omega⟩) = 1 := by
  rw [sum_matA_col_init hi, hammingNorm]
  have hfilt : (Finset.univ.filter fun r : Fin (2 * i) ↦
      (Pi.single (⟨2 * i - 1, by omega⟩ : Fin (2 * i)) (1 : F) : Fin (2 * i) → F) r ≠ 0) =
      {⟨2 * i - 1, by omega⟩} := by
    ext r
    simp [Pi.single_apply, eq_comm]
  rw [hfilt, Finset.card_singleton]

end MatrixLemmas

end Papers.arxiv_2110_01277
