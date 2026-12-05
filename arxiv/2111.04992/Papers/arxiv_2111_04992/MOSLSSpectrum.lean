/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Sho Suda, Akane Urano,
   "Mutually orthogonal Sudoku Latin squares and their graphs", arXiv:2111.04992,
   https://arxiv.org/abs/2111.04992, DOI: https://doi.org/10.1007/s00373-023-02718-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04992.MOSLSGraph

import Mathlib.Tactic.FinCases

/-!
# Spectra of MOSLS Graphs and Block-Permutational Commutation

This module completes the formalization of Section 3.2 of `arXiv:2111.04992` (S. Kubota, S. Suda,
and A. Urano, *Mutually orthogonal Sudoku Latin squares and their graphs*):

1. **Spectral decomposition of `moslsB`**: explicit orthogonal symmetric idempotent projections
   `moslsBProj q r j` (`F₁..F₄`) and eigenvalues `moslsBEig q r j`, yielding
   `spectrumMultiset_moslsB`.
2. **Sufficient and single-square converse commutation criterion (`\label{lem:1}`)**:
   block-diagonalization characterization of `Commute M (moslsB q r)`, `lem:1`
   (`commute_molsAdjMatrixFinset_moslsB`), the block-permutational corollary
   (`commute_molsAdjMatrix_moslsB_of_isBlockPermutational`), and the single-square equivalence
   `commute_molsSingletonAdjMatrix_moslsB_iff` (`Commute ↔ IsBlockPermutational`).
3. **MOSLS upper bound and spectrum (`\label{thm:ev1}`)**: `card_le_mul_sub_max_of_mosls`
   (`f ≤ q * r - max q r` for `2 ≤ q, 2 ≤ r`) and `spectrumMultiset_moslsGraph_of_commute`
   (alongside `spectrumMultiset_moslsGraph_of_isBlockPermutational`).
4. **Explicit examples**: order-`4` type-`(2, 2)` `f = 2` MOSLS graph (`main.tex:431-473`) and
   order-`6` type-`(2, 3)` Sudoku Latin square (`main.tex:475-493`).

## Main declarations

- `moslsBBlockProj`, `moslsBProj`, `moslsBEig`,
  `spectral_decomp_moslsB`, `spectrumMultiset_moslsB`:
  orthogonal spectral projections and spectrum of `moslsB q r`.
- `molsRookAdjMatrix`, `commute_molsAdjMatrixFinset_moslsB`,
  `commute_molsAdjMatrix_moslsB_of_isBlockPermutational`,
  `commute_molsSingletonAdjMatrix_moslsB_iff`:
  block-comparison criterion (`\label{lem:1}`) and single-square converse.
- `card_le_mul_sub_max_of_mosls`: sharp bound `f ≤ q * r - max q r` (`2 ≤ q, r`).
- `spectrumMultiset_moslsGraph_of_commute`,
  `spectrumMultiset_moslsGraph_of_isBlockPermutational`:
  explicit MOSLS spectrum theorem (`\label{thm:ev1}`).
- `orderFourMosls`, `spectrumMultiset_moslsGraph_orderFour`,
  `orderSixTable`, `orderSixSudoku`,
  `spectrumMultiset_moslsGraph_orderSix`:
  Section 3.2 order-`4` and order-`6` examples.

## Source correspondence

Corresponds to `main.tex`, Section 3.2:
- Commutation criterion (`\label{lem:1}`, `main.tex:329-337`):
  `commute_molsAdjMatrixFinset_moslsB`,
  `commute_molsAdjMatrix_moslsB_of_isBlockPermutational`,
  `commute_molsSingletonAdjMatrix_moslsB_iff`.
- Commuting MOSLS spectrum (`\label{thm:ev1}`, `main.tex:363-373`):
  `spectrumMultiset_moslsGraph_of_commute`,
  `spectrumMultiset_moslsGraph_of_isBlockPermutational`.
- Order-`4` `f = 2` example (`main.tex:431-473`):
  `orderFourMosls`, `spectrumMultiset_moslsGraph_orderFour`.
- Order-`6` type-`(2, 3)` example (`main.tex:475-493`):
  `orderSixSudoku`, `spectrumMultiset_moslsGraph_orderSix`.

## Formalization notes

In `\label{lem:1}` and `main.tex:295-304`, same-column-block pairs `i ≠ k, j = ℓ` carry
column-adjacency `J_q ⊗ I_r` rather than `I_q ⊗ J_r`.
-/

@[expose] public section

open scoped Kronecker _root_.Matrix Polynomial

namespace Papers.arxiv_2111_04992

open SimpleGraph _root_.Matrix LatinSquare

private lemma trace_reindex {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (A : Matrix α α R) : (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma kronecker_sum {α β κ R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix α α R) (s : Finset κ) (B : κ → Matrix β β R) :
    A ⊗ₖ (∑ j ∈ s, B j) = ∑ j ∈ s, (A ⊗ₖ B j) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private lemma fin_ne_zero_of_inhabited {n : ℕ} (a : Fin n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero a.val (h ▸ a.isLt)).ne'

private lemma allOnes_sub_one_eq_proj_add_perp (n : ℕ) :
    allOnes (Fin n) ℝ - 1 =
      ((n : ℝ) - 1) • allOnesProj n + (-1 : ℝ) • allOnesPerp n := by
  ext a b
  have hn : (n : ℝ) ≠ 0 := fin_ne_zero_of_inhabited a
  by_cases hab : a = b <;>
    simp [allOnesProj_apply, allOnesPerp_def, hab] <;>
    field_simp [hn] <;> ring

/-! ### 1. Spectral Projections and Spectrum of `moslsB` -/

section MoslsBProjections

/-- Single-block orthogonal spectral projections `K₁..K₄` of `moslsBlockKernel q r` on
`Fin q × Fin r`: `P_q ⊗ P_r`, `P_q⊥ ⊗ P_r⊥`, `P_q ⊗ P_r⊥`, `P_q⊥ ⊗ P_r`. -/
noncomputable def moslsBBlockProj (q r : ℕ) :
    Fin 4 → Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ
  | 0 => allOnesProj q ⊗ₖ allOnesProj r
  | 1 => allOnesPerp q ⊗ₖ allOnesPerp r
  | 2 => allOnesProj q ⊗ₖ allOnesPerp r
  | 3 => allOnesPerp q ⊗ₖ allOnesProj r

/-- Definitional expansion of `moslsBBlockProj`. -/
theorem moslsBBlockProj_def (q r : ℕ) :
    moslsBBlockProj q r = ![allOnesProj q ⊗ₖ allOnesProj r,
      allOnesPerp q ⊗ₖ allOnesPerp r,
      allOnesProj q ⊗ₖ allOnesPerp r,
      allOnesPerp q ⊗ₖ allOnesProj r] := by
  funext j; fin_cases j <;> rfl

/-- Full-space orthogonal spectral projections `F₁..F₄` of `moslsB q r`. -/
noncomputable def moslsBProj (q r : ℕ) (j : Fin 4) :
    Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
  Matrix.reindex (sudokuBlockCoordEquiv q r) (sudokuBlockCoordEquiv q r)
    ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r j)

/-- Definitional expansion of `moslsBProj`. -/
theorem moslsBProj_def (q r : ℕ) (j : Fin 4) :
    moslsBProj q r j = Matrix.reindex (sudokuBlockCoordEquiv q r) (sudokuBlockCoordEquiv q r)
      ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r j) := rfl

/-- The four eigenvalues `b₁..b₄` of `moslsB q r`: `(q - 1)(r - 1)`, `1`, `1 - q`, `1 - r`. -/
def moslsBEig (q r : ℕ) : Fin 4 → ℝ
  | 0 => ((q : ℝ) - 1) * ((r : ℝ) - 1)
  | 1 => 1
  | 2 => 1 - (q : ℝ)
  | 3 => 1 - (r : ℝ)

/-- Definitional expansion of `moslsBEig`. -/
theorem moslsBEig_def (q r : ℕ) :
    moslsBEig q r = ![((q : ℝ) - 1) * ((r : ℝ) - 1), 1, 1 - (q : ℝ), 1 - (r : ℝ)] := by
  funext j; fin_cases j <;> rfl

@[simp]
theorem isSymm_moslsBBlockProj (q r : ℕ) (j : Fin 4) : (moslsBBlockProj q r j).IsSymm := by
  fin_cases j <;>
    simp [moslsBBlockProj, Matrix.IsSymm, Matrix.transpose_kronecker]

@[simp]
theorem isSymm_moslsBProj (q r : ℕ) (j : Fin 4) : (moslsBProj q r j).IsSymm := by
  rw [moslsBProj_def, Matrix.IsSymm, Matrix.transpose_reindex,
    Matrix.transpose_kronecker, Matrix.transpose_one, (isSymm_moslsBBlockProj q r j).eq]

@[simp]
theorem moslsBBlockProj_mul_moslsBBlockProj (q r : ℕ) [NeZero q] [NeZero r] (i j : Fin 4) :
    moslsBBlockProj q r i * moslsBBlockProj q r j =
      if i = j then moslsBBlockProj q r i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [moslsBBlockProj, ← Matrix.mul_kronecker_mul]

@[simp]
theorem moslsBProj_mul_moslsBProj (q r : ℕ) [NeZero q] [NeZero r] (i j : Fin 4) :
    moslsBProj q r i * moslsBProj q r j = if i = j then moslsBProj q r i else 0 := by
  let e := sudokuBlockCoordEquiv q r
  have hm :
      ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r i) *
        ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r j) =
      if i = j then
        (1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r i
      else 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, moslsBBlockProj_mul_moslsBBlockProj]
    by_cases hij : i = j <;> simp [hij]
  rw [moslsBProj_def, moslsBProj_def]
  change (Matrix.reindexAlgEquiv ℝ ℝ e) (1 ⊗ₖ moslsBBlockProj q r i) *
      (Matrix.reindexAlgEquiv ℝ ℝ e) (1 ⊗ₖ moslsBBlockProj q r j) =
    if i = j then (Matrix.reindexAlgEquiv ℝ ℝ e) (1 ⊗ₖ moslsBBlockProj q r i) else 0
  rw [← map_mul, hm]
  by_cases hij : i = j <;> simp [hij]

@[simp]
theorem sum_moslsBBlockProj (q r : ℕ) : ∑ j : Fin 4, moslsBBlockProj q r j = 1 := by
  rw [Fin.sum_univ_four]
  simp only [moslsBBlockProj]
  calc
    (allOnesProj q ⊗ₖ allOnesProj r +
        allOnesPerp q ⊗ₖ allOnesPerp r) +
        allOnesProj q ⊗ₖ allOnesPerp r +
        allOnesPerp q ⊗ₖ allOnesProj r
      = (allOnesProj q + allOnesPerp q) ⊗ₖ
          (allOnesProj r + allOnesPerp r) := by
        simp only [Matrix.add_kronecker, Matrix.kronecker_add]; abel
    _ = (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
        rw [allOnesProj_add_allOnesPerp, allOnesProj_add_allOnesPerp]
    _ = 1 := Matrix.one_kronecker_one

@[simp]
theorem sum_moslsBProj (q r : ℕ) : ∑ j : Fin 4, moslsBProj q r j = 1 := by
  let e := sudokuBlockCoordEquiv q r
  have hmap : ∀ j : Fin 4, moslsBProj q r j =
      Matrix.reindexAlgEquiv ℝ ℝ e
        ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r j) :=
    fun _ ↦ rfl
  simp_rw [hmap, ← map_sum]
  rw [← kronecker_sum, sum_moslsBBlockProj, Matrix.one_kronecker_one, map_one]

/-- Spectral decomposition of the single-block kernel `moslsBlockKernel q r`. -/
theorem spectral_decomp_moslsBlockKernel (q r : ℕ) :
    ∑ j : Fin 4, moslsBEig q r j • moslsBBlockProj q r j = moslsBlockKernel q r := by
  rw [moslsBlockKernel_def, allOnes_sub_one_eq_proj_add_perp q,
    allOnes_sub_one_eq_proj_add_perp r, Fin.sum_univ_four]
  ext a b
  simp only [moslsBEig, moslsBBlockProj, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul]
  ring

/-- Spectral decomposition of `moslsB q r`. -/
theorem spectral_decomp_moslsB (q r : ℕ) :
    ∑ j : Fin 4, moslsBEig q r j • moslsBProj q r j = moslsB q r := by
  let e := sudokuBlockCoordEquiv q r
  have hmap : ∀ j : Fin 4, moslsBEig q r j • moslsBProj q r j =
      Matrix.reindexAlgEquiv ℝ ℝ e
        (1 ⊗ₖ (moslsBEig q r j • moslsBBlockProj q r j)) := fun j ↦ by
    change moslsBEig q r j • (Matrix.reindexAlgEquiv ℝ ℝ e) (1 ⊗ₖ moslsBBlockProj q r j) = _
    rw [← map_smul, Matrix.kronecker_smul]
  simp_rw [hmap, ← map_sum]
  rw [← kronecker_sum, spectral_decomp_moslsBlockKernel]
  rfl

/-- Traces of the single-block spectral projections `moslsBBlockProj q r j`. -/
theorem trace_moslsBBlockProj (q r : ℕ) [NeZero q] [NeZero r] (j : Fin 4) :
    (moslsBBlockProj q r j).trace = match j with
      | 0 => 1
      | 1 => ((q : ℝ) - 1) * ((r : ℝ) - 1)
      | 2 => (r : ℝ) - 1
      | 3 => (q : ℝ) - 1 := by
  fin_cases j <;> simp [moslsBBlockProj, Matrix.trace_kronecker]

/-- Traces of the full-space spectral projections `moslsBProj q r j`. -/
theorem trace_moslsBProj (q r : ℕ) [NeZero q] [NeZero r] (j : Fin 4) :
    (moslsBProj q r j).trace = match j with
      | 0 => (q : ℝ) * (r : ℝ)
      | 1 => (q : ℝ) * (r : ℝ) * ((q : ℝ) - 1) * ((r : ℝ) - 1)
      | 2 => (q : ℝ) * (r : ℝ) * ((r : ℝ) - 1)
      | 3 => (q : ℝ) * (r : ℝ) * ((q : ℝ) - 1) := by
  rw [moslsBProj_def, trace_reindex, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, trace_moslsBBlockProj]
  fin_cases j <;> push_cast <;> ring

/-- Exact spectrum multiset of `moslsB q r` (`main.tex:381`) for positive `q, r`. -/
theorem spectrumMultiset_moslsB {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (moslsB q r).charpoly.roots =
      Multiset.replicate (q * r) (((q : ℝ) - 1) * ((r : ℝ) - 1)) +
      Multiset.replicate (q * (q - 1) * r * (r - 1)) 1 +
      Multiset.replicate (q * r * (r - 1)) (1 - (q : ℝ)) +
      Multiset.replicate (q * (q - 1) * r) (1 - (r : ℝ)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨m, hm_tr, hroots⟩ := roots_charpoly_sum_smul_of_idempotents
    (moslsBProj q r) (isSymm_moslsBProj q r) (moslsBProj_mul_moslsBProj q r) (sum_moslsBProj q r)
    (moslsBEig q r)
  rw [spectral_decomp_moslsB] at hroots
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have hm0 : m 0 = q * r := Nat.cast_injective <| by
    rw [hm_tr 0, trace_moslsBProj]; push_cast; ring
  have hm1 : m 1 = q * (q - 1) * r * (r - 1) := Nat.cast_injective <| by
    rw [hm_tr 1, trace_moslsBProj]; push_cast; rw [hq1, hr1]; ring
  have hm2 : m 2 = q * r * (r - 1) := Nat.cast_injective <| by
    rw [hm_tr 2, trace_moslsBProj]; push_cast; rw [hr1]
  have hm3 : m 3 = q * (q - 1) * r := Nat.cast_injective <| by
    rw [hm_tr 3, trace_moslsBProj]; push_cast; rw [hq1]; ring
  rw [hroots, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
  simp only [moslsBEig, add_assoc]

/-- Product of `molsProj1` and `moslsBProj`: `E₁ * F₀ = E₁` and `E₁ * F_j = 0` for `j ≠ 0`. -/
theorem molsProj1_mul_moslsBProj (q r : ℕ) [NeZero q] [NeZero r] (j : Fin 4) :
    molsProj1 (Fin (q * r)) * moslsBProj q r j =
      if j = 0 then molsProj1 (Fin (q * r)) else 0 := by
  let e := sudokuBlockCoordEquiv q r
  let Jblk : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ := allOnes (Fin r × Fin q) ℝ
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hE1 : molsProj1 (Fin (q * r)) =
      Matrix.reindexAlgEquiv ℝ ℝ e
        (((1 / ((q : ℝ) * (r : ℝ))) • Jblk) ⊗ₖ moslsBBlockProj q r 0) := by
    ext u v
    simp only [molsProj1_apply, Fintype.card_fin, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, allOnes_apply, moslsBBlockProj, allOnesProj_apply,
      smul_eq_mul, Jblk]
    push_cast; field_simp [hq_ne, hr_ne]
  rw [hE1, moslsBProj_def]
  change (Matrix.reindexAlgEquiv ℝ ℝ e)
        (((1 / ((q : ℝ) * (r : ℝ))) • Jblk) ⊗ₖ moslsBBlockProj q r 0) *
      (Matrix.reindexAlgEquiv ℝ ℝ e) (1 ⊗ₖ moslsBBlockProj q r j) = _
  rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    moslsBBlockProj_mul_moslsBBlockProj]
  fin_cases j <;> simp

/-- `moslsBProj q r j * molsProj1 (Fin (q * r)) = if j = 0 then molsProj1 (Fin (q * r)) else 0`. -/
theorem moslsBProj_mul_molsProj1 (q r : ℕ) [NeZero q] [NeZero r] (j : Fin 4) :
    moslsBProj q r j * molsProj1 (Fin (q * r)) =
      if j = 0 then molsProj1 (Fin (q * r)) else 0 := by
  rw [← (isSymm_moslsBProj q r j).eq, ← transpose_molsProj1 (Fin (q * r)),
    ← Matrix.transpose_mul, molsProj1_mul_moslsBProj]
  by_cases hj : j = 0 <;> simp [hj, transpose_molsProj1]

end MoslsBProjections

/-! ### 2. Block Structure of `A_{F, MOLS}`, `\label{lem:1}`, and Single-Square Converse -/

section CommutationAndConverse

private lemma commute_reindex_one_kronecker_iff {α β R γ : Type*} [Finite α] [Fintype β]
    [DecidableEq α] [Fintype γ] [Semiring R] (e : α × β ≃ γ)
    (M : Matrix γ γ R) (K : Matrix β β R) :
    Commute M (Matrix.reindex e e ((1 : Matrix α α R) ⊗ₖ K)) ↔
      ∀ b₁ b₂ : α, Commute
        (Matrix.of fun p₁ p₂ : β ↦ M (e (b₁, p₁)) (e (b₂, p₂))) K := by
  have : Fintype α := Fintype.ofFinite α
  have hL : ∀ b₁ p₁ b₂ p₂,
      (M * Matrix.reindex e e ((1 : Matrix α α R) ⊗ₖ K)) (e (b₁, p₁)) (e (b₂, p₂)) =
        ∑ p : β, M (e (b₁, p₁)) (e (b₂, p)) * K p p₂ := fun b₁ p₁ b₂ p₂ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_equiv e.symm
      (fun x ↦ M (e (b₁, p₁)) x * Matrix.reindex e e ((1 : Matrix α α R) ⊗ₖ K) x (e (b₂, p₂)))
      (fun bp ↦ M (e (b₁, p₁)) (e bp) * ((1 : Matrix α α R) ⊗ₖ K) bp (b₂, p₂))
      (fun x ↦ by simp [Matrix.reindex_apply]), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b₂]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ b₂) h
  have hR : ∀ b₁ p₁ b₂ p₂,
      (Matrix.reindex e e ((1 : Matrix α α R) ⊗ₖ K) * M) (e (b₁, p₁)) (e (b₂, p₂)) =
        ∑ p : β, K p₁ p * M (e (b₁, p)) (e (b₂, p₂)) := fun b₁ p₁ b₂ p₂ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_equiv e.symm
      (fun x ↦ Matrix.reindex e e ((1 : Matrix α α R) ⊗ₖ K) (e (b₁, p₁)) x * M x (e (b₂, p₂)))
      (fun bp ↦ ((1 : Matrix α α R) ⊗ₖ K) (b₁, p₁) bp * M (e bp) (e (b₂, p₂)))
      (fun x ↦ by simp [Matrix.reindex_apply]), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ b₁) h
  constructor
  · intro h b₁ b₂; ext p₁ p₂
    have hp := congrArg (fun N : Matrix γ γ R ↦ N (e (b₁, p₁)) (e (b₂, p₂))) h.eq
    rw [hL, hR] at hp; simpa [Matrix.mul_apply] using hp
  · intro h; rw [Commute, SemiconjBy]; ext u v
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]
    obtain ⟨b₁, p₁⟩ := e.symm u; obtain ⟨b₂, p₂⟩ := e.symm v
    rw [hL, hR]
    simpa [Matrix.mul_apply] using congrArg (fun N : Matrix β β R ↦ N p₁ p₂) (h b₁ b₂).eq

/-- Rook adjacency matrix on `Fin (q * r) × Fin (q * r)` (`1` iff distinct cells share a row or
column). -/
def molsRookAdjMatrix (q r : ℕ) :
    Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
  Matrix.of fun u v ↦ if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) then 1 else 0

@[simp, grind =]
theorem molsRookAdjMatrix_apply (q r : ℕ) (u v : Fin (q * r) × Fin (q * r)) :
    molsRookAdjMatrix q r u v = if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) then 1 else 0 := rfl

/-- Symbol-matching adjacency matrix of a single Latin square `L` (`1` iff cells share neither row
nor column yet hold the same symbol in `L`). -/
def molsSymbolOnlyAdjMatrix {q r : ℕ} (L : LatinSquare (Fin (q * r))) :
    Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
  Matrix.of fun u v ↦ if u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L u.1 u.2 = L v.1 v.2 then 1 else 0

@[simp, grind =]
theorem molsSymbolOnlyAdjMatrix_apply {q r : ℕ} (L : LatinSquare (Fin (q * r)))
    (u v : Fin (q * r) × Fin (q * r)) :
    molsSymbolOnlyAdjMatrix L u v =
      if u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L u.1 u.2 = L v.1 v.2 then 1 else 0 := rfl

/-- Decomposition `molsAdjMatrixFinset L F = molsRookAdjMatrix + ∑ m ∈ F, molsSymbolOnlyAdjMatrix`
for any mutually orthogonal family `L`. -/
theorem molsAdjMatrixFinset_eq_rook_add_sum_symbol {ι : Type*} {q r : ℕ}
    {L : ι → LatinSquare (Fin (q * r))} (hL : AreMutuallyOrthogonal L) (F : Finset ι) :
    molsAdjMatrixFinset L F =
      molsRookAdjMatrix q r + ∑ m ∈ F, molsSymbolOnlyAdjMatrix (L m) := by
  ext u v
  rw [Matrix.add_apply, Matrix.sum_apply, molsAdjMatrixFinset_apply, molsRookAdjMatrix_apply]
  simp_rw [molsSymbolOnlyAdjMatrix_apply]
  have hdisj : ∀ m₁ ∈ F, ∀ m₂ ∈ F, m₁ ≠ m₂ →
      ¬ ((u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L m₁ u.1 u.2 = L m₁ v.1 v.2) ∧
         (u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L m₂ u.1 u.2 = L m₂ v.1 v.2)) := by
    intro m₁ _ m₂ _ hne ⟨⟨hu, _, he1⟩, ⟨_, _, he2⟩⟩
    exact hu (congrArg Prod.fst ((hL hne).injective (Prod.ext he1 he2)))
  by_cases hrc : u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
  · have hno : ∀ m : ι, ¬ (u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L m u.1 u.2 = L m v.1 v.2) := by
      rintro m ⟨h1, h2, _⟩; rcases hrc.2 with hr | hc <;> contradiction
    have hM : u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2) :=
      ⟨hrc.1, hrc.2.elim Or.inl (Or.inr ∘ Or.inl)⟩
    simp [hrc, hM, hno]
  · by_cases hex : ∃ m ∈ F, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L m u.1 u.2 = L m v.1 v.2
    · obtain ⟨m₀, hm₀, hcond⟩ := hex
      have huniq : ∀ m ∈ F, m ≠ m₀ →
          ¬ (u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L m u.1 u.2 = L m v.1 v.2) :=
        fun m hm hne hc ↦ hdisj m hm m₀ hm₀ hne ⟨hc, hcond⟩
      have hsum : ∑ m ∈ F,
          (if u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L m u.1 u.2 = L m v.1 v.2 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single m₀]
        · simp [hcond]
        · intro m hm hne; simp [huniq m hm hne]
        · intro h; exact absurd hm₀ h
      have huv_ne : u ≠ v := fun h ↦ hcond.1 (congrArg Prod.fst h)
      have hM : u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2) :=
        ⟨huv_ne, Or.inr (Or.inr ⟨m₀, hm₀, hcond.2.2⟩)⟩
      rw [hsum]
      split_ifs; norm_num
    · push Not at hex
      have hM : ¬ (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2)) := by
        rintro ⟨huv, h1 | h2 | ⟨k, hk, he⟩⟩
        · exact hrc ⟨huv, Or.inl h1⟩
        · exact hrc ⟨huv, Or.inr h2⟩
        · exact hex k hk (fun hr ↦ hrc ⟨huv, Or.inl hr⟩) (fun hc ↦ hrc ⟨huv, Or.inr hc⟩) he
      have hsum : ∑ m ∈ F,
          (if u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ L m u.1 u.2 = L m v.1 v.2 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2
          · simp [h1, h2]
          · simp [h1]
          · simp [h2]
          · simp [hex m hm h1 h2]
      rw [hsum]
      split_ifs; norm_num

private lemma commute_molsRookAdjMatrix_block (q r : ℕ) (b₁ b₂ : Fin r × Fin q) :
    Commute
      (Matrix.of fun p₁ p₂ : Fin q × Fin r ↦
        molsRookAdjMatrix q r (sudokuBlockCoordEquiv q r (b₁, p₁))
          (sudokuBlockCoordEquiv q r (b₂, p₂)))
      (moslsBlockKernel q r) := by
  let B : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ :=
    Matrix.of fun p₁ p₂ ↦
      molsRookAdjMatrix q r (sudokuBlockCoordEquiv q r (b₁, p₁))
        (sudokuBlockCoordEquiv q r (b₂, p₂))
  have hB_eq : B =
      if b₁ = b₂ then
        (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ (allOnes (Fin r) ℝ - 1) +
          (allOnes (Fin q) ℝ - 1) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)
      else if b₁.1 = b₂.1 then (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ allOnes (Fin r) ℝ
      else if b₁.2 = b₂.2 then allOnes (Fin q) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)
      else 0 := by
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    simp only [B, Matrix.of_apply, molsRookAdjMatrix_apply, sudokuBlockCoordEquiv_apply]
    have hrow : sudokuRowEquiv q r (b₁.1, k₁) = sudokuRowEquiv q r (b₂.1, k₂) ↔
        b₁.1 = b₂.1 ∧ k₁ = k₂ := by
      rw [(sudokuRowEquiv q r).injective.eq_iff, Prod.ext_iff]
    have hcol : sudokuColEquiv q r (b₁.2, l₁) = sudokuColEquiv q r (b₂.2, l₂) ↔
        b₁.2 = b₂.2 ∧ l₁ = l₂ := by
      rw [(sudokuColEquiv q r).injective.eq_iff, Prod.ext_iff]
    have hne : (sudokuRowEquiv q r (b₁.1, k₁), sudokuColEquiv q r (b₁.2, l₁)) ≠
          (sudokuRowEquiv q r (b₂.1, k₂), sudokuColEquiv q r (b₂.2, l₂)) ↔
        b₁ ≠ b₂ ∨ k₁ ≠ k₂ ∨ l₁ ≠ l₂ := by
      rw [ne_eq, Prod.ext_iff, hrow, hcol, ne_eq, Prod.ext_iff]
      tauto
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂ <;>
        simp [hne, hrow, hcol, hk, hl]
    · by_cases hb1 : b₁.1 = b₂.1
      · have hb2 : b₁.2 ≠ b₂.2 := fun h ↦ hb (Prod.ext hb1 h)
        by_cases hk : k₁ = k₂ <;> simp [hb, hb1, hb2, hk]
      · by_cases hb2 : b₁.2 = b₂.2
        · by_cases hl : l₁ = l₂ <;> simp [hb, hb1, hb2, hl]
        · simp [hb, hb1, hb2, hrow, hcol]
  change Commute B (moslsBlockKernel q r)
  rw [hB_eq, moslsBlockKernel_def]
  have hc1 : Commute ((allOnes (Fin q) ℝ - 1) : Matrix (Fin q) (Fin q) ℝ) 1 :=
    Commute.one_right _
  have hc2 : Commute ((allOnes (Fin q) ℝ - 1) : Matrix (Fin q) (Fin q) ℝ)
      (allOnes (Fin q) ℝ) := by
    rw [Commute, SemiconjBy, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  have hc3 : Commute ((allOnes (Fin r) ℝ - 1) : Matrix (Fin r) (Fin r) ℝ) 1 :=
    Commute.one_right _
  have hc4 : Commute ((allOnes (Fin r) ℝ - 1) : Matrix (Fin r) (Fin r) ℝ)
      (allOnes (Fin r) ℝ) := by
    rw [Commute, SemiconjBy, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  split_ifs
  · exact (commute_kronecker hc1.symm rfl).add_left (commute_kronecker rfl hc3.symm)
  · exact commute_kronecker hc1.symm hc4.symm
  · exact commute_kronecker hc2.symm hc3.symm
  · exact Commute.zero_left _

private lemma moslsB_eq_reindex_one_kronecker (q r : ℕ) :
    moslsB q r = Matrix.reindex (sudokuBlockCoordEquiv q r) (sudokuBlockCoordEquiv q r)
      ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBlockKernel q r) := by
  ext u v
  rw [moslsB_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, moslsBlockKernel_apply]
  by_cases h : ((sudokuBlockCoordEquiv q r).symm u).1 = ((sudokuBlockCoordEquiv q r).symm v).1
  · simp only [h, true_and, ↓reduceIte, one_mul]
  · simp only [h, false_and, ↓reduceIte, zero_mul]

/-- `molsRookAdjMatrix q r` commutes with `moslsB q r`. -/
theorem commute_molsRookAdjMatrix_moslsB (q r : ℕ) :
    Commute (molsRookAdjMatrix q r) (moslsB q r) := by
  rw [moslsB_eq_reindex_one_kronecker, commute_reindex_one_kronecker_iff]
  exact commute_molsRookAdjMatrix_block q r

private lemma block_molsSymbolOnlyAdjMatrix_eq {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hSud : IsSudoku L) (b₁ b₂ : Fin r × Fin q) :
    Matrix.of (fun p₁ p₂ : Fin q × Fin r ↦
      molsSymbolOnlyAdjMatrix L (sudokuBlockCoordEquiv q r (b₁, p₁))
        (sudokuBlockCoordEquiv q r (b₂, p₂))) =
      if b₁ = b₂ then 0
      else blockComparisonMatrix (sudokuBlock L b₁.1 b₁.2) (sudokuBlock L b₂.1 b₂.2) := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp only [Matrix.of_apply, molsSymbolOnlyAdjMatrix_apply, sudokuBlockCoordEquiv_apply]
  have hrow : sudokuRowEquiv q r (b₁.1, k₁) = sudokuRowEquiv q r (b₂.1, k₂) ↔
      b₁.1 = b₂.1 ∧ k₁ = k₂ := by
    rw [(sudokuRowEquiv q r).injective.eq_iff, Prod.ext_iff]
  have hcol : sudokuColEquiv q r (b₁.2, l₁) = sudokuColEquiv q r (b₂.2, l₂) ↔
      b₁.2 = b₂.2 ∧ l₁ = l₂ := by
    rw [(sudokuColEquiv q r).injective.eq_iff, Prod.ext_iff]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte, Matrix.zero_apply]
    split_ifs with h
    · exfalso
      have he : Function.uncurry (sudokuBlock L b₁.1 b₁.2) (k₁, l₁) =
          Function.uncurry (sudokuBlock L b₁.1 b₁.2) (k₂, l₂) := h.2.2
      exact h.1 (hrow.mpr ⟨rfl, (Prod.ext_iff.mp (hSud.block_injective b₁.1 b₁.2 he)).1⟩)
    · rfl
  · simp only [hb, ↓reduceIte, blockComparisonMatrix_apply, sudokuBlock_apply]
    by_cases he : L (sudokuRowEquiv q r (b₁.1, k₁)) (sudokuColEquiv q r (b₁.2, l₁)) =
        L (sudokuRowEquiv q r (b₂.1, k₂)) (sudokuColEquiv q r (b₂.2, l₂))
    · have hr : sudokuRowEquiv q r (b₁.1, k₁) ≠ sudokuRowEquiv q r (b₂.1, k₂) := fun hr ↦
        hb (Prod.ext (hrow.mp hr).1 (hcol.mp (L.row_injective _ (hr ▸ he))).1)
      have hc : sudokuColEquiv q r (b₁.2, l₁) ≠ sudokuColEquiv q r (b₂.2, l₂) := fun hc ↦
        hb (Prod.ext (hrow.mp (L.col_injective _ (hc ▸ he))).1 (hcol.mp hc).1)
      simp [he, hr, hc]
    · simp [he]

/-- **Commutation criterion** (`\label{lem:1}`, `main.tex:329-337`): if `L` is a mutually
orthogonal family of Sudoku Latin squares on `F` whose off-diagonal block-comparison matrices
`blockComparisonMatrix (L_m[b₁]) (L_m[b₂])` factor as Kronecker products of permutation matrices
`P ⊗ₖ Q`, then `A_{F, MOLS}` and `B` commute. -/
theorem commute_molsAdjMatrixFinset_moslsB {ι : Type*} {q r : ℕ}
    {L : ι → LatinSquare (Fin (q * r))} {F : Finset ι}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m ∈ F, IsSudoku (L m))
    (hKron : ∀ m ∈ F, ∀ b₁ b₂ : Fin r × Fin q, b₁ ≠ b₂ →
      ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ),
        IsPermMatrix P ∧ IsPermMatrix Q ∧
          blockComparisonMatrix (sudokuBlock (L m) b₁.1 b₁.2)
            (sudokuBlock (L m) b₂.1 b₂.2) = P ⊗ₖ Q) :
    Commute (molsAdjMatrixFinset L F) (moslsB q r) := by
  rw [molsAdjMatrixFinset_eq_rook_add_sum_symbol hL F]
  refine (commute_molsRookAdjMatrix_moslsB q r).add_left (Commute.sum_left _ _ _ fun m hm ↦ ?_)
  rw [moslsB_eq_reindex_one_kronecker, commute_reindex_one_kronecker_iff]
  intro b₁ b₂
  rw [block_molsSymbolOnlyAdjMatrix_eq (hSud m hm)]
  by_cases hb : b₁ = b₂
  · simp [hb]
  · obtain ⟨P, Q, hP, hQ, hPQ⟩ := hKron m hm b₁ b₂ hb
    simp only [hb, ↓reduceIte, hPQ]
    exact hP.commute_kronecker_blockKernel hQ

/-- Every family of mutually orthogonal block-permutational Sudoku Latin squares satisfies
`Commute (molsAdjMatrix L) (moslsB q r)`. -/
theorem commute_molsAdjMatrix_moslsB_of_isBlockPermutational {ι : Type*} [Fintype ι] {q r : ℕ}
    {L : ι → LatinSquare (Fin (q * r))} (hL : AreMutuallyOrthogonal L)
    (hSud : ∀ m, IsSudoku (L m)) (hBP : ∀ m, IsBlockPermutational (L m)) :
    Commute (molsAdjMatrix L) (moslsB q r) := by
  rw [molsAdjMatrix_def]
  refine commute_molsAdjMatrixFinset_moslsB hL (fun m _ ↦ hSud m) fun m _ b₁ b₂ _ ↦ ?_
  obtain ⟨P, Q, hP, hQ, hmat⟩ := hBP m b₂.1 b₁.1 b₂.2 b₁.2
  exact ⟨P, Q, hP, hQ, (map_eq_inv_mul_mul_iff_blockComparisonMatrix_eq_kronecker
    ((hSud m).block_injective b₁.1 b₁.2) (finRealSymbol_injective (q * r)) hP hQ).mp hmat⟩

/-- Single-square variant: if `L₀` is a block-permutational Sudoku Latin square, then
`molsSingletonAdjMatrix (fun _ : Fin 1 ↦ L₀) 0` commutes with `moslsB q r`. -/
theorem commute_molsSingletonAdjMatrix_moslsB_of_isBlockPermutational {q r : ℕ}
    {L₀ : LatinSquare (Fin (q * r))} (hSud : IsSudoku L₀) (hBP : IsBlockPermutational L₀) :
    Commute (molsSingletonAdjMatrix (fun _ : Fin 1 ↦ L₀) 0) (moslsB q r) := by
  let L : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L₀
  have hL : AreMutuallyOrthogonal L := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  simpa [molsSingletonAdjMatrix_def, molsAdjMatrix_def] using
    commute_molsAdjMatrix_moslsB_of_isBlockPermutational hL (fun _ ↦ hSud) (fun _ ↦ hBP)

private lemma perm_aut_rookEquiv_of_fst {q r q' r' : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (π : (Fin q × Fin r) ≃ (Fin q' × Fin r'))
    (hRook : ∀ u v : Fin q × Fin r,
      (π u).1 = (π v).1 ∨ (π u).2 = (π v).2 ↔ u.1 = v.1 ∨ u.2 = v.2)
    (h01 : (π (⟨0, by omega⟩, ⟨1, by omega⟩)).1 = (π (⟨0, by omega⟩, ⟨0, by omega⟩)).1) :
    ∃ (σ : Fin q ≃ Fin q') (τ : Fin r ≃ Fin r'), ∀ k l, π (k, l) = (σ k, τ l) := by
  let z0 : Fin q := ⟨0, by omega⟩
  let w0 : Fin r := ⟨0, by omega⟩
  let w1 : Fin r := ⟨1, by omega⟩
  have hw01 : w0 ≠ w1 := by simp [w0, w1, Fin.ext_iff]
  have hrow_all : ∀ l : Fin r, (π (z0, l)).1 = (π (z0, w0)).1 := fun l ↦ by
    by_cases hl0 : l = w0
    · subst hl0; rfl
    · by_cases hl1 : l = w1
      · subst hl1; exact h01
      · have a0 := (hRook (z0, l) (z0, w0)).mpr (Or.inl rfl)
        have a1 := (hRook (z0, l) (z0, w1)).mpr (Or.inl rfl)
        by_contra hne
        have hne1 : (π (z0, l)).1 ≠ (π (z0, w1)).1 := fun h ↦ hne (h.trans h01)
        have hinj := π.injective
          (Prod.ext h01.symm ((a0.resolve_left hne).symm.trans (a1.resolve_left hne1)))
        exact hw01 (Prod.ext_iff.mp hinj).2
  have hcol_all : ∀ k : Fin q,
      (π (k, w0)).2 = (π (z0, w0)).2 ∧ (k ≠ z0 → (π (k, w0)).1 ≠ (π (z0, w0)).1) := fun k ↦ by
    by_cases hk0 : k = z0
    · subst hk0; exact ⟨rfl, fun h ↦ absurd rfl h⟩
    · have hne1 : (π (k, w0)).1 ≠ (π (z0, w0)).1 := fun h1 ↦ by
        have h_adj : (π (k, w0)).1 = (π (z0, w1)).1 ∨ (π (k, w0)).2 = (π (z0, w1)).2 :=
          Or.inl (h1.trans h01.symm)
        rcases (hRook (k, w0) (z0, w1)).mp h_adj with hkz | hww
        · exact hk0 hkz
        · exact hw01 hww
      exact ⟨((hRook (k, w0) (z0, w0)).mpr (Or.inr rfl)).resolve_left hne1, fun _ ↦ hne1⟩
  have hprod : ∀ k l, π (k, l) = ((π (k, w0)).1, (π (z0, l)).2) := fun k l ↦ by
    by_cases hk0 : k = z0
    · subst hk0; exact Prod.ext (hrow_all l) rfl
    · by_cases hl0 : l = w0
      · subst hl0; exact Prod.ext rfl (hcol_all k).1
      · have aR := (hRook (k, l) (z0, l)).mpr (Or.inr rfl)
        have aC := (hRook (k, l) (k, w0)).mpr (Or.inl rfl)
        have hne_row : (π (k, l)).1 ≠ (π (z0, l)).1 := fun h1 ↦ by
          have h1' : (π (k, l)).1 = (π (z0, w0)).1 := h1.trans (hrow_all l)
          have hnek : (π (k, l)).1 ≠ (π (k, w0)).1 := fun hkw ↦
            (hcol_all k).2 hk0 (hkw.symm.trans h1')
          have h2 := (aC.resolve_left hnek).trans (hcol_all k).1
          exact hk0 (Prod.ext_iff.mp (π.injective (Prod.ext h1' h2))).1
        have h2 : (π (k, l)).2 = (π (z0, l)).2 := aR.resolve_left hne_row
        have hne_col : (π (k, l)).2 ≠ (π (k, w0)).2 := fun hc ↦ by
          have hc' : (π (z0, l)).2 = (π (z0, w0)).2 :=
            h2.symm.trans (hc.trans (hcol_all k).1)
          exact hl0 (Prod.ext_iff.mp (π.injective (Prod.ext (hrow_all l) hc'))).2
        exact Prod.ext (aC.resolve_right hne_col) h2
  have hσ_bij : Function.Bijective (fun k ↦ (π (k, w0)).1) :=
    ⟨fun k₁ k₂ hk ↦ (Prod.ext_iff.mp (π.injective
        (Prod.ext hk ((hcol_all k₁).1.trans (hcol_all k₂).1.symm)))).1,
      fun a ↦ ⟨(π.symm (a, (π (z0, w0)).2)).1, by
        have h := congrArg Prod.fst (π.apply_symm_apply (a, (π (z0, w0)).2))
        rwa [hprod] at h⟩⟩
  have hτ_bij : Function.Bijective (fun l ↦ (π (z0, l)).2) :=
    ⟨fun l₁ l₂ hl ↦ (Prod.ext_iff.mp (π.injective
        (Prod.ext ((hrow_all l₁).trans (hrow_all l₂).symm) hl))).2,
      fun b ↦ ⟨(π.symm ((π (z0, w0)).1, b)).2, by
        have h := congrArg Prod.snd (π.apply_symm_apply ((π (z0, w0)).1, b))
        rwa [hprod] at h⟩⟩
  exact ⟨Equiv.ofBijective _ hσ_bij, Equiv.ofBijective _ hτ_bij, hprod⟩

private lemma perm_aut_rookGraph {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (π : Equiv.Perm (Fin q × Fin r))
    (hRook : ∀ u v : Fin q × Fin r,
      (π u).1 = (π v).1 ∨ (π u).2 = (π v).2 ↔ u.1 = v.1 ∨ u.2 = v.2) :
    (∃ (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)),
        ∀ k l, π (k, l) = (σ k, τ l)) ∨
    (∃ (σ : Fin r ≃ Fin q) (τ : Fin q ≃ Fin r),
        ∀ k l, π (k, l) = (σ l, τ k)) := by
  have h01 : (π (⟨0, by omega⟩, ⟨1, by omega⟩)).1 = (π (⟨0, by omega⟩, ⟨0, by omega⟩)).1 ∨
      (π (⟨0, by omega⟩, ⟨1, by omega⟩)).2 = (π (⟨0, by omega⟩, ⟨0, by omega⟩)).2 :=
    (hRook _ _).mpr (Or.inl rfl)
  rcases h01 with hR | hC
  · exact Or.inl (perm_aut_rookEquiv_of_fst hq hr π hRook hR)
  · right
    let π' := π.trans (Equiv.prodComm (Fin q) (Fin r))
    have hRook' : ∀ u v, (π' u).1 = (π' v).1 ∨ (π' u).2 = (π' v).2 ↔ u.1 = v.1 ∨ u.2 = v.2 :=
      fun u v ↦ (or_comm.trans (hRook u v))
    obtain ⟨τ, σ, hστ⟩ := perm_aut_rookEquiv_of_fst hq hr π' hRook' hC
    exact ⟨σ, τ, fun k l ↦ by
      have h := hστ k l
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩

private lemma permMatrix_apply_eq {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (π : Equiv.Perm α) (a b : α) :
    π.permMatrix R a b = if π a = b then 1 else 0 := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

private lemma permMatrix_inv_mul_mul_apply' {q r : ℕ} {R : Type*}
    [Fintype (Fin q)] [Fintype (Fin r)] [CommRing R] (σ : Equiv.Perm (Fin q))
    (τ : Equiv.Perm (Fin r)) (N : Matrix (Fin q) (Fin r) R) (i' : Fin q) (j' : Fin r) :
    ((σ.permMatrix R)⁻¹ * N * (τ.permMatrix R)) i' j' = N (σ⁻¹ i') (τ⁻¹ j') := by
  rw [(isPermMatrix_permMatrix σ).inv_eq_transpose, Matrix.transpose_permMatrix,
    Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

private lemma commute_blockComparison_implies_rook_aut {q r : ℕ}
    {M M' : Matrix (Fin q) (Fin r) (Fin (q * r))}
    (hM : Function.Bijective (Function.uncurry M))
    (hM' : Function.Bijective (Function.uncurry M'))
    (hComm : Commute (blockComparisonMatrix M M') (moslsBlockKernel q r)) :
    let π : Equiv.Perm (Fin q × Fin r) :=
      (Equiv.ofBijective _ hM).trans (Equiv.ofBijective _ hM').symm
    ∀ u v : Fin q × Fin r, (π u).1 = (π v).1 ∨ (π u).2 = (π v).2 ↔ u.1 = v.1 ∨ u.2 = v.2 := by
  intro π u v
  have hA_eq : blockComparisonMatrix M M' = π.permMatrix ℝ := by
    ext a b
    have ha : M a.1 a.2 = M' b.1 b.2 ↔ π a = b := by
      change (Equiv.ofBijective _ hM) a = (Equiv.ofBijective _ hM') b ↔ _
      rw [← (Equiv.ofBijective _ hM').symm_apply_eq]; rfl
    rw [blockComparisonMatrix_apply, permMatrix_apply_eq]
    by_cases h : π a = b
    · simp [ha.mpr h, h]
    · simp [mt ha.mp h, h]
  rw [hA_eq] at hComm
  have hentry := congrArg (fun N : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ ↦
      N u (π v)) hComm.eq
  have hL : (π.permMatrix ℝ * moslsBlockKernel q r) u (π v) = moslsBlockKernel q r (π u) (π v) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π u)]
    · rw [permMatrix_apply_eq]; simp
    · intro x _ hx; rw [permMatrix_apply_eq]; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (moslsBlockKernel q r * π.permMatrix ℝ) u (π v) = moslsBlockKernel q r u v := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · rw [permMatrix_apply_eq]; simp
    · intro x _ hx; rw [permMatrix_apply_eq]; simp [π.injective.ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, moslsBlockKernel_apply, moslsBlockKernel_apply] at hentry
  rw [← not_iff_not, not_or, not_or, ← ne_eq, ← ne_eq, ← ne_eq, ← ne_eq]
  by_cases h1 : (π u).1 ≠ (π v).1 ∧ (π u).2 ≠ (π v).2 <;>
    by_cases h2 : u.1 ≠ v.1 ∧ u.2 ≠ v.2
  · exact iff_of_true h1 h2
  · simp [h1, h2] at hentry
  · simp [h1, h2] at hentry
  · exact iff_of_false h1 h2

/-- **Single-square converse**: for a single Sudoku Latin square `L₀ : LatinSquare (Fin (q * r))`
(`0 < q, 0 < r`), `molsSingletonAdjMatrix (fun _ : Fin 1 ↦ L₀) 0` commutes with `moslsB q r` if and
only if `L₀` is block-permutational. -/
theorem commute_molsSingletonAdjMatrix_moslsB_iff {q r : ℕ}
    {L₀ : LatinSquare (Fin (q * r))} (hSud : IsSudoku L₀) :
    Commute (molsSingletonAdjMatrix (fun _ : Fin 1 ↦ L₀) 0) (moslsB q r) ↔
      IsBlockPermutational L₀ := by
  refine ⟨fun hComm ↦ ?_, commute_molsSingletonAdjMatrix_moslsB_of_isBlockPermutational hSud⟩
  rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq2
  · have hq : q = 0 := by omega
    subst hq; intro _ _ j₁ _; exact j₁.elim0
  · exact isBlockPermutational_of_one_left L₀
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · have hr : r = 0 := by omega
    subst hr; intro i₁; exact i₁.elim0
  · exact isBlockPermutational_of_one_right L₀
  have : NeZero q := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  let L : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L₀
  have hL : AreMutuallyOrthogonal L := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  have hsing : molsSingletonAdjMatrix L 0 =
      molsRookAdjMatrix q r + molsSymbolOnlyAdjMatrix L₀ := by
    rw [molsSingletonAdjMatrix_def, molsAdjMatrixFinset_eq_rook_add_sum_symbol hL]
    simp [L]
  rw [hsing] at hComm
  have hSymComm : Commute (molsSymbolOnlyAdjMatrix L₀) (moslsB q r) := by
    have := hComm.sub_left (commute_molsRookAdjMatrix_moslsB q r)
    simpa [add_sub_cancel_left] using this
  rw [moslsB_eq_reindex_one_kronecker, commute_reindex_one_kronecker_iff] at hSymComm
  have hblock_rel : ∀ b₁ b₂ : Fin r × Fin q, (b₁.1 = b₂.1 ∨ b₁.2 = b₂.2) → b₁ ≠ b₂ →
      ∃ (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)), ∀ k l,
        sudokuBlock L₀ b₁.1 b₁.2 k l = sudokuBlock L₀ b₂.1 b₂.2 (σ k) (τ l) := by
    intro b₁ b₂ hline hbne
    have hbc := hSymComm b₁ b₂
    rw [block_molsSymbolOnlyAdjMatrix_eq hSud] at hbc
    have hbc' : Commute (blockComparisonMatrix (sudokuBlock L₀ b₁.1 b₁.2)
        (sudokuBlock L₀ b₂.1 b₂.2)) (moslsBlockKernel q r) := by
      simpa [hbne] using hbc
    have hAut := commute_blockComparison_implies_rook_aut (hSud b₁.1 b₁.2) (hSud b₂.1 b₂.2) hbc'
    let π : Equiv.Perm (Fin q × Fin r) :=
      (Equiv.ofBijective _ (hSud b₁.1 b₁.2)).trans (Equiv.ofBijective _ (hSud b₂.1 b₂.2)).symm
    have hπ_eq : ∀ k l, sudokuBlock L₀ b₁.1 b₁.2 k l =
        sudokuBlock L₀ b₂.1 b₂.2 (π (k, l)).1 (π (k, l)).2 := fun k l ↦
      ((Equiv.ofBijective _ (hSud b₂.1 b₂.2)).apply_symm_apply
        ((Equiv.ofBijective _ (hSud b₁.1 b₁.2)) (k, l))).symm
    rcases perm_aut_rookGraph hq2 hr2 π hAut with ⟨σ, τ, hστ⟩ | ⟨σe, τe, hστ⟩
    · exact ⟨σ, τ, fun k l ↦ by simpa [hστ k l] using hπ_eq k l⟩
    · exfalso
      rcases hline with hr_eq | hc_eq
      · let k0 : Fin q := ⟨0, by omega⟩
        let l0 : Fin r := σe.symm k0
        have heq := hπ_eq k0 l0
        rw [hστ k0 l0, σe.apply_symm_apply k0, sudokuBlock_apply, sudokuBlock_apply, hr_eq] at heq
        exact hbne (Prod.ext hr_eq
          (Prod.ext_iff.mp ((sudokuColEquiv q r).injective (L₀.row_injective _ heq))).1)
      · let l0 : Fin r := ⟨0, by omega⟩
        let k0 : Fin q := τe.symm l0
        have heq := hπ_eq k0 l0
        rw [hστ k0 l0, τe.apply_symm_apply l0, sudokuBlock_apply, sudokuBlock_apply, hc_eq] at heq
        exact hbne (Prod.ext
          (Prod.ext_iff.mp ((sudokuRowEquiv q r).injective (L₀.col_injective _ heq))).1 hc_eq)
  rw [isBlockPermutational_iff_zero]
  intro i j
  have hcol0 : ∃ (σ₁ : Equiv.Perm (Fin q)) (τ₁ : Equiv.Perm (Fin r)), ∀ k l,
      sudokuBlock L₀ i j k l = sudokuBlock L₀ i 0 (σ₁ k) (τ₁ l) := by
    by_cases hj : j = 0
    · subst hj; exact ⟨1, 1, fun _ _ ↦ rfl⟩
    · exact hblock_rel (i, j) (i, 0) (Or.inl rfl) (fun h ↦ hj (Prod.ext_iff.mp h).2)
  have hrow0 : ∃ (σ₂ : Equiv.Perm (Fin q)) (τ₂ : Equiv.Perm (Fin r)), ∀ k l,
      sudokuBlock L₀ i 0 k l = sudokuBlock L₀ 0 0 (σ₂ k) (τ₂ l) := by
    by_cases hi : i = 0
    · subst hi; exact ⟨1, 1, fun _ _ ↦ rfl⟩
    · exact hblock_rel (i, 0) (0, 0) (Or.inr rfl) (fun h ↦ hi (Prod.ext_iff.mp h).1)
  obtain ⟨σ₁, τ₁, h₁⟩ := hcol0
  obtain ⟨σ₂, τ₂, h₂⟩ := hrow0
  refine ⟨(σ₂ * σ₁)⁻¹.permMatrix ℝ, (τ₂ * τ₁)⁻¹.permMatrix ℝ,
    isPermMatrix_permMatrix _, isPermMatrix_permMatrix _, ?_⟩
  ext k l
  rw [Matrix.map_apply, permMatrix_inv_mul_mul_apply', inv_inv, inv_inv,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h₁, h₂]
  rfl

end CommutationAndConverse

/-! ### 3. Sharp MOSLS Upper Bound and Commuting MOSLS Spectrum (`\label{thm:ev1}`) -/

section UpperBoundAndSpectrum

private lemma card_le_mul_sub_right_of_mosls {ι : Type*} [Fintype ι] {q r : ℕ}
    (hq : 2 ≤ q) (hr : 1 ≤ r) {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m, IsSudoku (L m)) :
    Fintype.card ι ≤ q * r - r := by
  let r0 : Fin (q * r) := sudokuRowEquiv q r (⟨0, by omega⟩, ⟨0, by omega⟩)
  let r1 : Fin (q * r) := sudokuRowEquiv q r (⟨0, by omega⟩, ⟨1, by omega⟩)
  let c0 : Fin (q * r) := sudokuColEquiv q r (⟨0, by omega⟩, ⟨0, by omega⟩)
  let pick : ι → { c : Fin (q * r) // ((sudokuColEquiv q r).symm c).1 ≠ ⟨0, by omega⟩ } :=
    fun m ↦
      let c := (L m).ldiv r0 ((L m) r1 c0)
      have hne : ((sudokuColEquiv q r).symm c).1 ≠ ⟨0, by omega⟩ := fun hc0 ↦ by
        have hc_eq : sudokuColEquiv q r (⟨0, by omega⟩, ((sudokuColEquiv q r).symm c).2) = c := by
          rw [← hc0, Prod.mk.eta, (sudokuColEquiv q r).apply_symm_apply]
        have heq : Function.uncurry (sudokuBlock (L m) ⟨0, by omega⟩ ⟨0, by omega⟩)
            (⟨0, by omega⟩, ((sudokuColEquiv q r).symm c).2) =
            Function.uncurry (sudokuBlock (L m) ⟨0, by omega⟩ ⟨0, by omega⟩)
              (⟨1, by omega⟩, ⟨0, by omega⟩) := by
          change sudokuBlock (L m) ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
              ((sudokuColEquiv q r).symm c).2 =
            sudokuBlock (L m) ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
          rw [sudokuBlock_apply, sudokuBlock_apply, hc_eq]
          exact (L m).apply_ldiv r0 ((L m) r1 c0)
        have h01 : (⟨0, by omega⟩ : Fin q) = ⟨1, by omega⟩ :=
          (Prod.ext_iff.mp ((hSud m).block_injective ⟨0, by omega⟩ ⟨0, by omega⟩ heq)).1
        simp [Fin.ext_iff] at h01
      ⟨c, hne⟩
  have hpick_inj : Function.Injective pick := fun m₁ m₂ hm ↦ by
    by_contra hne
    have hc_eq : (L m₁).ldiv r0 ((L m₁) r1 c0) = (L m₂).ldiv r0 ((L m₂) r1 c0) :=
      congrArg Subtype.val hm
    let p1 : Fin (q * r) × Fin (q * r) := (r0, (L m₁).ldiv r0 ((L m₁) r1 c0))
    let p2 : Fin (q * r) × Fin (q * r) := (r1, c0)
    have hp12 : (L m₁ p1.1 p1.2, L m₂ p1.1 p1.2) = (L m₁ p2.1 p2.2, L m₂ p2.1 p2.2) :=
      Prod.ext ((L m₁).apply_ldiv _ _) (by dsimp [p1, p2]; rw [hc_eq, (L m₂).apply_ldiv])
    have hr01 : r0 = r1 := congrArg Prod.fst ((hL hne).injective (a₁ := p1) (a₂ := p2) hp12)
    dsimp only [r0, r1] at hr01
    have h01 : (⟨0, by omega⟩ : Fin q) = ⟨1, by omega⟩ :=
      (Prod.ext_iff.mp ((sudokuRowEquiv q r).injective hr01)).2
    simp [Fin.ext_iff] at h01
  have hcard_le := Fintype.card_le_of_injective pick hpick_inj
  have hbij : Fintype.card
      { c : Fin (q * r) // ((sudokuColEquiv q r).symm c).1 ≠ ⟨0, by omega⟩ } =
      Fintype.card { p : Fin q × Fin r // p.1 ≠ ⟨0, by omega⟩ } :=
    Fintype.card_congr (Equiv.subtypeEquiv (sudokuColEquiv q r).symm fun _ ↦ Iff.rfl)
  rw [hbij, Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    at hcard_le
  have h0_card : Fintype.card { p : Fin q × Fin r // p.1 = ⟨0, by omega⟩ } = r := by
    have heq : { p : Fin q × Fin r // p.1 = ⟨0, by omega⟩ } ≃ Fin r :=
      { toFun := fun x ↦ x.1.2
        invFun := fun l ↦ ⟨(⟨0, by omega⟩, l), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, ha⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  omega

/-- Sharp MOSLS upper bound for `2 ≤ q, 2 ≤ r`: any mutually orthogonal family `L` of Sudoku
Latin squares of type `(q, r)` has size `Fintype.card ι ≤ q * r - max q r`. -/
theorem card_le_mul_sub_max_of_mosls {ι : Type*} [Fintype ι] {q r : ℕ}
    (hq : 2 ≤ q) (hr : 2 ≤ r) {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m, IsSudoku (L m)) :
    Fintype.card ι ≤ q * r - max q r := by
  have h1 := card_le_mul_sub_right_of_mosls hq (by omega : 1 ≤ r) hL hSud
  have h2 := card_le_mul_sub_right_of_mosls hr (by omega : 1 ≤ q)
    (areMutuallyOrthogonal_sudokuTranspose hL) (fun m ↦ (hSud m).transpose)
  rw [mul_comm r q] at h2
  omega

private lemma trace_molsAdjMatrix_mul_moslsBProj {ι : Type*} [Fintype ι] {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m, IsSudoku (L m)) (j : Fin 4) :
    (molsAdjMatrix L * moslsBProj q r j).trace = match j with
      | 0 => (q : ℝ) * (r : ℝ) * ((q : ℝ) + (r : ℝ) - 2)
      | 1 => -2 * (q : ℝ) * (r : ℝ) * ((q : ℝ) - 1) * ((r : ℝ) - 1)
      | 2 => (q : ℝ) * (r : ℝ) * ((q : ℝ) - 2) * ((r : ℝ) - 1)
      | 3 => (q : ℝ) * (r : ℝ) * ((r : ℝ) - 2) * ((q : ℝ) - 1) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  let e := sudokuBlockCoordEquiv q r
  let D : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ :=
    (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ (allOnes (Fin r) ℝ - 1) +
      (allOnes (Fin q) ℝ - 1) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)
  have hdiag : ∀ b : Fin r × Fin q,
      (Matrix.of fun p₁ p₂ : Fin q × Fin r ↦
        molsAdjMatrix L (e (b, p₁)) (e (b, p₂))) = D := fun b ↦ by
    rw [molsAdjMatrix_def, molsAdjMatrixFinset_eq_rook_add_sum_symbol hL Finset.univ]
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, molsRookAdjMatrix_apply,
      molsSymbolOnlyAdjMatrix_apply, sudokuBlockCoordEquiv_apply, e]
    have hno : ∀ m : ι, ¬ ((sudokuRowEquiv q r (b.1, k₁)) ≠ sudokuRowEquiv q r (b.1, k₂) ∧
        sudokuColEquiv q r (b.2, l₁) ≠ sudokuColEquiv q r (b.2, l₂) ∧
        L m (sudokuRowEquiv q r (b.1, k₁)) (sudokuColEquiv q r (b.2, l₁)) =
          L m (sudokuRowEquiv q r (b.1, k₂)) (sudokuColEquiv q r (b.2, l₂))) := by
      rintro m ⟨hk, _, he⟩
      have he' : Function.uncurry (sudokuBlock (L m) b.1 b.2) (k₁, l₁) =
          Function.uncurry (sudokuBlock (L m) b.1 b.2) (k₂, l₂) := he
      exact hk (congrArg (fun k ↦ sudokuRowEquiv q r (b.1, k))
        (Prod.ext_iff.mp ((hSud m).block_injective b.1 b.2 he')).1)
    have hsum0 : ∑ m : ι,
        (if sudokuRowEquiv q r (b.1, k₁) ≠ sudokuRowEquiv q r (b.1, k₂) ∧
            sudokuColEquiv q r (b.2, l₁) ≠ sudokuColEquiv q r (b.2, l₂) ∧
            L m (sudokuRowEquiv q r (b.1, k₁)) (sudokuColEquiv q r (b.2, l₁)) =
              L m (sudokuRowEquiv q r (b.1, k₂)) (sudokuColEquiv q r (b.2, l₂))
          then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        by_cases hk : sudokuRowEquiv q r (b.1, k₁) = sudokuRowEquiv q r (b.1, k₂) <;>
          by_cases hl : sudokuColEquiv q r (b.2, l₁) = sudokuColEquiv q r (b.2, l₂)
        · simp [hk, hl]
        · simp [hk]
        · simp [hl]
        · have hne : L m (sudokuRowEquiv q r (b.1, k₁)) (sudokuColEquiv q r (b.2, l₁)) ≠
              L m (sudokuRowEquiv q r (b.1, k₂)) (sudokuColEquiv q r (b.2, l₂)) :=
            fun he ↦ hno m ⟨hk, hl, he⟩
          simp [hne]
    rw [hsum0, add_zero]
    have hr_iff : sudokuRowEquiv q r (b.1, k₁) = sudokuRowEquiv q r (b.1, k₂) ↔ k₁ = k₂ := by
      rw [(sudokuRowEquiv q r).injective.eq_iff, Prod.ext_iff]; simp
    have hc_iff : sudokuColEquiv q r (b.2, l₁) = sudokuColEquiv q r (b.2, l₂) ↔ l₁ = l₂ := by
      rw [(sudokuColEquiv q r).injective.eq_iff, Prod.ext_iff]; simp
    have hne_iff : (sudokuRowEquiv q r (b.1, k₁), sudokuColEquiv q r (b.2, l₁)) ≠
        (sudokuRowEquiv q r (b.1, k₂), sudokuColEquiv q r (b.2, l₂)) ↔ k₁ ≠ k₂ ∨ l₁ ≠ l₂ := by
      rw [ne_eq, Prod.ext_iff, hr_iff, hc_iff]; tauto
    by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂ <;>
      simp [D, hne_iff, hr_iff, hc_iff, hk, hl]
  have htr_eq : (molsAdjMatrix L * moslsBProj q r j).trace =
      ((q * r : ℕ) : ℝ) * (D * moslsBBlockProj q r j).trace := by
    let M' : Matrix ((Fin r × Fin q) × (Fin q × Fin r))
        ((Fin r × Fin q) × (Fin q × Fin r)) ℝ :=
      Matrix.reindex e.symm e.symm (molsAdjMatrix L)
    have hM : molsAdjMatrix L = Matrix.reindexAlgEquiv ℝ ℝ e M' := by
      ext u v; simp [M', Matrix.coe_reindexAlgEquiv]
    have hB : moslsBProj q r j =
        Matrix.reindexAlgEquiv ℝ ℝ e
          ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r j) := rfl
    rw [hM, hB, ← map_mul]
    change (Matrix.reindex e e
      (M' * ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r j))).trace = _
    rw [trace_reindex, Matrix.trace]
    have hb_eq : ∀ b : Fin r × Fin q,
        ∑ p : Fin q × Fin r,
          (M' * ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBBlockProj q r j))
            (b, p) (b, p) =
        (D * moslsBBlockProj q r j).trace := fun b ↦ by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b]
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        have heq : M' (b, p) (b, p') = D p p' := by
          rw [← hdiag b]; simp [M', Matrix.reindex_apply, Matrix.submatrix_apply, e]
        simp [heq]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun p' _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [Fintype.sum_prod_type]
    simp only [Matrix.diag_apply]
    simp_rw [hb_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  have hD_exp : D =
      ((q : ℝ) + (r : ℝ) - 2) • moslsBBlockProj q r 0 +
      (-2 : ℝ) • moslsBBlockProj q r 1 +
      ((q : ℝ) - 2) • moslsBBlockProj q r 2 +
      ((r : ℝ) - 2) • moslsBBlockProj q r 3 := by
    have hPq : (1 : Matrix (Fin q) (Fin q) ℝ) = allOnesProj q + allOnesPerp q :=
      (allOnesProj_add_allOnesPerp q).symm
    have hPr : (1 : Matrix (Fin r) (Fin r) ℝ) = allOnesProj r + allOnesPerp r :=
      (allOnesProj_add_allOnesPerp r).symm
    simp only [D]
    conv_lhs =>
      rw [allOnes_sub_one_eq_proj_add_perp q, allOnes_sub_one_eq_proj_add_perp r, hPq, hPr]
    simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
      Matrix.kronecker_smul, moslsBBlockProj]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htr_j : (D * moslsBBlockProj q r j).trace =
      (![(q : ℝ) + (r : ℝ) - 2, -2, (q : ℝ) - 2, (r : ℝ) - 2] j) *
        (moslsBBlockProj q r j).trace := by
    rw [hD_exp, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      moslsBBlockProj_mul_moslsBBlockProj, moslsBBlockProj_mul_moslsBBlockProj,
      moslsBBlockProj_mul_moslsBBlockProj, moslsBBlockProj_mul_moslsBBlockProj]
    fin_cases j <;> simp
  rw [htr_eq, htr_j, trace_moslsBBlockProj]
  fin_cases j <;> push_cast <;> ring

private def moslsMult (q r f : ℕ) : Fin 3 → Fin 4 → ℕ
  | 0, 0 => 1
  | 0, _ => 0
  | 1, 0 => q + r - 2
  | 1, 1 => f * (q - 1) * (r - 1)
  | 1, 2 => (r - 1) * (q + f)
  | 1, 3 => (q - 1) * (r + f)
  | 2, 0 => (q - 1) * (r - 1)
  | 2, 1 => (q - 1) * (r - 1) * (q * r - f)
  | 2, 2 => (r - 1) * (q * r - q - f)
  | 2, 3 => (q - 1) * (q * r - r - f)

private lemma trace_molsProj_mul_moslsBProj {ι : Type*} [Fintype ι] {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m, IsSudoku (L m)) (i : Fin 3) (j : Fin 4) :
    (![molsProj1 (Fin (q * r)), molsProj2 L, molsProj3 L] i * moslsBProj q r j).trace =
      (moslsMult q r (Fintype.card ι) i j : ℝ) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  have : Nonempty (Fin (q * r)) := ⟨⟨0, Nat.mul_pos hq hr⟩⟩
  let f : ℕ := Fintype.card ι
  have hf_bound_r : 2 ≤ q → f ≤ q * r - r := fun hq2 ↦ by
    rcases Nat.lt_or_ge r 2 with hr1 | hr2
    · have : r = 1 := by omega
      subst this
      have : Nontrivial (Fin (q * 1)) :=
        ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
      have hb := card_add_one_le_of_areMutuallyOrthogonal hL
      rw [Fintype.card_fin] at hb; change f + 1 ≤ q * 1 at hb; omega
    · have hb := card_le_mul_sub_max_of_mosls hq2 hr2 hL hSud
      change f ≤ q * r - max q r at hb; omega
  have hf_bound_q : 2 ≤ r → f ≤ q * r - q := fun hr2 ↦ by
    rcases Nat.lt_or_ge q 2 with hq1 | hq2
    · have : q = 1 := by omega
      subst this
      have : Nontrivial (Fin (1 * r)) :=
        ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
      have hb := card_add_one_le_of_areMutuallyOrthogonal hL
      rw [Fintype.card_fin] at hb; change f + 1 ≤ 1 * r at hb; omega
    · have hb := card_le_mul_sub_max_of_mosls hq2 hr2 hL hSud
      change f ≤ q * r - max q r at hb; omega
  have hf_bound_qr : 2 ≤ q → 2 ≤ r → f ≤ q * r := fun _ hr2 ↦ by
    have := hf_bound_q hr2; omega
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have htr_E0 : ∀ k : Fin 4,
      (molsProj1 (Fin (q * r)) * moslsBProj q r k).trace = (moslsMult q r f 0 k : ℝ) := by
    intro k; rw [molsProj1_mul_moslsBProj]
    fin_cases k <;> simp [moslsMult, trace_molsProj1]
  have htr_E1 : ∀ k : Fin 4,
      (molsProj2 L * moslsBProj q r k).trace = (moslsMult q r f 1 k : ℝ) := fun k ↦ by
    rw [molsProj2_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, htr_E0 k, Fintype.card_fin,
      trace_molsAdjMatrix_mul_moslsBProj hq hr hL hSud k, trace_moslsBProj]
    have h2 : ((q + r - 2 : ℕ) : ℝ) = (q : ℝ) + (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q + r), Nat.cast_add]; norm_num
    fin_cases k <;> simp only [moslsMult, smul_eq_mul] <;> dsimp only [f]
    · rw [h2]; push_cast; field_simp [hq_ne, hr_ne]; ring
    · push_cast; rw [hq1, hr1]; field_simp [hq_ne, hr_ne]; ring
    · push_cast; rw [hr1]; field_simp [hq_ne, hr_ne]; ring
    · push_cast; rw [hq1]; field_simp [hq_ne, hr_ne]; ring
  have htr_E2 : ∀ k : Fin 4,
      (molsProj3 L * moslsBProj q r k).trace = (moslsMult q r f 2 k : ℝ) := fun k ↦ by
    rw [molsProj3_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_sub, htr_E0 k, htr_E1 k, trace_moslsBProj]
    fin_cases k
    · have h2 : ((q + r - 2 : ℕ) : ℝ) = (q : ℝ) + (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ q + r), Nat.cast_add]; norm_num
      simp only [moslsMult]; push_cast; rw [hq1, hr1, h2]; ring
    · simp only [moslsMult]
      rcases Nat.lt_or_ge q 2 with hq1' | hq2
      · have : q = 1 := by omega
        subst this; simp
      · rcases Nat.lt_or_ge r 2 with hr1' | hr2
        · have : r = 1 := by omega
          subst this; simp
        · have hsub : ((q * r - f : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) - (f : ℝ) := by
            rw [Nat.cast_sub (hf_bound_qr hq2 hr2), Nat.cast_mul]
          push_cast; rw [hq1, hr1, hsub]; ring
    · simp only [moslsMult]
      rcases Nat.lt_or_ge r 2 with hr1' | hr2
      · have : r = 1 := by omega
        subst this; simp
      · have hsub : ((q * r - q - f : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) - (q : ℝ) - (f : ℝ) := by
          rw [Nat.cast_sub (hf_bound_q hr2), Nat.cast_sub (Nat.le_mul_of_pos_right q hr),
            Nat.cast_mul]
        push_cast; rw [hr1, hsub]; ring
    · simp only [moslsMult]
      rcases Nat.lt_or_ge q 2 with hq1' | hq2
      · have : q = 1 := by omega
        subst this; simp
      · have hsub : ((q * r - r - f : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) - (r : ℝ) - (f : ℝ) := by
          rw [Nat.cast_sub (hf_bound_r hq2), Nat.cast_sub (Nat.le_mul_of_pos_left r hq),
            Nat.cast_mul]
        push_cast; rw [hq1, hsub]; ring
  fin_cases i
  · exact htr_E0 j
  · exact htr_E1 j
  · exact htr_E2 j

private lemma replicate_sum_filter {α κ : Type*} (s : Finset κ) (m : κ → ℕ) (v : α) :
    Multiset.replicate (∑ i ∈ s, m i) v = ∑ i ∈ s, Multiset.replicate (m i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.replicate_add, ih]

private lemma sum_filter_eq_sum {α β : Type*} [DecidableEq β] [AddCommMonoid α]
    (s : Finset (Fin 4)) (b : Fin 4 → β) (g : Fin 4 → α) :
    ∑ v ∈ s.image b, ∑ j ∈ s.filter (fun j ↦ b j = v), g j = ∑ j ∈ s, g j := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h1, _⟩ ↦ h1, fun hj ↦ ⟨b j, ⟨j, hj, rfl⟩, hj, rfl⟩⟩
  · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)

/-- **MOSLS Graph Spectrum under Commutation** (`\label{thm:ev1}`, `main.tex:363-373`):
for any mutually orthogonal family `L : ι → LatinSquare (Fin (q * r))` of Sudoku Latin squares
(`0 < q`, `0 < r`) such that `molsAdjMatrix L` and `moslsB q r` commute, the spectrum multiset of
`moslsGraph L Finset.univ` is given explicitly by `θ_i + b_j` with multiplicities `m_{i, j}`. -/
theorem spectrumMultiset_moslsGraph_of_commute {ι : Type*} [Fintype ι] {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m, IsSudoku (L m))
    (hComm : Commute (molsAdjMatrix L) (moslsB q r)) :
    (moslsGraph L Finset.univ).spectrumMultiset =
      Multiset.replicate 1 (((q : ℝ) - 1) * ((r : ℝ) - 1) +
          ((q : ℝ) * (r : ℝ) - 1) * ((Fintype.card ι : ℝ) + 2)) +
      Multiset.replicate (q + r - 2)
          (((q : ℝ) - 1) * ((r : ℝ) - 1) + (q : ℝ) * (r : ℝ) - 2 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (r - 1))
          (((q : ℝ) - 1) * ((r : ℝ) - 1) - 2 - (Fintype.card ι : ℝ)) +
      Multiset.replicate (Fintype.card ι * (q - 1) * (r - 1))
          ((q : ℝ) * (r : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((r - 1) * (q + Fintype.card ι))
          ((q : ℝ) * (r : ℝ) - (q : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (r + Fintype.card ι))
          ((q : ℝ) * (r : ℝ) - (r : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (r - 1) * (q * r - Fintype.card ι))
          (-1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((r - 1) * (q * r - q - Fintype.card ι))
          (-(q : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (q * r - r - Fintype.card ι))
          (-(r : ℝ) - 1 - (Fintype.card ι : ℝ)) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  have : Nonempty (Fin (q * r)) := ⟨⟨0, Nat.mul_pos hq hr⟩⟩
  let f : ℕ := Fintype.card ι
  let E : Fin 3 → Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
    ![molsProj1 (Fin (q * r)), molsProj2 L, molsProj3 L]
  have hE_symm : ∀ i, (E i).IsSymm := fun i ↦ by
    fin_cases i
    · exact transpose_molsProj1 _
    · exact transpose_molsProj2 _
    · exact transpose_molsProj3 _
  have hE_mul : ∀ i j, E i * E j = if i = j then E i else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    exacts [molsProj1_mul_self _, molsProj1_mul_molsProj2 hL, molsProj1_mul_molsProj3 hL,
      molsProj2_mul_molsProj1 hL, molsProj2_mul_self hL, molsProj2_mul_molsProj3 hL,
      molsProj3_mul_molsProj1 hL, molsProj3_mul_molsProj2 hL, molsProj3_mul_self hL]
  have hE_sum : ∑ i : Fin 3, E i = 1 := by
    rw [Fin.sum_univ_three]; exact molsProj1_add_molsProj2_add_molsProj3 L
  let S : Finset ℝ := Finset.univ.image (moslsBEig q r)
  let G : ℝ → Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
    fun v ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ moslsBEig q r j = v), moslsBProj q r j
  have hG_symm : ∀ v, (G v).IsSymm := fun v ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (isSymm_moslsBProj q r j).eq
  have hG_mul : ∀ v₁ v₂ : ℝ, G v₁ * G v₂ = if v₁ = v₂ then G v₁ else 0 := fun v₁ v₂ ↦ by
    simp only [G, Finset.sum_mul, Finset.mul_sum]; simp_rw [moslsBProj_mul_moslsBProj]
    by_cases hv : v₁ = v₂
    · subst hv; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ by split_ifs with h <;> [exact absurd h hne; rfl])
        (fun h ↦ absurd hj₁ h)]; simp
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun j₂ hj₂ ↦ ?_
      split_ifs with h
      · exfalso; subst h
        exact hv ((Finset.mem_filter.mp hj₂).2.symm.trans (Finset.mem_filter.mp hj₁).2)
      · rfl
  have hG_sum : ∑ v ∈ S, G v = 1 := by
    calc ∑ v ∈ S, G v
        = ∑ j : Fin 4, moslsBProj q r j := sum_filter_eq_sum Finset.univ (moslsBEig q r) _
      _ = 1 := sum_moslsBProj q r
  have hG_comm_A : ∀ v : ℝ, Commute (molsAdjMatrix L) (G v) := fun v ↦
    commute_of_commute_idempotent_sum (moslsBProj q r) (moslsBProj_mul_moslsBProj q r)
      (sum_moslsBProj q r) (moslsBEig q r) (spectral_decomp_moslsB q r).symm hComm v
  have hG_comm_E : ∀ (i : Fin 3) (v : ℝ), Commute (E i) (G v) := fun i v ↦ by
    have hE0 : Commute (E 0) (G v) := by
      rw [Commute, SemiconjBy]; simp only [E, G, Matrix.cons_val_zero, Matrix.mul_sum,
        Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [molsProj1_mul_moslsBProj, moslsBProj_mul_molsProj1]
    have hE1 : Commute (E 1) (G v) := by
      change Commute (molsProj2 L) (G v)
      rw [molsProj2_def]
      exact ((hG_comm_A v).add_left (Commute.smul_left (Commute.one_left (G v)) _)).smul_left _
        |>.sub_left (Commute.smul_left hE0 _)
    fin_cases i
    · exact hE0
    · exact hE1
    · change Commute (molsProj3 L) (G v)
      rw [molsProj3_def]
      exact ((Commute.one_left _).sub_left hE0).sub_left hE1
  let P : (Fin 3 × S) → Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
    fun iv ↦ E iv.1 * G iv.2.1
  have hP_symm : ∀ iv, (P iv).IsSymm := fun ⟨i, v, _⟩ ↦ by
    dsimp only [P]
    rw [Matrix.IsSymm, Matrix.transpose_mul, (hG_symm v).eq, (hE_symm i).eq, (hG_comm_E i v).eq]
  have hP_mul : ∀ iv₁ iv₂, P iv₁ * P iv₂ = if iv₁ = iv₂ then P iv₁ else 0 := by
    rintro ⟨i₁, v₁, hv₁⟩ ⟨i₂, v₂, hv₂⟩
    calc (E i₁ * G v₁) * (E i₂ * G v₂)
        = (E i₁ * (G v₁ * E i₂)) * G v₂ := by simp only [Matrix.mul_assoc]
      _ = (E i₁ * (E i₂ * G v₁)) * G v₂ := by rw [(hG_comm_E i₂ v₁).eq]
      _ = (E i₁ * E i₂) * (G v₁ * G v₂) := by simp only [Matrix.mul_assoc]
      _ = if (i₁, (⟨v₁, hv₁⟩ : S)) = (i₂, ⟨v₂, hv₂⟩) then P (i₁, ⟨v₁, hv₁⟩) else 0 := by
          rw [hE_mul i₁ i₂, hG_mul v₁ v₂]
          by_cases hi : i₁ = i₂ <;> by_cases hv : v₁ = v₂ <;>
            simp [P, hi, hv, Prod.ext_iff, Subtype.ext_iff]
  have hP_sum : ∑ iv : Fin 3 × S, P iv = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : Fin 3, ∑ v : S, E i * G v.1
        = ∑ i : Fin 3, E i * ∑ v : S, G v.1 :=
          Finset.sum_congr rfl fun i _ ↦ (Matrix.mul_sum _ _ _).symm
      _ = ∑ i : Fin 3, E i * ∑ v ∈ S, G v := Finset.sum_congr rfl fun i _ ↦ by
            congr 1; exact Finset.sum_coe_sort S G
      _ = ∑ i : Fin 3, E i := by simp [hG_sum]
      _ = 1 := hE_sum
  let θ : Fin 3 → ℝ :=
    ![((f : ℝ) + 2) * ((q : ℝ) * (r : ℝ) - 1),
      (q : ℝ) * (r : ℝ) - (f : ℝ) - 2, -(f : ℝ) - 2]
  let c : Fin 3 × S → ℝ := fun iv ↦ θ iv.1 + iv.2.1
  have hA_decomp : ∑ i : Fin 3, θ i • E i = molsAdjMatrix L := by
    rw [Fin.sum_univ_three]
    simpa [θ, E, f, Fintype.card_fin] using spectral_decomp_molsAdjMatrix L
  have hB_decomp : ∑ v ∈ S, v • G v = moslsB q r := by
    calc ∑ v ∈ S, v • G v
        = ∑ v ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ moslsBEig q r j = v), v • moslsBProj q r j :=
          Finset.sum_congr rfl fun v _ ↦ Finset.smul_sum
      _ = ∑ v ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ moslsBEig q r j = v),
            moslsBEig q r j • moslsBProj q r j := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j : Fin 4, moslsBEig q r j • moslsBProj q r j :=
          sum_filter_eq_sum Finset.univ (moslsBEig q r) _
      _ = moslsB q r := spectral_decomp_moslsB q r
  have hAB_sum : ∑ iv : Fin 3 × S, c iv • P iv = molsAdjMatrix L + moslsB q r := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (i : Fin 3) (v : S),
        c (i, v) • P (i, v) = θ i • E i * G v.1 + E i * (v.1 • G v.1) := fun i v ↦ by
      dsimp only [c, P]; rw [add_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin 3, ∑ v : S, θ i • E i * G v.1 = molsAdjMatrix L := by
      have hh : ∀ i : Fin 3, ∑ v : S, θ i • E i * G v.1 = θ i • E i := fun i ↦ by
        rw [← Matrix.mul_sum, Finset.sum_coe_sort S G, hG_sum, Matrix.mul_one]
      simp_rw [hh, hA_decomp]
    have h2 : ∑ i : Fin 3, ∑ v : S, E i * (v.1 • G v.1) = moslsB q r := by
      rw [Finset.sum_comm]
      have hh : ∀ v : S, ∑ i : Fin 3, E i * (v.1 • G v.1) = v.1 • G v.1 := fun v ↦ by
        rw [← Matrix.sum_mul, hE_sum, Matrix.one_mul]
      simp_rw [hh, Finset.sum_coe_sort S (fun v ↦ v • G v), hB_decomp]
    rw [h1, h2]
  have hMosls_adj : (moslsGraph L Finset.univ).adjMatrix ℝ = molsAdjMatrix L + moslsB q r := by
    rw [← moslsAdjMatrixFinset_def, ← moslsAdjMatrix_def]
    exact adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB fun m _ ↦ hSud m
  obtain ⟨m, hm_tr, hroots⟩ :=
    roots_charpoly_sum_smul_of_idempotents P hP_symm hP_mul hP_sum c
  have hspec_eq : (moslsGraph L Finset.univ).spectrumMultiset =
      ∑ i : Fin 3, ∑ v : S, Multiset.replicate (m (i, v)) (θ i + v.1) := by
    rw [SimpleGraph.spectrumMultiset_def, hMosls_adj, ← hAB_sum, hroots, Fintype.sum_prod_type]
  have hm_eq : ∀ (i : Fin 3) (v : S),
      m (i, v) = ∑ j ∈ Finset.univ.filter (fun j ↦ moslsBEig q r j = v.1),
        moslsMult q r f i j := by
    intro i v
    apply Nat.cast_injective (R := ℝ)
    rw [hm_tr (i, v)]
    simp only [P, G, Matrix.mul_sum, Matrix.trace_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ trace_molsProj_mul_moslsBProj hq hr hL hSud i j
  rw [hspec_eq]
  have hrow_sum : ∀ i : Fin 3,
      (∑ v : S, Multiset.replicate (m (i, v)) (θ i + v.1)) =
      ∑ j : Fin 4, Multiset.replicate (moslsMult q r f i j) (θ i + moslsBEig q r j) := fun i ↦ by
    have hstep : ∀ v : S,
        Multiset.replicate (m (i, v)) (θ i + v.1) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ moslsBEig q r j = v.1),
          Multiset.replicate (moslsMult q r f i j) (θ i + moslsBEig q r j) := fun v ↦ by
      rw [hm_eq i v, replicate_sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    simp_rw [hstep, Finset.sum_coe_sort S
      (fun v ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ moslsBEig q r j = v),
        Multiset.replicate (moslsMult q r f i j) (θ i + moslsBEig q r j))]
    exact sum_filter_eq_sum Finset.univ (moslsBEig q r)
      (fun j ↦ Multiset.replicate (moslsMult q r f i j) (θ i + moslsBEig q r j))
  simp_rw [hrow_sum, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [moslsMult, θ, moslsBEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Multiset.replicate_zero, add_zero]
  rw [show ((f : ℝ) + 2) * ((q : ℝ) * (r : ℝ) - 1) + ((q : ℝ) - 1) * ((r : ℝ) - 1) =
      ((q : ℝ) - 1) * ((r : ℝ) - 1) + ((q : ℝ) * (r : ℝ) - 1) * ((f : ℝ) + 2) from by ring,
    show ((q : ℝ) * (r : ℝ) - (f : ℝ) - 2) + ((q : ℝ) - 1) * ((r : ℝ) - 1) =
      ((q : ℝ) - 1) * ((r : ℝ) - 1) + (q : ℝ) * (r : ℝ) - 2 - (f : ℝ) from by ring,
    show ((q : ℝ) * (r : ℝ) - (f : ℝ) - 2) + 1 = (q : ℝ) * (r : ℝ) - 1 - (f : ℝ) from by ring,
    show ((q : ℝ) * (r : ℝ) - (f : ℝ) - 2) + (1 - (q : ℝ)) =
      (q : ℝ) * (r : ℝ) - (q : ℝ) - 1 - (f : ℝ) from by ring,
    show ((q : ℝ) * (r : ℝ) - (f : ℝ) - 2) + (1 - (r : ℝ)) =
      (q : ℝ) * (r : ℝ) - (r : ℝ) - 1 - (f : ℝ) from by ring,
    show (-(f : ℝ) - 2) + ((q : ℝ) - 1) * ((r : ℝ) - 1) =
      ((q : ℝ) - 1) * ((r : ℝ) - 1) - 2 - (f : ℝ) from by ring,
    show (-(f : ℝ) - 2) + 1 = -1 - (f : ℝ) from by ring,
    show (-(f : ℝ) - 2) + (1 - (q : ℝ)) = -(q : ℝ) - 1 - (f : ℝ) from by ring,
    show (-(f : ℝ) - 2) + (1 - (r : ℝ)) = -(r : ℝ) - 1 - (f : ℝ) from by ring]
  abel

/-- **MOSLS Graph Spectrum for Block-Permutational Squares** (combining `\label{lem:1}` and
`\label{thm:ev1}`): for mutually orthogonal block-permutational Sudoku Latin squares `L` (`0 < q`,
`0 < r`), `moslsGraph L Finset.univ` has the closed-form spectrum of `\label{thm:ev1}`. -/
theorem spectrumMultiset_moslsGraph_of_isBlockPermutational {ι : Type*} [Fintype ι] {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m, IsSudoku (L m))
    (hBP : ∀ m, IsBlockPermutational (L m)) :
    (moslsGraph L Finset.univ).spectrumMultiset =
      Multiset.replicate 1 (((q : ℝ) - 1) * ((r : ℝ) - 1) +
          ((q : ℝ) * (r : ℝ) - 1) * ((Fintype.card ι : ℝ) + 2)) +
      Multiset.replicate (q + r - 2)
          (((q : ℝ) - 1) * ((r : ℝ) - 1) + (q : ℝ) * (r : ℝ) - 2 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (r - 1))
          (((q : ℝ) - 1) * ((r : ℝ) - 1) - 2 - (Fintype.card ι : ℝ)) +
      Multiset.replicate (Fintype.card ι * (q - 1) * (r - 1))
          ((q : ℝ) * (r : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((r - 1) * (q + Fintype.card ι))
          ((q : ℝ) * (r : ℝ) - (q : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (r + Fintype.card ι))
          ((q : ℝ) * (r : ℝ) - (r : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (r - 1) * (q * r - Fintype.card ι))
          (-1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((r - 1) * (q * r - q - Fintype.card ι))
          (-(q : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (q * r - r - Fintype.card ι))
          (-(r : ℝ) - 1 - (Fintype.card ι : ℝ)) :=
  spectrumMultiset_moslsGraph_of_commute hq hr hL hSud
    (commute_molsAdjMatrix_moslsB_of_isBlockPermutational hL hSud hBP)

end UpperBoundAndSpectrum

/-! ### 4. Explicit Order-4 and Order-6 Examples (`main.tex:431-493`) -/

section Examples

/-- Family `![orderFourMols1, orderFourMols2]` of two orthogonal order-`4` Sudoku Latin squares
of type `(2, 2)` (`main.tex:431-445`). -/
def orderFourMosls : Fin 2 → LatinSquare (Fin (2 * 2))
  | 0 => orderFourMols1
  | 1 => orderFourMols2

/-- `orderFourMosls` is mutually orthogonal. -/
theorem areMutuallyOrthogonal_orderFourMosls : AreMutuallyOrthogonal orderFourMosls := by
  intro i j hij; fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, orthogonal_orderFourMols1_orderFourMols2,
    orthogonal_orderFourMols1_orderFourMols2.symm, absurd rfl hij]

/-- Both squares in `orderFourMosls` are Sudoku Latin squares of type `(2, 2)`. -/
theorem isSudoku_orderFourMosls (m : Fin 2) : IsSudoku (orderFourMosls m) (q := 2) (r := 2) := by
  rw [isSudoku_iff_injective]; fin_cases m <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Both squares in `orderFourMosls` are block-permutational of type `(2, 2)`. -/
theorem isBlockPermutational_orderFourMosls (m : Fin 2) :
    IsBlockPermutational (orderFourMosls m) (q := 2) (r := 2) := by
  rw [isBlockPermutational_iff_exists_perm]; intro i₁ i₂ j₁ j₂
  have h0 : ∀ (k₀ i j : Fin 2), ∃ (σ τ : Equiv.Perm (Fin 2)), ∀ k l,
      sudokuBlock (orderFourMosls k₀) (q := 2) (r := 2) i j k l =
        sudokuBlock (orderFourMosls k₀) (q := 2) (r := 2) 0 0 (σ k) (τ l) := by
    let s := Equiv.swap (0 : Fin 2) 1
    let P : Fin 2 → Fin 2 → Fin 2 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) :=
      ![![![(1, 1), (s, s)], ![(s, s), (1, 1)]], ![![(1, 1), (s, 1)], ![(1, s), (s, s)]]]
    intro k₀ i j; refine ⟨(P k₀ i j).1, (P k₀ i j).2, fun k l ↦ ?_⟩
    fin_cases k₀ <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  obtain ⟨σ₁, τ₁, h₁⟩ := h0 m i₁ j₁; obtain ⟨σ₂, τ₂, h₂⟩ := h0 m i₂ j₂
  refine ⟨σ₂⁻¹ * σ₁, τ₂⁻¹ * τ₁, fun k l ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, h₁, h₂, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Spectrum of the order-`4` MOSLS graph (`main.tex:471`):
`Spec(A_{[2], MOSLS}) = {[13]^1, [1]^4, [-1]^8, [-3]^3}`. -/
theorem spectrumMultiset_moslsGraph_orderFour :
    (moslsGraph orderFourMosls Finset.univ).spectrumMultiset =
      Multiset.replicate 1 13 + Multiset.replicate 4 1 +
        Multiset.replicate 8 (-1) + Multiset.replicate 3 (-3) := by
  rw [spectrumMultiset_moslsGraph_of_isBlockPermutational (q := 2) (r := 2) (by omega) (by omega)
    areMutuallyOrthogonal_orderFourMosls isSudoku_orderFourMosls
    isBlockPermutational_orderFourMosls, Fintype.card_fin]
  ext x; simp only [Multiset.count_add, Multiset.count_replicate]; norm_num
  rcases eq_or_ne x 13 with rfl | h13; · norm_num
  rcases eq_or_ne x 1 with rfl | h1; · norm_num
  rcases eq_or_ne x (-1) with rfl | hm1; · norm_num
  rcases eq_or_ne x (-3) with rfl | hm3; · norm_num
  simp [h13.symm, h1.symm, hm1.symm, hm3.symm]

/-- Explicit `6 × 6` table for the order-`6` Sudoku Latin square of type `(2, 3)` (`0`-indexed,
corresponding to `main.tex:478-486`). -/
def orderSixTable : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![3, 4, 5, 0, 1, 2], ![1, 2, 0, 4, 5, 3],
    ![4, 5, 3, 1, 2, 0], ![2, 0, 1, 5, 3, 4], ![5, 3, 4, 2, 0, 1]]

/-- Explicit order-`6` Sudoku Latin square of type `(2, 3)` (`main.tex:478-486`). -/
def orderSixSudoku : LatinSquare (Fin (2 * 3)) where
  toFun := orderSixTable
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Definitional expansion of `orderSixSudoku`. -/
theorem orderSixSudoku_def (i j : Fin (2 * 3)) :
    orderSixSudoku i j = orderSixTable i j := rfl

@[simp, grind =]
theorem orderSixSudoku_apply (i j : Fin (2 * 3)) :
    orderSixSudoku i j = orderSixTable i j := rfl

/-- `orderSixSudoku` is a Sudoku Latin square of type `(2, 3)`. -/
theorem isSudoku_orderSixSudoku : IsSudoku orderSixSudoku (q := 2) (r := 3) := by
  rw [isSudoku_iff_injective]; intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `orderSixSudoku` is block-permutational of type `(2, 3)`. -/
theorem isBlockPermutational_orderSixSudoku :
    IsBlockPermutational orderSixSudoku (q := 2) (r := 3) := by
  rw [isBlockPermutational_iff_exists_perm]; intro i₁ i₂ j₁ j₂
  let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let s := Equiv.swap (0 : Fin 2) 1
  have h0 : ∀ (i : Fin 3) (j : Fin 2), ∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
      ∀ k l, sudokuBlock orderSixSudoku (q := 2) (r := 3) i j k l =
        sudokuBlock orderSixSudoku (q := 2) (r := 3) 0 0 (σ k) (τ l) := by
    let P : Fin 3 → Fin 2 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) :=
      ![![(1, 1), (s, 1)], ![(1, c₁), (s, c₁)], ![(1, c₂), (s, c₂)]]
    intro i j; refine ⟨(P i j).1, (P i j).2, fun k l ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  obtain ⟨σ₁, τ₁, h₁⟩ := h0 i₁ j₁; obtain ⟨σ₂, τ₂, h₂⟩ := h0 i₂ j₂
  refine ⟨σ₂⁻¹ * σ₁, τ₂⁻¹ * τ₁, fun k l ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, h₁, h₂, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Spectrum of the order-`6` type-`(2, 3)` Sudoku graph (`main.tex:491`):
`Spec(A) = {[17]^1, [-5]^2, [-4]^6, [-2]^10, [-1]^2, [1]^4, [2]^6, [4]^2, [5]^3}`. -/
theorem spectrumMultiset_moslsGraph_orderSix :
    (moslsGraph (fun _ : Fin 1 ↦ orderSixSudoku) Finset.univ).spectrumMultiset =
      Multiset.replicate 1 17 + Multiset.replicate 2 (-5) + Multiset.replicate 6 (-4) +
        Multiset.replicate 10 (-2) + Multiset.replicate 2 (-1) + Multiset.replicate 4 1 +
        Multiset.replicate 6 2 + Multiset.replicate 2 4 + Multiset.replicate 3 5 := by
  let L : Fin 1 → LatinSquare (Fin (2 * 3)) := fun _ ↦ orderSixSudoku
  have hL : AreMutuallyOrthogonal L := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  change (moslsGraph L Finset.univ).spectrumMultiset = _
  rw [spectrumMultiset_moslsGraph_of_isBlockPermutational (q := 2) (r := 3) (by omega) (by omega)
    hL (fun _ ↦ isSudoku_orderSixSudoku) (fun _ ↦ isBlockPermutational_orderSixSudoku),
    Fintype.card_fin]
  ext x; simp only [Multiset.count_add, Multiset.count_replicate]; norm_num
  rcases eq_or_ne x 17 with rfl | h17; · norm_num
  rcases eq_or_ne x (-5) with rfl | hm5; · norm_num
  rcases eq_or_ne x (-4) with rfl | hm4; · norm_num
  rcases eq_or_ne x (-2) with rfl | hm2; · norm_num
  rcases eq_or_ne x (-1) with rfl | hm1; · norm_num
  rcases eq_or_ne x 1 with rfl | h1; · norm_num
  rcases eq_or_ne x 2 with rfl | h2; · norm_num
  rcases eq_or_ne x 4 with rfl | h4; · norm_num
  rcases eq_or_ne x 5 with rfl | h5; · norm_num
  simp [h17.symm, hm5.symm, hm4.symm, hm2.symm, hm1.symm, h1.symm, h2.symm, h4.symm, h5.symm]

end Examples

end Papers.arxiv_2111_04992
