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

public import Papers.arxiv_2111_04992.Preliminaries
public import Papers.arxiv_2111_04992.SudokuSquare

import Mathlib.Tactic.FinCases

/-!
# MOSLS Graphs, Adjacency Decomposition, and Quotient Eigenvalues

This module formalizes the graph definitions, adjacency decomposition, symmetries, and quotient
eigenvalue lemma (`\label{lem:quotient}`) from Section 3.2 of `arXiv:2111.04992` (S. Kubota,
S. Suda, and A. Urano, *Mutually orthogonal Sudoku Latin squares and their graphs*):

1. **Idempotent spectral decomposition (`Matrix`)**: `roots_charpoly_sum_smul_of_idempotents` and
   `commute_of_commute_idempotent_sum`.
2. **MOSLS graphs and adjacency matrices (`LatinSquare`)**: `sudokuBlockCoordEquiv`, `moslsGraph`,
   `moslsRangeGraph`, `moslsRangeGraphIso`, `moslsBlockKernel`, `moslsBlockMatrix`, `moslsB`,
   `moslsAdjMatrixFinset`, `moslsAdjMatrix`, `moslsSingletonAdjMatrix`,
   `adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB`, and symbol/transpose graph
   isomorphisms.
3. **Quotient eigenvalues (`\label{lem:quotient}`)**: `moslsQuotientNatMatrix`,
   `moslsQuotientMatrix`, `isGraphEquitablePartition_moslsGraph`,
   `spectrumMultiset_moslsQuotientMatrix`, and `roots_quotient_le_spectrumMultiset_moslsGraph`.

## Main declarations

- `roots_charpoly_sum_smul_of_idempotents`, `commute_of_commute_idempotent_sum`:
  spectra and eigenspace-commutation helpers for orthogonal symmetric idempotent families.
- `sudokuBlockCoordEquiv`, `moslsGraph`, `moslsRangeGraph`,
  `moslsRangeGraphIso`: MOSLS graphs and tuple-range isomorphism.
- `moslsGraphReindexSymbolIso`, `sudokuBlockRowPerm`,
  `sudokuBlockColPerm`, `moslsGraphBlockPermIso`,
  `moslsGraphSudokuTransposeIso`:
  symbol-relabeling, block/within-block row/column permutation, and transpose symmetries of
  MOSLS graphs.
- `moslsB`, `moslsAdjMatrixFinset`, `moslsAdjMatrix`,
  `moslsSingletonAdjMatrix`,
  `adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB`:
  adjacency decomposition `A_{F, MOSLS} = A_{F, MOLS} + B`.
- `moslsQuotientNatMatrix`, `moslsQuotientMatrix`,
  `isGraphEquitablePartition_moslsGraph`,
  `spectrumMultiset_moslsQuotientMatrix`,
  `roots_quotient_le_spectrumMultiset_moslsGraph`: equitable partition and quotient
  eigenvalue inclusion (`\label{lem:quotient}`).

## Source correspondence

Corresponds to `main.tex`, Section 3.2:
- `G_{F, MOSLS}`, `A_{F, MOSLS} = A_{F, MOLS} + B`, symmetries (`main.tex:259-304`):
  `moslsGraph`, `moslsRangeGraphIso`, `moslsB`,
  `adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB`,
  `moslsGraphReindexSymbolIso`, `moslsGraphBlockPermIso`,
  `moslsGraphSudokuTransposeIso`.
- Equitable partition quotient spectrum (`\label{lem:quotient}`, `main.tex:305-326`):
  `moslsQuotientNatMatrix`, `isGraphEquitablePartition_moslsGraph`,
  `spectrumMultiset_moslsQuotientMatrix`,
  `roots_quotient_le_spectrumMultiset_moslsGraph`.
-/

@[expose] public section

open scoped Kronecker _root_.Matrix Polynomial

namespace Papers.arxiv_2111_04992

open SimpleGraph _root_.Matrix LatinSquare

/-! ### 1. Spectra and Commutation of Orthogonal Symmetric Idempotent Families -/

section IdempotentSpectrum

/-- If `P : κ → Matrix V V ℝ` is a family of pairwise orthogonal symmetric idempotents summing to
`1`, then for any coefficient function `c : κ → ℝ`, `(∑ i, c i • P i).charpoly.roots` equals
`∑ i, Multiset.replicate (m i) (c i)` where `(m i : ℝ) = (P i).trace`. -/
theorem roots_charpoly_sum_smul_of_idempotents {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] (P : κ → Matrix V V ℝ) (hSymm : ∀ i, (P i).IsSymm)
    (hMul : ∀ i j, P i * P j = if i = j then P i else 0) (hSum : ∑ i, P i = 1) (c : κ → ℝ) :
    ∃ m : κ → ℕ, (∀ i, (m i : ℝ) = (P i).trace) ∧
      (∑ i, c i • P i).charpoly.roots = ∑ i : κ, Multiset.replicate (m i) (c i) := by
  have hComm : Pairwise (fun i j ↦ Commute (P i) (P j)) := fun i j hij ↦ by
    change P i * P j = P j * P i
    rw [hMul i j, hMul j i]
    simp [hij, Ne.symm hij]
  obtain ⟨U, hU, d, hd⟩ := exists_unitary_diag_of_isSymm_commute P hSymm hComm
  have h01 : ∀ i v, d i v = 0 ∨ d i v = 1 := fun i v ↦ by
    have hsq := congrArg (fun M : Matrix V V ℂ ↦ M v v)
      (calc (Matrix.diagonal (fun w ↦ (d i w : ℂ))) * (Matrix.diagonal (fun w ↦ (d i w : ℂ)))
          = (star U * (P i).map Complex.ofReal * U) *
              (star U * (P i).map Complex.ofReal * U) := by rw [hd i]
        _ = star U * ((P i).map Complex.ofReal *
              ((U * star U) * (P i).map Complex.ofReal)) * U := by simp only [Matrix.mul_assoc]
        _ = star U * ((P i * P i).map Complex.ofReal) * U := by
              rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
              have hmap : ((P i * P i).map Complex.ofReal) =
                  (P i).map Complex.ofReal * (P i).map Complex.ofReal := by
                ext a b; simp [Matrix.mul_apply]
              rw [hmap]
        _ = Matrix.diagonal (fun w ↦ (d i w : ℂ)) := by simp [hMul i i, hd i])
    simp only [Matrix.mul_apply, Matrix.diagonal_apply] at hsq
    have hdiag : (d i v : ℂ) * (d i v : ℂ) = (d i v : ℂ) := by simpa using hsq
    have hR : d i v * d i v = d i v := Complex.ofReal_injective (by simpa using hdiag)
    rcases mul_eq_zero.mp (by linarith : d i v * (d i v - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hd_sum : ∀ v : V, ∑ i : κ, d i v = 1 := fun v ↦ by
    have hdiag := congrArg (fun M : Matrix V V ℂ ↦ M v v)
      (calc Matrix.diagonal (fun w ↦ ((∑ i : κ, d i w : ℝ) : ℂ))
          = ∑ i : κ, Matrix.diagonal (fun w ↦ (d i w : ℂ)) := by
              ext a b; by_cases hab : a = b <;> simp [Matrix.sum_apply, hab]
        _ = ∑ i : κ, star U * (P i).map Complex.ofReal * U := by simp_rw [← hd]
        _ = star U * (∑ i : κ, P i).map Complex.ofReal * U := by
              rw [← Matrix.sum_mul, ← Matrix.mul_sum]
              congr 2; ext a b; simp [Matrix.sum_apply]
        _ = star U * (1 : Matrix V V ℂ) * U := by
              rw [hSum]
              congr 2; ext a b
              by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mem_unitaryGroup_iff'.mp hU])
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hdiag
    exact Complex.ofReal_injective (by simpa using hdiag)
  have huniq : ∀ v : V, ∃! i : κ, d i v = 1 := fun v ↦ by
    by_contra hnone
    have hnot : (∀ i, d i v = 0) ∨ ∃ i₁ i₂, i₁ ≠ i₂ ∧ d i₁ v = 1 ∧ d i₂ v = 1 := by
      by_cases hex : ∃ i, d i v = 1
      · obtain ⟨i₁, hi₁⟩ := hex
        right
        by_contra huniq'
        push Not at huniq'
        exact hnone ⟨i₁, hi₁, fun j hj ↦
          by_contra fun hne ↦ huniq' i₁ j (fun h ↦ hne h.symm) hi₁ hj⟩
      · left; intro i; exact (h01 i v).resolve_right fun h ↦ hex ⟨i, h⟩
    rcases hnot with h0 | ⟨i₁, i₂, hne, _, _⟩
    · have := hd_sum v; simp [h0] at this
    · have hs : ∑ i : κ, d i v = d i₁ v + d i₂ v +
          ∑ i ∈ (Finset.univ.erase i₁).erase i₂, d i v := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
        ring
      have hnonneg : ∀ i, 0 ≤ d i v := fun i ↦ by rcases h01 i v with h | h <;> linarith
      have htail : 0 ≤ ∑ i ∈ (Finset.univ.erase i₁).erase i₂, d i v :=
        Finset.sum_nonneg fun i _ ↦ hnonneg i
      linarith [hd_sum v]
  let idx : V → κ := fun v ↦ (huniq v).choose
  have hidx_one : ∀ v, d (idx v) v = 1 := fun v ↦ (huniq v).choose_spec.1
  have hidx_eq : ∀ v i, d i v = 1 ↔ idx v = i := fun v i ↦
    ⟨fun h ↦ ((huniq v).choose_spec.2 i h).symm, fun h ↦ h ▸ hidx_one v⟩
  have hidx_zero : ∀ v i, i ≠ idx v → d i v = 0 := fun v i hne ↦
    (h01 i v).resolve_right fun h1 ↦ hne ((hidx_eq v i).mp h1).symm
  let m : κ → ℕ := fun i ↦ (Finset.univ.filter fun v : V ↦ idx v = i).card
  refine ⟨m, fun i ↦ ?_, ?_⟩
  · have htrC : ((P i).trace : ℂ) = ((P i).map Complex.ofReal).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_sum]
    have htrU : ((P i).map Complex.ofReal).trace =
        (star U * (P i).map Complex.ofReal * U).trace := by
      rw [Matrix.trace_mul_comm (star U * (P i).map Complex.ofReal) U,
        ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
    rw [hd i, Matrix.trace_diagonal] at htrU
    have htrR : (P i).trace = ∑ v : V, d i v :=
      Complex.ofReal_injective (by simpa [htrC] using htrU)
    rw [htrR]
    have hterm : ∀ v : V, d i v = if idx v = i then (1 : ℝ) else 0 := fun v ↦ by
      by_cases hv : idx v = i
      · simp [hv, (hidx_eq v i).mpr hv]
      · simp [hv, hidx_zero v i (Ne.symm hv)]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_boole]
  · have hsum_diag : star U * (∑ i : κ, c i • P i).map Complex.ofReal * U =
        Matrix.diagonal (fun v ↦ (c (idx v) : ℂ)) := by
      have hmap : (∑ i : κ, c i • P i).map Complex.ofReal =
          ∑ i : κ, (c i : ℂ) • (P i).map Complex.ofReal := by
        ext a b; simp [Matrix.sum_apply, Complex.real_smul]
      rw [hmap, Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [Matrix.mul_smul, Matrix.smul_mul, hd]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        rw [Finset.sum_eq_single (idx a)]
        · rw [hidx_one a]; simp
        · intro i _ hi; rw [hidx_zero a i hi, Complex.ofReal_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [Matrix.sum_apply, hab]
    have hchar : (∑ i : κ, c i • P i).charpoly =
        ∏ v : V, (Polynomial.X - Polynomial.C (c (idx v))) := by
      have hC : ((∑ i : κ, c i • P i).map Complex.ofRealHom).charpoly =
          (Matrix.diagonal (fun v ↦ (c (idx v) : ℂ))).charpoly := by
        change ((∑ i : κ, c i • P i).map Complex.ofReal).charpoly = _
        rw [← hsum_diag, Matrix.charpoly_mul_comm (star U * _) U, ← Matrix.mul_assoc,
          Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
      have hmap_char : (∑ i : κ, c i • P i).charpoly.map Complex.ofRealHom =
          (∏ v : V, (Polynomial.X - Polynomial.C (c (idx v)))).map Complex.ofRealHom := by
        rw [← Matrix.charpoly_map, hC, Matrix.charpoly_diagonal, Polynomial.map_prod]
        exact Finset.prod_congr rfl fun v _ ↦ by simp
      exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective hmap_char
    rw [hchar, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ Polynomial.X_sub_C_ne_zero _)]
    have hmap : Finset.univ.val.map (fun v ↦ c (idx v)) =
        ∑ i : κ, Multiset.replicate (m i) (c i) := by
      ext x
      simp only [Multiset.count_map, Multiset.count_sum', Multiset.count_replicate]
      have hsum_eq : (∑ a : κ, if c a = x then m a else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : κ ↦ c i = x), m i :=
        (Finset.sum_filter (p := fun i : κ ↦ c i = x) (f := fun i ↦ m i)).symm
      have hcard : (Finset.univ.filter (fun v : V ↦ c (idx v) = x)).card =
          ∑ i ∈ Finset.univ.filter (fun i : κ ↦ c i = x), m i := by
        have hpart : Finset.univ.filter (fun v : V ↦ c (idx v) = x) =
            (Finset.univ.filter (fun i : κ ↦ c i = x)).biUnion
              fun i ↦ Finset.univ.filter (fun v : V ↦ idx v = i) := by
          ext v; simp
        have hdisj : Set.PairwiseDisjoint
            (↑(Finset.univ.filter (fun i : κ ↦ c i = x)) : Set κ)
            (fun i ↦ Finset.univ.filter (fun v : V ↦ idx v = i)) := by
          intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact hij ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
        rw [hpart, Finset.card_biUnion hdisj]
      rw [hsum_eq, ← hcard, ← Finset.card_val, ← Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun v _ ↦ eq_comm)
    simpa [Polynomial.roots_X_sub_C] using hmap

/-- Any matrix `A` commuting with `B = ∑ i, b i • P i` (for pairwise orthogonal idempotents
`P i` summing to `1`) commutes with each level projection `∑ i with b i = v, P i`. -/
theorem commute_of_commute_idempotent_sum {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] (P : κ → Matrix V V ℝ)
    (hMul : ∀ i j, P i * P j = if i = j then P i else 0) (hSum : ∑ i, P i = 1)
    (b : κ → ℝ) {A B : Matrix V V ℝ} (hB : B = ∑ i, b i • P i) (hComm : Commute A B)
    (v : ℝ) :
    Commute A (∑ i ∈ Finset.univ.filter (fun i ↦ b i = v), P i) := by
  let S : Finset ℝ := Finset.univ.image b
  let ts : List ℝ := (S.erase v).toList
  let c : ℝ := (ts.map (fun u ↦ v - u)).prod
  have hv_nmem : v ∉ ts := by simp [ts]
  have hc_ne : c ≠ 0 := List.prod_ne_zero fun h0 ↦ by
    obtain ⟨u, hu, he⟩ := List.mem_map.mp h0
    exact hv_nmem ((sub_eq_zero.mp he) ▸ hu)
  have hBsub : ∀ u : ℝ, B - u • (1 : Matrix V V ℝ) = ∑ i : κ, (b i - u) • P i := fun u ↦ by
    rw [hB, ← hSum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  let evalList : List ℝ → Matrix V V ℝ := fun l ↦ l.foldr (fun u acc ↦ (B - u • 1) * acc) 1
  have heval_expand : ∀ l : List ℝ,
      evalList l = ∑ i : κ, (l.map fun u ↦ b i - u).prod • P i := fun l ↦ by
    induction l with
    | nil => simp [evalList, hSum]
    | cons u l ih =>
      simp only [evalList, List.foldr_cons, List.map_cons, List.prod_cons]
      change (B - u • 1) * evalList l = _
      rw [ih, hBsub u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, hMul i i]; simp [smul_smul]
      · intro j _ hji; rw [Matrix.mul_smul, hMul i j]; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
  have heval_comm : ∀ l : List ℝ, Commute A (evalList l) := fun l ↦ by
    induction l with
    | nil => exact Commute.one_right A
    | cons u l ih =>
      simp only [evalList, List.foldr_cons]
      exact (hComm.sub_right (Commute.smul_right (Commute.one_right A) u)).mul_right ih
  have hproj : c • (∑ i ∈ Finset.univ.filter (fun i ↦ b i = v), P i) = evalList ts := by
    rw [heval_expand ts, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hbi : b i = v
    · simp [c, hbi]
    · have hmem : b i ∈ ts := Finset.mem_toList.mpr
        (Finset.mem_erase.mpr ⟨hbi, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩)
      have hzero : (ts.map fun u ↦ b i - u).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨b i, hmem, sub_self _⟩)
      simp [hbi, hzero]
  have hcomm_c : Commute A (c • ∑ i ∈ Finset.univ.filter (fun i ↦ b i = v), P i) := by
    rw [hproj]; exact heval_comm ts
  rw [← one_smul ℝ (∑ i ∈ Finset.univ.filter (fun i ↦ b i = v), P i),
    ← inv_mul_cancel₀ hc_ne, ← smul_smul]
  exact hcomm_c.smul_right c⁻¹

/-- Rank-1 orthogonal projection `(1 / n) • J_n` onto the constant vectors in `ℝ^n`. -/
noncomputable def allOnesProj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (n : ℝ)) • allOnes (Fin n) ℝ

/-- Definitional expansion of `allOnesProj`. -/
theorem allOnesProj_def (n : ℕ) :
    allOnesProj n = (1 / (n : ℝ)) • allOnes (Fin n) ℝ := rfl

@[simp, grind =]
theorem allOnesProj_apply (n : ℕ) (i j : Fin n) : allOnesProj n i j = 1 / (n : ℝ) := by
  simp [allOnesProj]

@[simp]
theorem transpose_allOnesProj (n : ℕ) : (allOnesProj n)ᵀ = allOnesProj n := by
  ext i j; simp

/-- Orthogonal complement projection `1 - (1 / n) • J_n` in `ℝ^n`. -/
noncomputable def allOnesPerp (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - allOnesProj n

/-- Definitional expansion of `allOnesPerp`. -/
theorem allOnesPerp_def (n : ℕ) : allOnesPerp n = 1 - allOnesProj n := rfl

@[simp]
theorem transpose_allOnesPerp (n : ℕ) : (allOnesPerp n)ᵀ = allOnesPerp n := by
  ext i j; by_cases hij : i = j <;> simp [allOnesPerp, hij, eq_comm]

@[simp]
theorem allOnesProj_add_allOnesPerp (n : ℕ) : allOnesProj n + allOnesPerp n = 1 := by
  simp [allOnesPerp]

@[simp]
theorem allOnesProj_mul_self (n : ℕ) [NeZero n] :
    allOnesProj n * allOnesProj n = allOnesProj n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [allOnesProj_def, Matrix.smul_mul, Matrix.mul_smul, allOnes_mul_allOnes,
    Fintype.card_fin, smul_smul, smul_smul]
  congr 1; field_simp [hn]

@[simp]
theorem allOnesProj_mul_allOnesPerp (n : ℕ) [NeZero n] :
    allOnesProj n * allOnesPerp n = 0 := by
  rw [allOnesPerp_def, Matrix.mul_sub, Matrix.mul_one, allOnesProj_mul_self, sub_self]

@[simp]
theorem allOnesPerp_mul_allOnesProj (n : ℕ) [NeZero n] :
    allOnesPerp n * allOnesProj n = 0 := by
  rw [allOnesPerp_def, Matrix.sub_mul, Matrix.one_mul, allOnesProj_mul_self, sub_self]

@[simp]
theorem allOnesPerp_mul_self (n : ℕ) [NeZero n] :
    allOnesPerp n * allOnesPerp n = allOnesPerp n := by
  rw [allOnesPerp_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    allOnesProj_mul_self]
  abel

@[simp]
theorem trace_allOnesProj (n : ℕ) [NeZero n] : (allOnesProj n).trace = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Matrix.trace]; simp [hn]

@[simp]
theorem trace_allOnesPerp (n : ℕ) [NeZero n] : (allOnesPerp n).trace = (n : ℝ) - 1 := by
  rw [allOnesPerp_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, trace_allOnesProj]

end IdempotentSpectrum

/-! ### 2. MOSLS Graphs and Adjacency Matrices -/

section MoslsGraphDefs

variable {ι : Type*}

/-- Canonical block-coordinate equivalence
`((rowBlock, colBlock), (rowInBlock, colInBlock)) ≃ (row, col)` on `Fin (q * r) × Fin (q * r)`. -/
def sudokuBlockCoordEquiv (q r : ℕ) :
    (Fin r × Fin q) × (Fin q × Fin r) ≃ Fin (q * r) × Fin (q * r) where
  toFun x := (sudokuRowEquiv q r (x.1.1, x.2.1), sudokuColEquiv q r (x.1.2, x.2.2))
  invFun p :=
    ((((sudokuRowEquiv q r).symm p.1).1, ((sudokuColEquiv q r).symm p.2).1),
     (((sudokuRowEquiv q r).symm p.1).2, ((sudokuColEquiv q r).symm p.2).2))
  left_inv x := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Definitional expansion of `sudokuBlockCoordEquiv`. -/
theorem sudokuBlockCoordEquiv_def (q r : ℕ) (x : (Fin r × Fin q) × (Fin q × Fin r)) :
    sudokuBlockCoordEquiv q r x =
      (sudokuRowEquiv q r (x.1.1, x.2.1), sudokuColEquiv q r (x.1.2, x.2.2)) := rfl

@[simp, grind =]
theorem sudokuBlockCoordEquiv_apply (q r : ℕ) (x : (Fin r × Fin q) × (Fin q × Fin r)) :
    sudokuBlockCoordEquiv q r x =
      (sudokuRowEquiv q r (x.1.1, x.2.1), sudokuColEquiv q r (x.1.2, x.2.2)) := rfl

@[simp, grind =]
theorem sudokuBlockCoordEquiv_symm_apply (q r : ℕ) (p : Fin (q * r) × Fin (q * r)) :
    (sudokuBlockCoordEquiv q r).symm p =
      ((((sudokuRowEquiv q r).symm p.1).1, ((sudokuColEquiv q r).symm p.2).1),
       (((sudokuRowEquiv q r).symm p.1).2, ((sudokuColEquiv q r).symm p.2).2)) := rfl

/-- The cell-level MOSLS graph `moslsGraph L F` on `Fin (q * r) × Fin (q * r)` of type `(q, r)`:
distinct cells are adjacent iff they share row, column, symbol in some `L k` (`k ∈ F`), or
lie in the same `q × r` Sudoku block. -/
def moslsGraph {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι) :
    SimpleGraph (Fin (q * r) × Fin (q * r)) where
  Adj u v :=
    (molsGraph L F).Adj u v ∨
      (u ≠ v ∧
        ((sudokuBlockCoordEquiv q r).symm u).1 = ((sudokuBlockCoordEquiv q r).symm v).1)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1 rfl) fun h2 ↦ h2.1 rfl⟩

/-- Definitional expansion of `moslsGraph`. -/
theorem moslsGraph_def {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι) :
    moslsGraph L F =
      { Adj := fun u v ↦ (molsGraph L F).Adj u v ∨
          (u ≠ v ∧ ((sudokuBlockCoordEquiv q r).symm u).1 =
            ((sudokuBlockCoordEquiv q r).symm v).1)
        symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
          fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1 rfl) fun h2 ↦ h2.1 rfl⟩ } := rfl

@[simp, grind =]
theorem moslsGraph_adj {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι)
    (u v : Fin (q * r) × Fin (q * r)) :
    (moslsGraph L F).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ (∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2) ∨
        ((sudokuBlockCoordEquiv q r).symm u).1 = ((sudokuBlockCoordEquiv q r).symm v).1) := by
  change (molsGraph L F).Adj u v ∨ _ ↔ _
  rw [molsGraph_adj]
  constructor
  · rintro (⟨hne, h⟩ | ⟨hne, hb⟩)
    · refine ⟨hne, ?_⟩
      rcases h with h1 | h2 | ⟨k, hk, he⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨k, hk, he⟩))
    · exact ⟨hne, Or.inr (Or.inr (Or.inr hb))⟩
  · rintro ⟨hne, h1 | h2 | ⟨k, hk, he⟩ | hb⟩
    · exact Or.inl ⟨hne, Or.inl h1⟩
    · exact Or.inl ⟨hne, Or.inr (Or.inl h2)⟩
    · exact Or.inl ⟨hne, Or.inr (Or.inr ⟨k, hk, he⟩)⟩
    · exact Or.inr ⟨hne, hb⟩

/-- Decidable adjacency instance for `moslsGraph`. -/
instance instDecidableRelMoslsGraphAdj {q r : ℕ} (L : ι → LatinSquare (Fin (q * r)))
    (F : Finset ι) : DecidableRel (moslsGraph L F).Adj := fun u v ↦
  decidable_of_iff' _ (moslsGraph_adj L F u v)

/-- The MOSLS graph realized on the `(2 + |F|)`-tuple set `C_F = Set.range (molsTuple L F)`. -/
def moslsRangeGraph {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι) :
    SimpleGraph (Set.range (molsTuple L F)) where
  Adj x y :=
    (molsRangeGraph L F).Adj x y ∨
      (x ≠ y ∧
        ((sudokuBlockCoordEquiv q r).symm (x.1 (.inl 0), x.1 (.inl 1))).1 =
          ((sudokuBlockCoordEquiv q r).symm (y.1 (.inl 0), y.1 (.inl 1))).1)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ (molsRangeGraph L F).irrefl h1) fun h2 ↦ h2.1 rfl⟩

@[simp, grind =]
theorem moslsRangeGraph_adj {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι)
    (x y : Set.range (molsTuple L F)) :
    (moslsRangeGraph L F).Adj x y ↔
      (molsRangeGraph L F).Adj x y ∨
        (x ≠ y ∧
          ((sudokuBlockCoordEquiv q r).symm (x.1 (.inl 0), x.1 (.inl 1))).1 =
            ((sudokuBlockCoordEquiv q r).symm (y.1 (.inl 0), y.1 (.inl 1))).1) := Iff.rfl

/-- Canonical graph isomorphism `moslsGraph L F ≃g moslsRangeGraph L F` for mutually orthogonal
families `L`. -/
noncomputable def moslsRangeGraphIso {q r : ℕ} {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (F : Finset ι) :
    moslsGraph L F ≃g moslsRangeGraph L F where
  toEquiv := Equiv.ofInjective (molsTuple L F) (molsTuple_injective L F)
  map_rel_iff' {u v} := by
    let e := Equiv.ofInjective (molsTuple L F) (molsTuple_injective L F)
    have hadj : (molsRangeGraph L F).Adj (e u) (e v) ↔ (molsGraph L F).Adj u v := by
      have hm := (molsRangeGraphIso L F).map_rel_iff (a := u) (b := v)
      simp only [molsHammingGraph_eq_molsGraph hL F] at hm
      exact hm
    have hne : (e u ≠ e v) ↔ u ≠ v := not_congr e.injective.eq_iff
    have heu0 : (e u).1 (.inl 0) = u.1 := rfl
    have heu1 : (e u).1 (.inl 1) = u.2 := rfl
    have hev0 : (e v).1 (.inl 0) = v.1 := rfl
    have hev1 : (e v).1 (.inl 1) = v.2 := rfl
    change (molsRangeGraph L F).Adj (e u) (e v) ∨
        (e u ≠ e v ∧
          ((sudokuBlockCoordEquiv q r).symm ((e u).1 (.inl 0), (e u).1 (.inl 1))).1 =
            ((sudokuBlockCoordEquiv q r).symm ((e v).1 (.inl 0), (e v).1 (.inl 1))).1) ↔
      (molsGraph L F).Adj u v ∨
        (u ≠ v ∧ ((sudokuBlockCoordEquiv q r).symm u).1 = ((sudokuBlockCoordEquiv q r).symm v).1)
    rw [hadj, hne, heu0, heu1, hev0, hev1]

/-- Symbol-relabeling invariance: applying symbol permutations `π k` to each square `L k` yields
an isomorphic MOSLS graph. -/
def moslsGraphReindexSymbolIso {q r : ℕ} (L : ι → LatinSquare (Fin (q * r)))
    (F : Finset ι) (π : ι → Equiv.Perm (Fin (q * r))) :
    moslsGraph L F ≃g
      moslsGraph (fun k ↦ (L k).isotopicMap (Equiv.refl _) (Equiv.refl _) (π k)) F where
  toEquiv := Equiv.refl _
  map_rel_iff' {u v} := by
    simp only [moslsGraph_adj, isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply]
    refine and_congr_right fun _ ↦ or_congr_right <| or_congr_right <| or_congr_left ?_
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ (π k).injective.eq_iff

/-- Permutation of `Fin (q * r)` induced by permuting row-blocks by `σR : Equiv.Perm (Fin r)` and
rows within each row-block `i` by `τR i : Equiv.Perm (Fin q)`. -/
def sudokuBlockRowPerm {q r : ℕ} (σR : Equiv.Perm (Fin r))
    (τR : Fin r → Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q * r)) :=
  let blockPerm : Equiv.Perm (Fin r × Fin q) :=
    { toFun := fun p ↦ (σR p.1, τR p.1 p.2)
      invFun := fun p ↦ (σR.symm p.1, (τR (σR.symm p.1)).symm p.2)
      left_inv := fun ⟨i, k⟩ ↦ by simp
      right_inv := fun ⟨i, k⟩ ↦ by simp }
  (sudokuRowEquiv q r).symm.trans (blockPerm.trans (sudokuRowEquiv q r))

/-- Permutation of `Fin (q * r)` induced by permuting column-blocks by `σC : Equiv.Perm (Fin q)`
and columns within each column-block `j` by `τC j : Equiv.Perm (Fin r)`. -/
def sudokuBlockColPerm {q r : ℕ} (σC : Equiv.Perm (Fin q))
    (τC : Fin q → Equiv.Perm (Fin r)) : Equiv.Perm (Fin (q * r)) :=
  let blockPerm : Equiv.Perm (Fin q × Fin r) :=
    { toFun := fun p ↦ (σC p.1, τC p.1 p.2)
      invFun := fun p ↦ (σC.symm p.1, (τC (σC.symm p.1)).symm p.2)
      left_inv := fun ⟨j, l⟩ ↦ by simp
      right_inv := fun ⟨j, l⟩ ↦ by simp }
  (sudokuColEquiv q r).symm.trans (blockPerm.trans (sudokuColEquiv q r))

/-- Block-respecting row and column permutations (permuting row-blocks, column-blocks, rows
within each row-block, and columns within each column-block) yield an isomorphic MOSLS graph. -/
def moslsGraphBlockPermIso {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι)
    (σR : Equiv.Perm (Fin r)) (τR : Fin r → Equiv.Perm (Fin q))
    (σC : Equiv.Perm (Fin q)) (τC : Fin q → Equiv.Perm (Fin r)) :
    moslsGraph L F ≃g
      moslsGraph (fun k ↦ (L k).isotopicMap (sudokuBlockRowPerm σR τR)
        (sudokuBlockColPerm σC τC) (Equiv.refl _)) F where
  toEquiv := (sudokuBlockRowPerm σR τR).prodCongr (sudokuBlockColPerm σC τC)
  map_rel_iff' {u v} := by
    let ρ := sudokuBlockRowPerm σR τR
    let γ := sudokuBlockColPerm σC τC
    have hρ_fst : ∀ x : Fin (q * r),
        ((sudokuRowEquiv q r).symm (ρ x)).1 = σR ((sudokuRowEquiv q r).symm x).1 := fun x ↦ by
      simp [ρ, sudokuBlockRowPerm]
    have hγ_fst : ∀ y : Fin (q * r),
        ((sudokuColEquiv q r).symm (γ y)).1 = σC ((sudokuColEquiv q r).symm y).1 := fun y ↦ by
      simp [γ, sudokuBlockColPerm]
    change (moslsGraph (fun k ↦ (L k).isotopicMap ρ γ (Equiv.refl _)) F).Adj
        (ρ u.1, γ u.2) (ρ v.1, γ v.2) ↔
      (moslsGraph L F).Adj u v
    rw [moslsGraph_adj, moslsGraph_adj]
    have hne : ((ρ u.1, γ u.2) ≠ (ρ v.1, γ v.2)) ↔ u ≠ v :=
      not_congr ((ρ.prodCongr γ).injective.eq_iff)
    have h1 : (ρ u.1 = ρ v.1) ↔ u.1 = v.1 := ρ.injective.eq_iff
    have h2 : (γ u.2 = γ v.2) ↔ u.2 = v.2 := γ.injective.eq_iff
    have hk : ∀ k, ((L k).isotopicMap ρ γ (Equiv.refl _) (ρ u.1) (γ u.2) =
        (L k).isotopicMap ρ γ (Equiv.refl _) (ρ v.1) (γ v.2)) ↔
        L k u.1 u.2 = L k v.1 v.2 := fun k ↦ by
      simp [isotopicMap_apply]
    have hblk :
        (((sudokuBlockCoordEquiv q r).symm (ρ u.1, γ u.2)).1 =
          ((sudokuBlockCoordEquiv q r).symm (ρ v.1, γ v.2)).1) ↔
        (((sudokuBlockCoordEquiv q r).symm u).1 = ((sudokuBlockCoordEquiv q r).symm v).1) := by
      simp only [sudokuBlockCoordEquiv_symm_apply, Prod.ext_iff, hρ_fst, hγ_fst,
        σR.injective.eq_iff, σC.injective.eq_iff]
    rw [hne, h1, h2, hblk]
    simp only [hk]

private lemma row_symm_cast_eq_col_symm_fst {q r : ℕ} (x : Fin (q * r)) :
    ((sudokuRowEquiv r q).symm (Fin.cast (mul_comm q r) x)).1 =
      ((sudokuColEquiv q r).symm x).1 := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr ↦
    Nat.not_lt_zero x.val (by simpa [hr] using x.isLt)
  set a := (sudokuRowEquiv r q).symm (Fin.cast (mul_comm q r) x)
  set b := (sudokuColEquiv q r).symm x
  have ha : a.2.val + r * a.1.val = x.val := by
    have h := congrArg Fin.val ((sudokuRowEquiv r q).apply_symm_apply (Fin.cast (mul_comm q r) x))
    simpa only [sudokuRowEquiv_val, Fin.val_cast] using h
  have hb : b.2.val + r * b.1.val = x.val := by
    have h := congrArg Fin.val ((sudokuColEquiv q r).apply_symm_apply x)
    simpa only [sudokuColEquiv_val] using h
  apply Fin.ext
  have ha_div := congrArg (· / r) ha
  have hb_div := congrArg (· / r) hb
  rw [Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt a.2.isLt, Nat.zero_add] at ha_div
  rw [Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt b.2.isLt, Nat.zero_add] at hb_div
  exact ha_div.trans hb_div.symm

private lemma col_symm_cast_eq_row_symm_fst {q r : ℕ} (x : Fin (q * r)) :
    ((sudokuColEquiv r q).symm (Fin.cast (mul_comm q r) x)).1 =
      ((sudokuRowEquiv q r).symm x).1 := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq ↦
    Nat.not_lt_zero x.val (by simpa [hq] using x.isLt)
  set a := (sudokuColEquiv r q).symm (Fin.cast (mul_comm q r) x)
  set b := (sudokuRowEquiv q r).symm x
  have ha : a.2.val + q * a.1.val = x.val := by
    have h := congrArg Fin.val ((sudokuColEquiv r q).apply_symm_apply (Fin.cast (mul_comm q r) x))
    simpa only [sudokuColEquiv_val, Fin.val_cast] using h
  have hb : b.2.val + q * b.1.val = x.val := by
    have h := congrArg Fin.val ((sudokuRowEquiv q r).apply_symm_apply x)
    simpa only [sudokuRowEquiv_val] using h
  apply Fin.ext
  have ha_div := congrArg (· / q) ha
  have hb_div := congrArg (· / q) hb
  rw [Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt a.2.isLt, Nat.zero_add] at ha_div
  rw [Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt b.2.isLt, Nat.zero_add] at hb_div
  exact ha_div.trans hb_div.symm

/-- Transpose invariance: transposing all squares `L k` of type `(q, r)` to type `(r, q)` yields
an isomorphic MOSLS graph. -/
def moslsGraphSudokuTransposeIso {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι) :
    moslsGraph L F ≃g moslsGraph (fun k ↦ sudokuTranspose (L k)) F where
  toEquiv :=
    ((Fin.castOrderIso (mul_comm q r)).toEquiv.prodCongr
      (Fin.castOrderIso (mul_comm q r)).toEquiv).trans (Equiv.prodComm _ _)
  map_rel_iff' {u v} := by
    let e :=
      ((Fin.castOrderIso (mul_comm q r)).toEquiv.prodCongr
        (Fin.castOrderIso (mul_comm q r)).toEquiv).trans (Equiv.prodComm _ _)
    have heu : e u = (Fin.cast (mul_comm q r) u.2, Fin.cast (mul_comm q r) u.1) := rfl
    have hev : e v = (Fin.cast (mul_comm q r) v.2, Fin.cast (mul_comm q r) v.1) := rfl
    change (moslsGraph (fun k ↦ sudokuTranspose (L k)) F).Adj (e u) (e v) ↔
      (moslsGraph L F).Adj u v
    rw [heu, hev, moslsGraph_adj, moslsGraph_adj]
    have hne :
        ((Fin.cast (mul_comm q r) u.2, Fin.cast (mul_comm q r) u.1) ≠
          (Fin.cast (mul_comm q r) v.2, Fin.cast (mul_comm q r) v.1)) ↔ u ≠ v := by
      rw [ne_eq, ne_eq, Prod.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
        Fin.ext_iff]
      simp [and_comm]
    have h1 : (Fin.cast (mul_comm q r) u.2 = Fin.cast (mul_comm q r) v.2) ↔ u.2 = v.2 := by
      simp [Fin.ext_iff]
    have h2 : (Fin.cast (mul_comm q r) u.1 = Fin.cast (mul_comm q r) v.1) ↔ u.1 = v.1 := by
      simp [Fin.ext_iff]
    have hk : ∀ k,
        (sudokuTranspose (L k) (Fin.cast (mul_comm q r) u.2) (Fin.cast (mul_comm q r) u.1) =
          sudokuTranspose (L k) (Fin.cast (mul_comm q r) v.2) (Fin.cast (mul_comm q r) v.1)) ↔
        L k u.1 u.2 = L k v.1 v.2 := fun k ↦ by
      simp [sudokuTranspose_apply, Fin.ext_iff]
    have hblk :
        (((sudokuBlockCoordEquiv r q).symm
            (Fin.cast (mul_comm q r) u.2, Fin.cast (mul_comm q r) u.1)).1 =
          ((sudokuBlockCoordEquiv r q).symm
            (Fin.cast (mul_comm q r) v.2, Fin.cast (mul_comm q r) v.1)).1) ↔
        (((sudokuBlockCoordEquiv q r).symm u).1 = ((sudokuBlockCoordEquiv q r).symm v).1) := by
      simp only [sudokuBlockCoordEquiv_symm_apply, Prod.ext_iff, row_symm_cast_eq_col_symm_fst,
        col_symm_cast_eq_row_symm_fst, and_comm]
    rw [hne, h1, h2, hblk]
    refine and_congr_right fun _ ↦ ?_
    simp only [hk]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

/-- Single-block kernel `(J_q - I_q) ⊗ₖ (J_r - I_r)` capturing cells in the same block sharing
neither row nor column. -/
def moslsBlockKernel (q r : ℕ) : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ :=
  (allOnes (Fin q) ℝ - 1) ⊗ₖ (allOnes (Fin r) ℝ - 1)

/-- Definitional expansion of `moslsBlockKernel`. -/
theorem moslsBlockKernel_def (q r : ℕ) :
    moslsBlockKernel q r = (allOnes (Fin q) ℝ - 1) ⊗ₖ (allOnes (Fin r) ℝ - 1) := rfl

@[simp, grind =]
theorem moslsBlockKernel_apply (q r : ℕ) (a b : Fin q × Fin r) :
    moslsBlockKernel q r a b = if a.1 ≠ b.1 ∧ a.2 ≠ b.2 then 1 else 0 := by
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;>
    simp [moslsBlockKernel, h1, h2]

/-- Block-diagonal matrix `I_{r*q} ⊗ₖ (J_q - I_q) ⊗ₖ (J_r - I_r)` in block coordinates. -/
def moslsBlockMatrix (q r : ℕ) :
    Matrix ((Fin r × Fin q) × (Fin q × Fin r)) ((Fin r × Fin q) × (Fin q × Fin r)) ℝ :=
  (1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ moslsBlockKernel q r

@[simp, grind =]
theorem moslsBlockMatrix_apply (q r : ℕ) (x y : (Fin r × Fin q) × (Fin q × Fin r)) :
    moslsBlockMatrix q r x y =
      if x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2 then 1 else 0 := by
  by_cases h1 : x.1 = y.1 <;>
    simp [moslsBlockMatrix, Matrix.one_apply, h1, moslsBlockKernel_apply]

/-- Extra-block adjacency matrix `B` on `Fin (q * r) × Fin (q * r)` obtained by conjugating
`moslsBlockMatrix q r` along `sudokuBlockCoordEquiv q r`. -/
def moslsB (q r : ℕ) : Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
  Matrix.reindex (sudokuBlockCoordEquiv q r) (sudokuBlockCoordEquiv q r) (moslsBlockMatrix q r)

/-- Definitional expansion of `moslsB`. -/
theorem moslsB_def (q r : ℕ) :
    moslsB q r =
      Matrix.reindex (sudokuBlockCoordEquiv q r) (sudokuBlockCoordEquiv q r)
        (moslsBlockMatrix q r) := rfl

/-- Entrywise evaluation of `moslsB`. -/
theorem moslsB_apply (q r : ℕ) (u v : Fin (q * r) × Fin (q * r)) :
    moslsB q r u v =
      if ((sudokuBlockCoordEquiv q r).symm u).1 = ((sudokuBlockCoordEquiv q r).symm v).1 ∧
          ((sudokuBlockCoordEquiv q r).symm u).2.1 ≠ ((sudokuBlockCoordEquiv q r).symm v).2.1 ∧
          ((sudokuBlockCoordEquiv q r).symm u).2.2 ≠ ((sudokuBlockCoordEquiv q r).symm v).2.2
      then 1 else 0 := by
  simp [moslsB_def, Matrix.reindex_apply]

/-- `moslsB q r` is symmetric. -/
theorem isSymm_moslsB (q r : ℕ) : (moslsB q r).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, moslsB_apply]; congr 1; apply propext; tauto

/-- `moslsB` commutes with the all-ones matrix on `Fin (q * r) × Fin (q * r)`. -/
theorem moslsB_mul_allOnes (q r : ℕ) :
    moslsB q r * allOnes (Fin (q * r) × Fin (q * r)) ℝ =
      (((q : ℝ) - 1) * ((r : ℝ) - 1)) • allOnes (Fin (q * r) × Fin (q * r)) ℝ := by
  let e := sudokuBlockCoordEquiv q r
  have hall : allOnes (Fin (q * r) × Fin (q * r)) ℝ =
      Matrix.reindex e e
        (allOnes (Fin r × Fin q) ℝ ⊗ₖ
          (allOnes (Fin q) ℝ ⊗ₖ allOnes (Fin r) ℝ)) := by
    ext u v; simp [Matrix.reindex_apply]
  have hm : moslsBlockMatrix q r *
      (allOnes (Fin r × Fin q) ℝ ⊗ₖ
        (allOnes (Fin q) ℝ ⊗ₖ allOnes (Fin r) ℝ)) =
      (((q : ℝ) - 1) * ((r : ℝ) - 1)) •
        (allOnes (Fin r × Fin q) ℝ ⊗ₖ
          (allOnes (Fin q) ℝ ⊗ₖ allOnes (Fin r) ℝ)) := by
    rw [moslsBlockMatrix, moslsBlockKernel, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
      allOnes_mul_allOnes, allOnes_mul_allOnes, Fintype.card_fin, Fintype.card_fin]
    have hq : ((q : ℝ) • allOnes (Fin q) ℝ - allOnes (Fin q) ℝ) =
        ((q : ℝ) - 1) • allOnes (Fin q) ℝ := by rw [sub_smul, one_smul]
    have hr : ((r : ℝ) • allOnes (Fin r) ℝ - allOnes (Fin r) ℝ) =
        ((r : ℝ) - 1) • allOnes (Fin r) ℝ := by rw [sub_smul, one_smul]
    simp only [hq, hr, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, mul_comm]
  rw [moslsB_def, hall]
  change (Matrix.reindexAlgEquiv ℝ ℝ e) (moslsBlockMatrix q r) *
      (Matrix.reindexAlgEquiv ℝ ℝ e)
        (allOnes (Fin r × Fin q) ℝ ⊗ₖ
          (allOnes (Fin q) ℝ ⊗ₖ allOnes (Fin r) ℝ)) =
    (((q : ℝ) - 1) * ((r : ℝ) - 1)) •
      (Matrix.reindexAlgEquiv ℝ ℝ e)
        (allOnes (Fin r × Fin q) ℝ ⊗ₖ
          (allOnes (Fin q) ℝ ⊗ₖ allOnes (Fin r) ℝ))
  rw [← map_mul, hm, map_smul]

/-- The real adjacency matrix of `moslsGraph L F`. -/
def moslsAdjMatrixFinset {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι) :
    Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
  (moslsGraph L F).adjMatrix ℝ

/-- Definitional expansion of `moslsAdjMatrixFinset`. -/
theorem moslsAdjMatrixFinset_def {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι) :
    moslsAdjMatrixFinset L F = (moslsGraph L F).adjMatrix ℝ := rfl

@[simp, grind =]
theorem moslsAdjMatrixFinset_apply {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (F : Finset ι)
    (u v : Fin (q * r) × Fin (q * r)) :
    moslsAdjMatrixFinset L F u v = if (moslsGraph L F).Adj u v then 1 else 0 := by
  simp [moslsAdjMatrixFinset_def, SimpleGraph.adjMatrix_apply]

/-- The real adjacency matrix of the full MOSLS graph `moslsGraph L Finset.univ`. -/
def moslsAdjMatrix [Fintype ι] {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) :
    Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
  moslsAdjMatrixFinset L Finset.univ

/-- Definitional expansion of `moslsAdjMatrix`. -/
theorem moslsAdjMatrix_def [Fintype ι] {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) :
    moslsAdjMatrix L = moslsAdjMatrixFinset L Finset.univ := rfl

/-- The real adjacency matrix of the single-square MOSLS graph `moslsGraph L {m}`. -/
def moslsSingletonAdjMatrix {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (m : ι) :
    Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
  moslsAdjMatrixFinset L {m}

/-- Definitional expansion of `moslsSingletonAdjMatrix`. -/
theorem moslsSingletonAdjMatrix_def {q r : ℕ} (L : ι → LatinSquare (Fin (q * r))) (m : ι) :
    moslsSingletonAdjMatrix L m = moslsAdjMatrixFinset L {m} := rfl

private lemma row_eq_iff_blockCoord_eq {q r : ℕ} (u v : Fin (q * r) × Fin (q * r)) :
    u.1 = v.1 ↔
      ((sudokuBlockCoordEquiv q r).symm u).1.1 = ((sudokuBlockCoordEquiv q r).symm v).1.1 ∧
      ((sudokuBlockCoordEquiv q r).symm u).2.1 = ((sudokuBlockCoordEquiv q r).symm v).2.1 := by
  rw [← (sudokuRowEquiv q r).symm.injective.eq_iff, Prod.ext_iff]
  rfl

private lemma col_eq_iff_blockCoord_eq {q r : ℕ} (u v : Fin (q * r) × Fin (q * r)) :
    u.2 = v.2 ↔
      ((sudokuBlockCoordEquiv q r).symm u).1.2 = ((sudokuBlockCoordEquiv q r).symm v).1.2 ∧
      ((sudokuBlockCoordEquiv q r).symm u).2.2 = ((sudokuBlockCoordEquiv q r).symm v).2.2 := by
  rw [← (sudokuColEquiv q r).symm.injective.eq_iff, Prod.ext_iff]
  rfl

/-- **Adjacency decomposition** (`main.tex:293-294`): for any family `L` of Sudoku Latin squares
of type `(q, r)` on `F`, `A_{F, MOSLS} = A_{F, MOLS} + B`. -/
theorem adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB {q r : ℕ}
    {L : ι → LatinSquare (Fin (q * r))} {F : Finset ι} (hSud : ∀ m ∈ F, IsSudoku (L m)) :
    moslsAdjMatrixFinset L F = molsAdjMatrixFinset L F + moslsB q r := by
  ext u v
  rw [Matrix.add_apply, moslsAdjMatrixFinset_apply, molsAdjMatrixFinset_apply, moslsB_apply]
  let bu := ((sudokuBlockCoordEquiv q r).symm u).1
  let bv := ((sudokuBlockCoordEquiv q r).symm v).1
  let ku := ((sudokuBlockCoordEquiv q r).symm u).2.1
  let kv := ((sudokuBlockCoordEquiv q r).symm v).2.1
  let lu := ((sudokuBlockCoordEquiv q r).symm u).2.2
  let lv := ((sudokuBlockCoordEquiv q r).symm v).2.2
  have hrow : u.1 = v.1 ↔ bu.1 = bv.1 ∧ ku = kv := row_eq_iff_blockCoord_eq u v
  have hcol : u.2 = v.2 ↔ bu.2 = bv.2 ∧ lu = lv := col_eq_iff_blockCoord_eq u v
  have hdisj : ¬ ((u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2)) ∧
      (bu = bv ∧ ku ≠ kv ∧ lu ≠ lv)) := by
    rintro ⟨⟨_, hr | hc | ⟨k, hk, he⟩⟩, hb, hku, hlu⟩
    · exact hku (hrow.mp hr).2
    · exact hlu (hcol.mp hc).2
    · have hu_eq : u = sudokuBlockCoordEquiv q r (bu, (ku, lu)) := by simp [bu, ku, lu]
      have hv_eq : v = sudokuBlockCoordEquiv q r (bv, (kv, lv)) := by simp [bv, kv, lv]
      have he' : sudokuBlock (L k) bu.1 bu.2 ku lu = sudokuBlock (L k) bv.1 bv.2 kv lv := by
        rw [sudokuBlock_apply, sudokuBlock_apply]
        simpa [hu_eq, hv_eq, sudokuBlockCoordEquiv_apply] using he
      rw [← hb] at he'
      exact hku (Prod.ext_iff.mp ((hSud k hk).block_injective bu.1 bu.2 he')).1
  have hiff : (moslsGraph L F).Adj u v ↔
      (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2)) ∨
        (bu = bv ∧ ku ≠ kv ∧ lu ≠ lv) := by
    rw [moslsGraph_adj]
    constructor
    · rintro ⟨huv, h1 | h2 | ⟨k, hk, he⟩ | hb⟩
      · exact Or.inl ⟨huv, Or.inl h1⟩
      · exact Or.inl ⟨huv, Or.inr (Or.inl h2)⟩
      · exact Or.inl ⟨huv, Or.inr (Or.inr ⟨k, hk, he⟩)⟩
      · by_cases hkl : ku ≠ kv ∧ lu ≠ lv
        · exact Or.inr ⟨hb, hkl⟩
        · rcases not_and_or.mp hkl with hk | hl
          · rw [not_ne_iff] at hk
            exact Or.inl ⟨huv, Or.inl (hrow.mpr ⟨(Prod.ext_iff.mp hb).1, hk⟩)⟩
          · rw [not_ne_iff] at hl
            exact Or.inl ⟨huv, Or.inr (Or.inl (hcol.mpr ⟨(Prod.ext_iff.mp hb).2, hl⟩))⟩
    · rintro (⟨huv, h⟩ | ⟨hb, hku, _⟩)
      · exact ⟨huv, h.elim Or.inl (Or.inr ∘ Or.imp_left id) |>.imp_right
          (Or.imp_right Or.inl)⟩
      · refine ⟨fun huv ↦ hku ?_, Or.inr (Or.inr (Or.inr hb))⟩
        subst huv; rfl
  change (if (moslsGraph L F).Adj u v then (1 : ℝ) else 0) =
    (if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2) then 1 else 0) +
    if bu = bv ∧ ku ≠ kv ∧ lu ≠ lv then 1 else 0
  by_cases hM : u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2)
  · by_cases hB : bu = bv ∧ ku ≠ kv ∧ lu ≠ lv
    · exact absurd ⟨hM, hB⟩ hdisj
    · have hp : (moslsGraph L F).Adj u v := hiff.mpr (Or.inl hM)
      split_ifs; norm_num
  · by_cases hB : bu = bv ∧ ku ≠ kv ∧ lu ≠ lv
    · have hp : (moslsGraph L F).Adj u v := hiff.mpr (Or.inr hB)
      split_ifs; norm_num
    · have hp : ¬ (moslsGraph L F).Adj u v := mt hiff.mp (not_or.mpr ⟨hM, hB⟩)
      split_ifs; norm_num

end MoslsGraphDefs

/-! ### 3. Equitable Partition and Quotient Eigenvalues (`\label{lem:quotient}`) -/

section QuotientSpectrum

/-- Quotient matrix `Q` (integer-valued) of the block equitable partition on `Fin r × Fin q`. -/
def moslsQuotientNatMatrix (q r f : ℕ) : Matrix (Fin r × Fin q) (Fin r × Fin q) ℕ :=
  Matrix.of fun p₁ p₂ ↦
    if p₁ = p₂ then q * r - 1
    else if p₁.1 = p₂.1 then r + f
    else if p₁.2 = p₂.2 then q + f
    else f

@[simp, grind =]
theorem moslsQuotientNatMatrix_apply (q r f : ℕ) (p₁ p₂ : Fin r × Fin q) :
    moslsQuotientNatMatrix q r f p₁ p₂ =
      if p₁ = p₂ then q * r - 1
      else if p₁.1 = p₂.1 then r + f
      else if p₁.2 = p₂.2 then q + f
      else f := rfl

/-- The block partition `x ↦ ((sudokuBlockCoordEquiv q r).symm x).1` is an equitable partition
of `moslsGraph L Finset.univ` with quotient matrix `moslsQuotientNatMatrix q r (Fintype.card ι)`. -/
theorem isGraphEquitablePartition_moslsGraph {ι : Type*} [Fintype ι] {q r : ℕ}
    {L : ι → LatinSquare (Fin (q * r))} (hL : AreMutuallyOrthogonal L)
    (hSud : ∀ m, IsSudoku (L m)) :
    IsGraphEquitablePartition (moslsGraph L Finset.univ)
      (fun x ↦ ((sudokuBlockCoordEquiv q r).symm x).1)
      (moslsQuotientNatMatrix q r (Fintype.card ι)) := by
  classical
  let π : Fin (q * r) × Fin (q * r) → Fin r × Fin q :=
    fun x ↦ ((sudokuBlockCoordEquiv q r).symm x).1
  change ∀ x b, ((moslsGraph L Finset.univ).neighborFinset x |>.filter fun y ↦ π y = b).card =
    moslsQuotientNatMatrix q r (Fintype.card ι) (π x) b
  intro x b
  let bx : Fin r × Fin q := π x
  let kx : Fin q := ((sudokuBlockCoordEquiv q r).symm x).2.1
  let lx : Fin r := ((sudokuBlockCoordEquiv q r).symm x).2.2
  have hx_eq : x = sudokuBlockCoordEquiv q r (bx, (kx, lx)) := by simp [bx, kx, lx, π]
  let φ : Fin q × Fin r ↪ Fin (q * r) × Fin (q * r) :=
    ⟨fun kl ↦ sudokuBlockCoordEquiv q r (b, kl), fun _ _ h ↦
      (Prod.ext_iff.mp ((sudokuBlockCoordEquiv q r).injective h)).2⟩
  have hfiber : (Finset.univ.filter fun y ↦ π y = b) = Finset.univ.map φ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, φ]
    exact ⟨fun hy ↦ ⟨((sudokuBlockCoordEquiv q r).symm y).2, by rw [← hy]; simp [π]⟩,
      fun ⟨kl, hkl⟩ ↦ by rw [← hkl]; simp [π]⟩
  rw [moslsQuotientNatMatrix_apply]
  have hmap_sub :
      ((moslsGraph L Finset.univ).neighborFinset x).filter (fun y ↦ π y = b) =
        (Finset.univ.filter fun kl : Fin q × Fin r ↦
          (moslsGraph L Finset.univ).Adj x (φ kl)).map φ := by
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hadj, hy⟩
      have hy' : y ∈ Finset.univ.filter fun z ↦ π z = b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      rw [hfiber] at hy'
      obtain ⟨kl, _, hkl⟩ := Finset.mem_map.mp hy'
      exact ⟨kl, hkl ▸ hadj, hkl⟩
    · rintro ⟨kl, hadj, rfl⟩
      exact ⟨hadj, by simp [π, φ]⟩
  rw [hmap_sub, Finset.card_map]
  have hsymm_cell : ∀ m : ι, ∃ kl : Fin q × Fin r, sudokuBlock (L m) b.1 b.2 kl.1 kl.2 =
      L m x.1 x.2 := fun m ↦ (hSud m b.1 b.2).surjective (L m x.1 x.2)
  let pick : ι → Fin q × Fin r := fun m ↦ (hsymm_cell m).choose
  have hpick_spec : ∀ m : ι, sudokuBlock (L m) b.1 b.2 (pick m).1 (pick m).2 = L m x.1 x.2 :=
    fun m ↦ (hsymm_cell m).choose_spec
  by_cases hbx : bx = b
  · have hbx' : π x = b := hbx
    have hall : (Finset.univ.filter fun kl : Fin q × Fin r ↦
        (moslsGraph L Finset.univ).Adj x (φ kl)) = Finset.univ.erase (kx, lx) := by
      ext kl
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, true_and, and_true]
      rw [moslsGraph_adj]
      constructor
      · rintro ⟨hne, _⟩ hkl; exact hne (by rw [hx_eq, hbx, hkl]; rfl)
      · intro hkl
        refine ⟨fun h ↦ hkl ?_, Or.inr (Or.inr (Or.inr ?_))⟩
        · have h1 := (sudokuBlockCoordEquiv q r).injective (hx_eq.symm.trans h)
          exact (Prod.ext_iff.mp h1).2.symm
        · change π x = π (φ kl)
          rw [hbx']; simp [π, φ]
    rw [hall, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    simp only [hbx', ↓reduceIte]
  · have hpick_inj : Function.Injective pick := fun m₁ m₂ hm ↦ by
      by_contra hne
      have hx_ne : x ≠ φ (pick m₁) := fun h ↦ hbx <| by
        have := congrArg π h; simpa [bx, π, φ] using this
      have e1 : L m₁ x.1 x.2 = L m₁ (φ (pick m₁)).1 (φ (pick m₁)).2 :=
        (hpick_spec m₁).symm.trans (by simp [sudokuBlock_apply, φ])
      have e2 : L m₂ x.1 x.2 = L m₂ (φ (pick m₁)).1 (φ (pick m₁)).2 :=
        (hpick_spec m₂).symm.trans (by simp [hm, sudokuBlock_apply, φ])
      exact hx_ne ((hL hne).injective (Prod.ext e1 e2))
    have hne_of_kl : ∀ kl : Fin q × Fin r, x ≠ φ kl := fun kl h ↦
      hbx (by have := congrArg π h; simpa [bx, π, φ] using this)
    have hrow_ne_of_ne : bx.1 ≠ b.1 → ∀ kl : Fin q × Fin r, x.1 ≠ (φ kl).1 := by
      intro hb1 kl hr'
      rw [hx_eq] at hr'
      change sudokuRowEquiv q r (bx.1, kx) = sudokuRowEquiv q r (b.1, kl.1) at hr'
      exact hb1 (Prod.ext_iff.mp ((sudokuRowEquiv q r).injective hr')).1
    have hcol_ne_of_ne : bx.2 ≠ b.2 → ∀ kl : Fin q × Fin r, x.2 ≠ (φ kl).2 := by
      intro hb2 kl hc'
      rw [hx_eq] at hc'
      change sudokuColEquiv q r (bx.2, lx) = sudokuColEquiv q r (b.2, kl.2) at hc'
      exact hb2 (Prod.ext_iff.mp ((sudokuColEquiv q r).injective hc')).1
    by_cases hb1 : bx.1 = b.1
    · have hb2 : bx.2 ≠ b.2 := fun h2 ↦ hbx (Prod.ext hb1 h2)
      have hpick_row : ∀ m : ι, (pick m).1 ≠ kx := fun m hk ↦ by
        have hrow_eq : sudokuBlock (L m) b.1 b.2 (pick m).1 (pick m).2 = L m x.1 x.2 :=
          hpick_spec m
        rw [sudokuBlock_apply, hx_eq, sudokuBlockCoordEquiv_apply, hb1, hk] at hrow_eq
        have hcol_eq : sudokuColEquiv q r (b.2, (pick m).2) = sudokuColEquiv q r (bx.2, lx) :=
          (L m).row_injective _ hrow_eq
        exact hb2 (Prod.ext_iff.mp ((sudokuColEquiv q r).injective hcol_eq)).1.symm
      let rowSlice : Finset (Fin q × Fin r) := Finset.univ.filter fun kl ↦ kl.1 = kx
      let symSlice : Finset (Fin q × Fin r) := Finset.univ.image pick
      have hdisj : Disjoint rowSlice symSlice := by
        rw [Finset.disjoint_left]; intro kl hkl1 hkl2
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hkl2
        exact hpick_row m (Finset.mem_filter.mp hkl1).2
      have hset : (Finset.univ.filter fun kl : Fin q × Fin r ↦
          (moslsGraph L Finset.univ).Adj x (φ kl)) = rowSlice ∪ symSlice := by
        ext kl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, rowSlice, symSlice]
        have hrow_kl : x.1 = (φ kl).1 ↔ kl.1 = kx := by
          rw [hx_eq]
          change sudokuRowEquiv q r (bx.1, kx) = sudokuRowEquiv q r (b.1, kl.1) ↔ _
          rw [(sudokuRowEquiv q r).injective.eq_iff, Prod.ext_iff]
          simp only [hb1, true_and, eq_comm]
        rw [moslsGraph_adj]
        constructor
        · rintro ⟨-, h1 | h2 | ⟨m, -, he⟩ | h3⟩
          · exact Or.inl (hrow_kl.mp h1)
          · exact absurd h2 (hcol_ne_of_ne hb2 kl)
          · refine Or.inr ⟨m, ?_⟩
            have hinj := (hSud m).block_injective b.1 b.2
            exact hinj (by
              change sudokuBlock (L m) b.1 b.2 (pick m).1 (pick m).2 =
                sudokuBlock (L m) b.1 b.2 kl.1 kl.2
              rw [hpick_spec m]
              simpa [sudokuBlock_apply, φ] using he)
          · exact absurd h3 (by simpa [bx, π, φ] using hbx)
        · rintro (hk | ⟨m, hm⟩)
          · exact ⟨hne_of_kl kl, Or.inl (hrow_kl.mpr hk)⟩
          · refine ⟨hne_of_kl kl, Or.inr (Or.inr (Or.inl ⟨m, Finset.mem_univ m, ?_⟩))⟩
            rw [← hm]; simpa [sudokuBlock_apply, φ] using (hpick_spec m).symm
      have hrow_card : rowSlice.card = r := by
        have hbij : rowSlice = Finset.univ.map ⟨fun l : Fin r ↦ (kx, l),
            fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
          ext kl; simp only [rowSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun h ↦ ⟨kl.2, Prod.ext h.symm rfl⟩, fun ⟨l, h⟩ ↦ by subst h; rfl⟩
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hset, Finset.card_union_of_disjoint hdisj, hrow_card,
        Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
      have hbx' : π x ≠ b := hbx
      have hb1' : (π x).1 = b.1 := hb1
      simp only [hbx', hb1', ↓reduceIte]
    · by_cases hb2 : bx.2 = b.2
      · have hpick_col : ∀ m : ι, (pick m).2 ≠ lx := fun m hl ↦ by
          have hcol_eq : sudokuBlock (L m) b.1 b.2 (pick m).1 (pick m).2 = L m x.1 x.2 :=
            hpick_spec m
          rw [sudokuBlock_apply, hx_eq, sudokuBlockCoordEquiv_apply, hb2, hl] at hcol_eq
          have hrow_eq : sudokuRowEquiv q r (b.1, (pick m).1) = sudokuRowEquiv q r (bx.1, kx) :=
            (L m).col_injective _ hcol_eq
          exact hb1 (Prod.ext_iff.mp ((sudokuRowEquiv q r).injective hrow_eq)).1.symm
        let colSlice : Finset (Fin q × Fin r) := Finset.univ.filter fun kl ↦ kl.2 = lx
        let symSlice : Finset (Fin q × Fin r) := Finset.univ.image pick
        have hdisj : Disjoint colSlice symSlice := by
          rw [Finset.disjoint_left]; intro kl hkl1 hkl2
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hkl2
          exact hpick_col m (Finset.mem_filter.mp hkl1).2
        have hset : (Finset.univ.filter fun kl : Fin q × Fin r ↦
            (moslsGraph L Finset.univ).Adj x (φ kl)) = colSlice ∪ symSlice := by
          ext kl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, colSlice, symSlice]
          have hcol_kl : x.2 = (φ kl).2 ↔ kl.2 = lx := by
            rw [hx_eq]
            change sudokuColEquiv q r (bx.2, lx) = sudokuColEquiv q r (b.2, kl.2) ↔ _
            rw [(sudokuColEquiv q r).injective.eq_iff, Prod.ext_iff]
            simp only [hb2, true_and, eq_comm]
          rw [moslsGraph_adj]
          constructor
          · rintro ⟨-, h1 | h2 | ⟨m, -, he⟩ | h3⟩
            · exact absurd h1 (hrow_ne_of_ne hb1 kl)
            · exact Or.inl (hcol_kl.mp h2)
            · refine Or.inr ⟨m, ?_⟩
              have hinj := (hSud m).block_injective b.1 b.2
              exact hinj (by
                change sudokuBlock (L m) b.1 b.2 (pick m).1 (pick m).2 =
                  sudokuBlock (L m) b.1 b.2 kl.1 kl.2
                rw [hpick_spec m]
                simpa [sudokuBlock_apply, φ] using he)
            · exact absurd h3 (by simpa [bx, π, φ] using hbx)
          · rintro (hl | ⟨m, hm⟩)
            · exact ⟨hne_of_kl kl, Or.inr (Or.inl (hcol_kl.mpr hl))⟩
            · refine ⟨hne_of_kl kl, Or.inr (Or.inr (Or.inl ⟨m, Finset.mem_univ m, ?_⟩))⟩
              rw [← hm]; simpa [sudokuBlock_apply, φ] using (hpick_spec m).symm
        have hcol_card : colSlice.card = q := by
          have hbij : colSlice = Finset.univ.map ⟨fun k : Fin q ↦ (k, lx),
              fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
            ext kl
            simp only [colSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            exact ⟨fun h ↦ ⟨kl.1, Prod.ext rfl h.symm⟩, fun ⟨k, h⟩ ↦ by subst h; rfl⟩
          rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        rw [hset, Finset.card_union_of_disjoint hdisj, hcol_card,
          Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
        have hbx' : π x ≠ b := hbx
        have hb1' : (π x).1 ≠ b.1 := hb1
        have hb2' : (π x).2 = b.2 := hb2
        simp only [hbx', hb1', hb2', ↓reduceIte]
      · let symSlice : Finset (Fin q × Fin r) := Finset.univ.image pick
        have hset : (Finset.univ.filter fun kl : Fin q × Fin r ↦
            (moslsGraph L Finset.univ).Adj x (φ kl)) = symSlice := by
          ext kl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, symSlice]
          rw [moslsGraph_adj]
          constructor
          · rintro ⟨-, h1 | h2 | ⟨m, -, he⟩ | h3⟩
            · exact absurd h1 (hrow_ne_of_ne hb1 kl)
            · exact absurd h2 (hcol_ne_of_ne hb2 kl)
            · refine ⟨m, ?_⟩
              have hinj := (hSud m).block_injective b.1 b.2
              exact hinj (by
                change sudokuBlock (L m) b.1 b.2 (pick m).1 (pick m).2 =
                  sudokuBlock (L m) b.1 b.2 kl.1 kl.2
                rw [hpick_spec m]
                simpa [sudokuBlock_apply, φ] using he)
            · exact absurd h3 (by simpa [bx, π, φ] using hbx)
          · rintro ⟨m, hm⟩
            refine ⟨hne_of_kl kl, Or.inr (Or.inr (Or.inl ⟨m, Finset.mem_univ m, ?_⟩))⟩
            rw [← hm]; simpa [sudokuBlock_apply, φ] using (hpick_spec m).symm
        rw [hset, Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
        have hbx' : π x ≠ b := hbx
        have hb1' : (π x).1 ≠ b.1 := hb1
        have hb2' : (π x).2 ≠ b.2 := hb2
        simp only [hbx', hb1', hb2', ↓reduceIte]

/-- Real quotient matrix `(moslsQuotientNatMatrix q r f).map Nat.cast` for `lem:quotient`. -/
def moslsQuotientMatrix (q r f : ℕ) : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ :=
  (moslsQuotientNatMatrix q r f).map Nat.cast

/-- Exact spectrum multiset of `moslsQuotientMatrix q r f`. -/
theorem spectrumMultiset_moslsQuotientMatrix {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (f : ℕ) :
    (moslsQuotientMatrix q r f).charpoly.roots =
      Multiset.replicate 1
        (3 * (q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 + (f : ℝ) * ((q : ℝ) * (r : ℝ) - 1)) +
      Multiset.replicate (q + r - 2)
        (2 * (q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 - (f : ℝ)) +
      Multiset.replicate ((q - 1) * (r - 1))
        ((q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 - (f : ℝ)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  let P : Fin 3 → Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ :=
    ![allOnesProj r ⊗ₖ allOnesProj q,
      allOnesProj r ⊗ₖ allOnesPerp q +
        allOnesPerp r ⊗ₖ allOnesProj q,
      allOnesPerp r ⊗ₖ allOnesPerp q]
  have hSymm : ∀ i, (P i).IsSymm := fun i ↦ by
    fin_cases i <;>
      simp [P, Matrix.IsSymm, Matrix.transpose_kronecker, transpose_allOnesProj,
        transpose_allOnesPerp]
  have hMul : ∀ i j, P i * P j = if i = j then P i else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul]
  have hSum : ∑ i : Fin 3, P i = 1 := by
    rw [Fin.sum_univ_three]
    calc P 0 + P 1 + P 2
        = (allOnesProj r + allOnesPerp r) ⊗ₖ
            (allOnesProj q + allOnesPerp q) := by
          simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Matrix.add_kronecker, Matrix.kronecker_add]; abel
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ) := by
          rw [allOnesProj_add_allOnesPerp, allOnesProj_add_allOnesPerp]
      _ = 1 := Matrix.one_kronecker_one
  let c : Fin 3 → ℝ :=
    ![3 * (q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 + (f : ℝ) * ((q : ℝ) * (r : ℝ) - 1),
      2 * (q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 - (f : ℝ),
      (q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 - (f : ℝ)]
  have hQ_eq : moslsQuotientMatrix q r f = ∑ i : Fin 3, c i • P i := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hqr1 : ((q * r - 1 : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.mul_pos hq hr), Nat.cast_mul, Nat.cast_one]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    rw [Fin.sum_univ_three]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
      simp [moslsQuotientMatrix, moslsQuotientNatMatrix, P, allOnesPerp_def, c, hi, hj,
        hqr1] <;>
      field_simp [hq_ne, hr_ne] <;> ring
  obtain ⟨m, hm_tr, hroots⟩ := roots_charpoly_sum_smul_of_idempotents P hSymm hMul hSum c
  rw [hQ_eq, hroots, Fin.sum_univ_three]
  have hm0 : m 0 = 1 := Nat.cast_injective <| by
    rw [hm_tr 0]; simp [P, Matrix.trace_kronecker]
  have hm1 : m 1 = q + r - 2 := Nat.cast_injective <| by
    have hqr2 : ((q + r - 2 : ℕ) : ℝ) = (q : ℝ) + (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q + r), Nat.cast_add]; norm_num
    rw [hm_tr 1, hqr2]
    simp [P, Matrix.trace_kronecker]
    ring
  have hm2 : m 2 = (q - 1) * (r - 1) := Nat.cast_injective <| by
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
    rw [hm_tr 2, Nat.cast_mul, hq1, hr1]
    simp [P, Matrix.trace_kronecker]
    ring
  rw [hm0, hm1, hm2]
  simp [c]

/-- **Quotient eigenvalues of `moslsGraph`** (`\label{lem:quotient}`, `main.tex:305-311`):
for mutually orthogonal Sudoku Latin squares `L : ι → LatinSquare (Fin (q * r))` (`0 < q, 0 < r`),
the spectrum of the block quotient matrix is a submultiset of
`(moslsGraph L Finset.univ).spectrumMultiset`. -/
theorem roots_quotient_le_spectrumMultiset_moslsGraph {ι : Type*} [Fintype ι] {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) {L : ι → LatinSquare (Fin (q * r))}
    (hL : AreMutuallyOrthogonal L) (hSud : ∀ m, IsSudoku (L m)) :
    Multiset.replicate 1
        (3 * (q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 +
          (Fintype.card ι : ℝ) * ((q : ℝ) * (r : ℝ) - 1)) +
      Multiset.replicate (q + r - 2)
        (2 * (q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 - (Fintype.card ι : ℝ)) +
      Multiset.replicate ((q - 1) * (r - 1))
        ((q : ℝ) * (r : ℝ) - (q : ℝ) - (r : ℝ) - 1 - (Fintype.card ι : ℝ)) ≤
      (moslsGraph L Finset.univ).spectrumMultiset := by
  have heq := isGraphEquitablePartition_moslsGraph hL hSud
  have hsurj : Function.Surjective (fun x ↦ ((sudokuBlockCoordEquiv q r).symm x).1) := fun b ↦
    ⟨sudokuBlockCoordEquiv q r (b, (⟨0, hq⟩, ⟨0, hr⟩)), by simp⟩
  have hsub := heq.roots_quotient_le_spectrumMultiset hsurj
  rwa [← moslsQuotientMatrix, spectrumMultiset_moslsQuotientMatrix hq hr] at hsub

end QuotientSpectrum

end Papers.arxiv_2111_04992
