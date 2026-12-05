module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_15811.HyperbolicityEmbedding

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Negative Eigenvalues, Hyperbolicity Negative-Entry Bounds, and Extremal Examples

Formalizes the Section 2 results on negative eigenvalues and hyperbolicity cones:
1. The upper bound `≤ n - k` on negative entries of vectors in `H(e^n_k)` via Rolle's theorem on
   `P(t) = ∏ (t + λ_i)`.
2. The sharp characterization when `k < n` and the number of negative entries equals `n - k` (all
   other entries are positive), together with an unconditional witness at `(n, k) = (3, 2)` and a
   counterexample showing the `k < n` boundary hypothesis is necessary (at `n = k = 2`,
   `λ = (1, 0) ∈ H(e^2_2)` is nonzero with `0 = 2 - 2` negative entries yet `λ_2 = 0`).
3. Verification that the explicit `4 × 4` symmetric matrix `openQuestionsMatrix` belongs to
   `S^{4,2}` and has exactly two negative eigenvalues.

## Main declarations

- `Papers.arxiv_2103_15811.openQuestionsMatrix`,
  `Papers.arxiv_2103_15811.openQuestionsMatrix_isHermitian`,
  `Papers.arxiv_2103_15811.openQuestionsMatrix_mem_locallyPosSemidefSet`,
  `Papers.arxiv_2103_15811.openQuestionsMatrix_charpoly`,
  `Papers.arxiv_2103_15811.openQuestionsMatrix_neg_eigenvalue_card`: the Section 2 `4 × 4`
  matrix in `S^{4,2}` with two negative eigenvalues.
- `Papers.arxiv_2103_15811.neg_count_le_of_mem_esymmHyperbolicityCone`: any `lam ∈ H(e^n_k)`
  (`k ≤ n`) has at most `n - k` negative entries.
- `Papers.arxiv_2103_15811.other_entries_pos_of_mem_esymmHyperbolicityCone`,
  `Papers.arxiv_2103_15811.other_entries_pos_of_mem_esymmHyperbolicityCone_nonvacuous`: for
  `k < n`, if `lam ∈ H(e^n_k)` has `n - k` negative entries, then all remaining entries are
  strictly positive, together with a non-degenerate witness `![4, 4, -2]`.
- `Papers.arxiv_2103_15811.esymmHyperbolicityCone_boundary_zero_counterexample`: `n = k = 2`,
  `lam = ![1, 0]` counterexample for the boundary `k = n`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`):
- Section 2 (line 130, sentence 1): `neg_count_le_of_mem_esymmHyperbolicityCone`.
- Section 2 (line 130, sentence 2): `other_entries_pos_of_mem_esymmHyperbolicityCone` and
  `esymmHyperbolicityCone_boundary_zero_counterexample`.
- Section 2 (lines 133–142): `openQuestionsMatrix`,
  `openQuestionsMatrix_mem_locallyPosSemidefSet`, `openQuestionsMatrix_neg_eigenvalue_card`.

## Formalization Notes

Section 2 (line 130, sentence 2) of `arXiv:2103.15811v1` states that if `lam ∈ H(e^n_k)` has
`n - k` negative entries then the remaining `k` entries must be positive. Under the standing range
`k ∈ {1, …, n}`, this holds for `1 ≤ k < n` (`other_entries_pos_of_mem_esymmHyperbolicityCone`),
but fails at the endpoint `k = n` (`esymmHyperbolicityCone_boundary_zero_counterexample`, e.g.
`n = k = 2` and `lam = (1, 0)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial

section OpenQuestionsMatrix

/-- The explicit `4 × 4` symmetric matrix from Section 2 (`locally_symmetric_matrices.tex`). -/
def openQuestionsMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 346 | 0, 1 => 84  | 0, 2 => -16 | 0, 3 => -98
    | 1, 0 => 84  | 1, 1 => 240 | 1, 2 => 77  | 1, 3 => 156
    | 2, 0 => -16 | 2, 1 => 77  | 2, 2 => 30  | 2, 3 => 70
    | 3, 0 => -98 | 3, 1 => 156 | 3, 2 => 70  | 3, 3 => 170
    | _, _ => 0

/-- `openQuestionsMatrix` is symmetric (Hermitian). -/
theorem openQuestionsMatrix_isHermitian : openQuestionsMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [openQuestionsMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]

/-- `openQuestionsMatrix` belongs to `S^{4,2}`. -/
theorem openQuestionsMatrix_mem_locallyPosSemidefSet :
    openQuestionsMatrix ∈ locallyPosSemidefSet 4 2 := by
  rw [mem_locallyPosSemidefSet_iff]
  refine isLocallyPosSemidef_two_of_diag_and_minors openQuestionsMatrix_isHermitian ?_ ?_
  · intro i
    fin_cases i <;> norm_num [openQuestionsMatrix]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [openQuestionsMatrix]

/-- Characteristic polynomial of `openQuestionsMatrix`. -/
theorem openQuestionsMatrix_charpoly :
    openQuestionsMatrix.charpoly =
      Polynomial.X ^ 4 - Polynomial.C 786 * Polynomial.X ^ 3 +
        Polynomial.C 153259 * Polynomial.X ^ 2 + Polynomial.C 467900 * Polynomial.X +
        Polynomial.C 156800 := by
  let P : ℝ[X] := openQuestionsMatrix.charpoly
  let Q : ℝ[X] :=
    Polynomial.X ^ 4 - Polynomial.C 786 * Polynomial.X ^ 3 +
      Polynomial.C 153259 * Polynomial.X ^ 2 + Polynomial.C 467900 * Polynomial.X +
      Polynomial.C 156800
  change P = Q
  have hPdeg : P.natDegree ≤ 4 := by
    simp [P, Matrix.charpoly_natDegree_eq_dim]
  have hQdeg : Q.natDegree ≤ 4 := by
    have h4 : (Polynomial.X ^ 4 : ℝ[X]).natDegree ≤ 4 := Polynomial.natDegree_X_pow_le 4
    have h3 : (Polynomial.C (786 : ℝ) * Polynomial.X ^ 3).natDegree ≤ 4 :=
      (Polynomial.natDegree_C_mul_X_pow_le 786 3).trans (by decide)
    have h2 : (Polynomial.C (153259 : ℝ) * Polynomial.X ^ 2).natDegree ≤ 4 :=
      (Polynomial.natDegree_C_mul_X_pow_le 153259 2).trans (by decide)
    have h1 : (Polynomial.C (467900 : ℝ) * Polynomial.X).natDegree ≤ 4 :=
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by decide)
    have h0 : (Polynomial.C (156800 : ℝ)).natDegree ≤ 4 := by simp
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h0)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h1)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h2)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h4 h3)
  have hdeg : (P - Q).natDegree ≤ 4 := (Polynomial.natDegree_sub_le P Q).trans (max_le hPdeg hQdeg)
  have heval (t : ℝ) : P.eval t = (Matrix.scalar (Fin 4) t - openQuestionsMatrix).det :=
    Matrix.eval_charpoly openQuestionsMatrix t
  have hdet (t : ℝ) :
      (Matrix.scalar (Fin 4) t - openQuestionsMatrix).det =
        t ^ 4 - 786 * t ^ 3 + 153259 * t ^ 2 + 467900 * t + 156800 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, openQuestionsMatrix,
      Matrix.of_apply, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  have hroot (t : ℝ) : (P - Q).IsRoot t := by
    rw [IsRoot, Polynomial.eval_sub, sub_eq_zero, heval, hdet]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hr0 : (P - Q).IsRoot 0 := hroot 0
  have hr1 : (P - Q).IsRoot 1 := hroot 1
  have hrn1 : (P - Q).IsRoot (-1) := hroot (-1)
  have hr2 : (P - Q).IsRoot 2 := hroot 2
  have hrn2 : (P - Q).IsRoot (-2) := hroot (-2)
  rw [← sub_eq_zero]
  by_contra hne
  have hsub : ({0, 1, -1, 2, -2} : Finset ℝ) ⊆ (P - Q).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hne]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard5 : ({0, 1, -1, 2, -2} : Finset ℝ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have h5 : 5 ≤ (P - Q).roots.toFinset.card := hcard5 ▸ Finset.card_le_card hsub
  have hcard : (P - Q).roots.toFinset.card ≤ (P - Q).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  omega

/-- `openQuestionsMatrix` has exactly two negative eigenvalues. -/
theorem openQuestionsMatrix_neg_eigenvalue_card :
    (Finset.univ.filter fun i : Fin 4 ↦
        orderedEigenvalues openQuestionsMatrix openQuestionsMatrix_isHermitian i < 0).card = 2 := by
  let lam := orderedEigenvalues openQuestionsMatrix openQuestionsMatrix_isHermitian
  have hanti : Antitone lam :=
    orderedEigenvalues_antitone openQuestionsMatrix openQuestionsMatrix_isHermitian
  have hcp :
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (lam i)) =
        Polynomial.X ^ 4 - Polynomial.C 786 * Polynomial.X ^ 3 +
          Polynomial.C 153259 * Polynomial.X ^ 2 + Polynomial.C 467900 * Polynomial.X +
          Polynomial.C 156800 := by
    rw [← orderedEigenvalues_charpoly openQuestionsMatrix openQuestionsMatrix_isHermitian,
      openQuestionsMatrix_charpoly]
  have heval0 : lam 0 * lam 1 * lam 2 * lam 3 = 156800 := by
    have h := congrArg (Polynomial.eval 0) hcp
    simp only [Fin.prod_univ_four, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] at h
    linarith
  have heval_neg1 : (1 + lam 0) * (1 + lam 1) * (1 + lam 2) * (1 + lam 3) = -157054 := by
    have h := congrArg (Polynomial.eval (-1)) hcp
    simp only [Fin.prod_univ_four, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] at h
    linarith
  have htr : lam 0 + lam 1 + lam 2 + lam 3 = 786 := by
    have hc := congrArg (·.coeff 3) hcp
    simp only [Fin.prod_univ_four] at hc
    have hexp :
        (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) *
            (Polynomial.X - Polynomial.C (lam 2)) * (Polynomial.X - Polynomial.C (lam 3)) =
          Polynomial.X ^ 4 - Polynomial.C (lam 0 + lam 1 + lam 2 + lam 3) * Polynomial.X ^ 3 +
            Polynomial.C (lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 +
              lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3) * Polynomial.X ^ 2 -
            Polynomial.C (lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 +
              lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3) * Polynomial.X +
            Polynomial.C (lam 0 * lam 1 * lam 2 * lam 3) := by
      simp only [map_add, map_mul]
      ring
    rw [hexp] at hc
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc
    norm_num at hc
    linarith only [hc]
  have hne0 (i : Fin 4) : lam i ≠ 0 := by
    intro hi
    fin_cases i
    · change lam 0 = 0 at hi; rw [hi] at heval0; norm_num at heval0
    · change lam 1 = 0 at hi; rw [hi] at heval0; norm_num at heval0
    · change lam 2 = 0 at hi; rw [hi] at heval0; norm_num at heval0
    · change lam 3 = 0 at hi; rw [hi] at heval0; norm_num at heval0
  have h0_pos : 0 < lam 0 := by
    by_contra hle
    push Not at hle
    have h1 : lam 1 ≤ 0 := (hanti (by decide : (0 : Fin 4) ≤ 1)).trans hle
    have h2 : lam 2 ≤ 0 := (hanti (by decide : (0 : Fin 4) ≤ 2)).trans hle
    have h3 : lam 3 ≤ 0 := (hanti (by decide : (0 : Fin 4) ≤ 3)).trans hle
    linarith
  have h3_neg : lam 3 < 0 := by
    by_contra hnn
    push Not at hnn
    have h2 : 0 ≤ lam 2 := hnn.trans (hanti (by decide : (2 : Fin 4) ≤ 3))
    have h1 : 0 ≤ lam 1 := h2.trans (hanti (by decide : (1 : Fin 4) ≤ 2))
    have h0 : 0 ≤ lam 0 := h1.trans (hanti (by decide : (0 : Fin 4) ≤ 1))
    have h01 : 1 ≤ (1 + lam 0) * (1 + lam 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [h0]) (by linarith only [h1])
    have h23 : 1 ≤ (1 + lam 2) * (1 + lam 3) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [h2]) (by linarith only [hnn])
    have hprod : 1 ≤ (1 + lam 0) * (1 + lam 1) * (1 + lam 2) * (1 + lam 3) := by
      have := one_le_mul_of_one_le_of_one_le h01 h23
      linarith only [this]
    linarith only [hprod, heval_neg1]
  have h1_pos : 0 < lam 1 := by
    by_contra hle
    push Not at hle
    have h1n : lam 1 < 0 := lt_of_le_of_ne hle (hne0 1)
    have h2n : lam 2 < 0 := (hanti (by decide : (1 : Fin 4) ≤ 2)).trans_lt h1n
    nlinarith [mul_neg_of_pos_of_neg h0_pos h1n, mul_pos_of_neg_of_neg h2n h3_neg]
  have h2_neg : lam 2 < 0 := by
    by_contra hnn
    push Not at hnn
    have h2p : 0 < lam 2 := lt_of_le_of_ne hnn (hne0 2).symm
    nlinarith [mul_pos h0_pos h1_pos, mul_neg_of_pos_of_neg h2p h3_neg]
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ lam i < 0) = {2, 3} := by
    ext i
    fin_cases i <;> simp [h2_neg, h3_neg, not_lt.mpr h0_pos.le, not_lt.mpr h1_pos.le]
  rw [hfilt]
  decide

end OpenQuestionsMatrix

section HyperbolicityNegativeEntries

private def posRootCount (p : ℝ[X]) : ℕ :=
  (p.roots.filter fun t : ℝ ↦ 0 < t).card

private lemma posRootCount_eq_sum (p : ℝ[X]) :
    posRootCount p = ∑ x ∈ p.roots.toFinset.filter (fun t : ℝ ↦ 0 < t), p.roots.count x := by
  rw [posRootCount, ← Multiset.toFinset_sum_count_eq (p.roots.filter fun t : ℝ ↦ 0 < t)]
  have htf : (p.roots.filter fun t : ℝ ↦ 0 < t).toFinset =
      p.roots.toFinset.filter fun t : ℝ ↦ 0 < t := by
    ext x
    simp
  rw [htf]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp hx).2]

private lemma card_toFinset_filter_pos_le_deriv (p : ℝ[X]) :
    (p.roots.toFinset.filter fun t : ℝ ↦ 0 < t).card ≤
      ((p.derivative.roots.toFinset.filter fun t : ℝ ↦ 0 < t) \
        (p.roots.toFinset.filter fun t : ℝ ↦ 0 < t)).card + 1 := by
  rcases eq_or_ne p.derivative 0 with hp' | hp'
  · rw [eq_C_of_derivative_eq_zero hp']
    simp
  have hp : p ≠ 0 := ne_of_apply_ne Polynomial.derivative (by rwa [derivative_zero])
  refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ ↦ ?_
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  rw [Multiset.mem_toFinset, mem_roots hp] at hx' hy'
  obtain ⟨z, hz1, hz2⟩ := exists_deriv_eq_zero hxy p.continuousOn (hx'.1.trans hy'.1.symm)
  refine ⟨z, Finset.mem_filter.mpr ⟨?_, hx'.2.trans hz1.1⟩, hz1⟩
  rw [Multiset.mem_toFinset, mem_roots hp', IsRoot, ← p.deriv]
  exact hz2

private lemma card_toFinset_filter_pos_le_deriv_of_isRoot_zero {p : ℝ[X]} (hp : p ≠ 0)
    (hp0 : p.IsRoot 0) (hne : (p.roots.toFinset.filter fun t : ℝ ↦ 0 < t).Nonempty) :
    (p.roots.toFinset.filter fun t : ℝ ↦ 0 < t).card ≤
      ((p.derivative.roots.toFinset.filter fun t : ℝ ↦ 0 < t) \
        (p.roots.toFinset.filter fun t : ℝ ↦ 0 < t)).card := by
  rcases eq_or_ne p.derivative 0 with hp' | hp'
  · rw [eq_C_of_derivative_eq_zero hp'] at hne
    simp at hne
  let s : Finset ℝ := p.roots.toFinset.filter fun t : ℝ ↦ 0 < t
  let t : Finset ℝ := p.derivative.roots.toFinset.filter fun u : ℝ ↦ 0 < u
  let s0 : Finset ℝ := insert 0 s
  have h0_notMem : (0 : ℝ) ∉ s := by simp [s]
  have hs0_card : s0.card = s.card + 1 := Finset.card_insert_of_notMem h0_notMem
  have hs0_root : ∀ x ∈ s0, p.IsRoot x ∧ 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact ⟨hp0, le_rfl⟩
    · have hx' := Finset.mem_filter.mp hxs
      rw [Multiset.mem_toFinset, mem_roots hp] at hx'
      exact ⟨hx'.1, hx'.2.le⟩
  have hint : s0.card ≤ (t \ s0).card + 1 := by
    refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ ↦ ?_
    obtain ⟨hx_root, hx_nn⟩ := hs0_root x hx
    obtain ⟨hy_root, _⟩ := hs0_root y hy
    obtain ⟨z, hz1, hz2⟩ := exists_deriv_eq_zero hxy p.continuousOn (hx_root.trans hy_root.symm)
    refine ⟨z, Finset.mem_filter.mpr ⟨?_, hx_nn.trans_lt hz1.1⟩, hz1⟩
    rw [Multiset.mem_toFinset, mem_roots hp', IsRoot, ← p.deriv]
    exact hz2
  have hsdiff : t \ s0 ⊆ t \ s :=
    Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert 0 s)
  have hcard_le : (t \ s0).card ≤ (t \ s).card := Finset.card_le_card hsdiff
  change s.card ≤ (t \ s).card
  omega

private lemma posRootCount_le_sum_of_card_sdiff {p : ℝ[X]} (c : ℕ)
    (hcard : (p.roots.toFinset.filter fun t : ℝ ↦ 0 < t).card ≤
      ((p.derivative.roots.toFinset.filter fun u : ℝ ↦ 0 < u) \
        (p.roots.toFinset.filter fun t : ℝ ↦ 0 < t)).card + c) :
    posRootCount p ≤ posRootCount p.derivative + c := by
  let s : Finset ℝ := p.roots.toFinset.filter fun t : ℝ ↦ 0 < t
  let t : Finset ℝ := p.derivative.roots.toFinset.filter fun u : ℝ ↦ 0 < u
  calc posRootCount p
      = ∑ x ∈ s, p.roots.count x := posRootCount_eq_sum p
    _ = ∑ x ∈ s, (p.roots.count x - 1 + 1) :=
        Finset.sum_congr rfl fun x hx ↦ (tsub_add_cancel_of_le <|
          Nat.succ_le_iff.2 <| Multiset.count_pos.2 <|
            Multiset.mem_toFinset.1 (Finset.mem_filter.mp hx).1).symm
    _ = (∑ x ∈ s, (p.rootMultiplicity x - 1)) + s.card := by
        simp only [Finset.sum_add_distrib, Finset.card_eq_sum_ones, count_roots]
    _ ≤ (∑ x ∈ s, p.derivative.rootMultiplicity x) + ((t \ s).card + c) :=
        add_le_add
          (Finset.sum_le_sum fun _ _ ↦ rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _)
          hcard
    _ ≤ (∑ x ∈ s, p.derivative.roots.count x) +
          ((∑ x ∈ t \ s, p.derivative.roots.count x) + c) := by
        simp only [← count_roots, Finset.card_eq_sum_ones]
        gcongr with x hx
        rw [Nat.succ_le_iff, Multiset.count_pos, ← Multiset.mem_toFinset]
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
    _ = (∑ x ∈ s ∪ t, p.derivative.roots.count x) + c := by
        rw [← add_assoc, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_self_eq_union]
    _ = (∑ x ∈ t, p.derivative.roots.count x) + c := by
        congr 1
        refine (Finset.sum_subset Finset.subset_union_right fun x hxu hxt ↦ ?_).symm
        rcases Finset.mem_union.mp hxu with hxs | hxt'
        · have hxpos := (Finset.mem_filter.mp hxs).2
          have hxn : x ∉ p.derivative.roots.toFinset := fun hr ↦
            hxt (Finset.mem_filter.mpr ⟨hr, hxpos⟩)
          simpa only [Multiset.mem_toFinset, Multiset.count_eq_zero] using hxn
        · exact absurd hxt' hxt
    _ = posRootCount p.derivative + c := by rw [posRootCount_eq_sum]

private lemma posRootCount_le_derivative_succ (p : ℝ[X]) :
    posRootCount p ≤ posRootCount p.derivative + 1 :=
  posRootCount_le_sum_of_card_sdiff 1 (card_toFinset_filter_pos_le_deriv p)

private lemma posRootCount_le_derivative_of_isRoot_zero {p : ℝ[X]} (hp : p ≠ 0)
    (hp0 : p.IsRoot 0) (hne : 1 ≤ posRootCount p) :
    posRootCount p ≤ posRootCount p.derivative := by
  let s : Finset ℝ := p.roots.toFinset.filter fun t : ℝ ↦ 0 < t
  have hs_ne : s.Nonempty := by
    rw [posRootCount, Nat.succ_le_iff, Multiset.card_pos_iff_exists_mem] at hne
    obtain ⟨r, hr⟩ := hne
    rw [Multiset.mem_filter] at hr
    exact ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr.1, hr.2⟩⟩
  simpa using posRootCount_le_sum_of_card_sdiff 0
    (by simpa using card_toFinset_filter_pos_le_deriv_of_isRoot_zero hp hp0 hs_ne)

private lemma posRootCount_le_iterate_derivative (p : ℝ[X]) (m : ℕ) :
    posRootCount p ≤ posRootCount (Polynomial.derivative^[m] p) + m := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have h1 := posRootCount_le_derivative_succ p
    have h2 := ih p.derivative
    rw [Function.iterate_succ_apply]
    omega

private lemma one_le_posRootCount_iterate_derivative_of_isRoot_zero {p : ℝ[X]} (hp : p ≠ 0)
    (hp0 : p.IsRoot 0) {m : ℕ} (hm1 : 1 ≤ m) (hcnt : m ≤ posRootCount p) :
    1 ≤ posRootCount (Polynomial.derivative^[m] p) := by
  cases m with
  | zero => exact absurd hm1 (by decide)
  | succ m =>
    have hder := posRootCount_le_derivative_of_isRoot_zero hp hp0 (hm1.trans hcnt)
    have hit := posRootCount_le_iterate_derivative p.derivative m
    rw [Function.iterate_succ_apply]
    omega

private lemma iterate_derivative_prod_X_add_C_eval {n k : ℕ} (hkn : k ≤ n) (lam : Fin n → ℝ)
    (t : ℝ) :
    (Polynomial.derivative^[n - k] (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))).eval t =
      ((n - k).factorial : ℝ) *
        MvPolynomial.eval (fun i ↦ lam i + t) (MvPolynomial.esymm (Fin n) ℝ k) := by
  let P : ℝ[X] := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
  have hhasse := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (n - k)) P
  have hhasse_apply : (n - k).factorial • Polynomial.hasseDeriv (n - k) P =
      Polynomial.derivative^[n - k] P := by
    simpa [LinearMap.smul_apply] using hhasse
  rw [← hhasse_apply, Polynomial.eval_smul, nsmul_eq_mul, ← Polynomial.taylor_coeff]
  congr 1
  rw [Polynomial.taylor_apply, Polynomial.prod_comp]
  have heq :
      (∏ i : Fin n,
          (Polynomial.X + Polynomial.C (lam i)).comp (Polynomial.X + Polynomial.C t)) =
        ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i + t)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  rw [heq, Finset.prod_X_add_C_coeff Finset.univ (fun i ↦ lam i + t)
      (by simp [Nat.sub_le n k]),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hkn, eval_esymm_eq_sum_powersetCard]

private lemma posRootCount_prod_X_add_C {n : ℕ} (lam : Fin n → ℝ) :
    posRootCount (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))) =
      (Finset.univ.filter fun i : Fin n ↦ lam i < 0).card := by
  let P : ℝ[X] := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
  have hP_roots : P.roots = Finset.univ.val.map fun i : Fin n ↦ -lam i := by
    have hP_sub : P = ((Finset.univ.val.map fun i : Fin n ↦ -lam i).map
        fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      dsimp only [P]
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun i _ ↦ ?_
      simp [sub_neg_eq_add]
    rw [hP_sub, Polynomial.roots_multiset_prod_X_sub_C]
  rw [posRootCount, hP_roots, Multiset.filter_map, Multiset.card_map, Finset.card_def]
  congr 1
  refine Multiset.filter_congr fun i _ ↦ ?_
  simp

private lemma not_one_le_posRootCount_iterate_derivative {n k : ℕ} (hkn : k ≤ n)
    {lam : Fin n → ℝ} (hlam : lam ∈ esymmHyperbolicityCone n k) :
    ¬ 1 ≤ posRootCount
      (Polynomial.derivative^[n - k] (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))) := by
  intro h1
  let P : ℝ[X] := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
  rw [posRootCount, Nat.succ_le_iff, Multiset.card_pos_iff_exists_mem] at h1
  obtain ⟨t, ht⟩ := h1
  rw [Multiset.mem_filter] at ht
  have hQne : Polynomial.derivative^[n - k] P ≠ 0 := fun h0 ↦ by
    dsimp only [P] at h0
    simp [h0] at ht
  have hroot : (Polynomial.derivative^[n - k] P).IsRoot t := (mem_roots hQne).mp ht.1
  rw [IsRoot, iterate_derivative_prod_X_add_C_eval hkn] at hroot
  have hfac : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hes : MvPolynomial.eval (fun i ↦ lam i + t) (MvPolynomial.esymm (Fin n) ℝ k) = 0 :=
    (mul_eq_zero.mp hroot).resolve_left hfac
  exact absurd ((mem_esymmHyperbolicityCone_iff hkn).mp hlam t hes) (not_le.mpr ht.2)

/-- Every vector in `H(e^n_k)` (`k ≤ n`) has at most `n - k` negative entries (Section 2, line 130,
sentence 1). -/
theorem neg_count_le_of_mem_esymmHyperbolicityCone {n k : ℕ} (hkn : k ≤ n) {lam : Fin n → ℝ}
    (hlam : lam ∈ esymmHyperbolicityCone n k) :
    (Finset.univ.filter fun i : Fin n ↦ lam i < 0).card ≤ n - k := by
  by_contra hgt
  push Not at hgt
  have hit :=
    posRootCount_le_iterate_derivative (∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))) (n - k)
  rw [posRootCount_prod_X_add_C] at hit
  exact not_one_le_posRootCount_iterate_derivative hkn hlam (by omega)

/-- Sharp negative-entry condition (Section 2, line 130, sentence 2 repaired): for `k < n`, if
`lam ∈ H(e^n_k)` has `n - k` negative entries, then every other entry of `lam` is strictly
positive. -/
theorem other_entries_pos_of_mem_esymmHyperbolicityCone {n k : ℕ} (hkn : k < n) {lam : Fin n → ℝ}
    (hlam : lam ∈ esymmHyperbolicityCone n k)
    (hneg : (Finset.univ.filter fun i : Fin n ↦ lam i < 0).card = n - k) :
    ∀ i : Fin n, ¬ lam i < 0 → 0 < lam i := by
  intro i hi_nonneg
  by_contra hi_not_pos
  have hi0 : lam i = 0 := le_antisymm (not_lt.mp hi_not_pos) (not_lt.mp hi_nonneg)
  let P : ℝ[X] := ∏ j : Fin n, (Polynomial.X + Polynomial.C (lam j))
  have hP_ne : P ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ (fun j ↦ Polynomial.X + Polynomial.C (lam j))
      fun j _ ↦ Polynomial.monic_X_add_C (lam j)).ne_zero
  have hP_root0 : P.IsRoot 0 := by
    rw [IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0])
  have hpos_cnt : posRootCount P = n - k := by rw [posRootCount_prod_X_add_C, hneg]
  have h1 := one_le_posRootCount_iterate_derivative_of_isRoot_zero hP_ne hP_root0 (m := n - k)
    (by omega) hpos_cnt.ge
  exact not_one_le_posRootCount_iterate_derivative hkn.le hlam h1

/-- Non-vacuity witness for `other_entries_pos_of_mem_esymmHyperbolicityCone` at
`(n, k) = (3, 2)` given by `lam = ![4, 4, -2]`. -/
theorem other_entries_pos_of_mem_esymmHyperbolicityCone_nonvacuous :
    ∃ lam : Fin 3 → ℝ,
      lam ∈ esymmHyperbolicityCone 3 2 ∧
      (Finset.univ.filter fun i : Fin 3 ↦ lam i < 0).card = 3 - 2 ∧
      ∀ i : Fin 3, ¬ lam i < 0 → 0 < lam i := by
  have hmem : (![4, 4, -2] : Fin 3 → ℝ) ∈ esymmHyperbolicityCone 3 2 := by
    rw [mem_esymmHyperbolicityCone_iff (by omega)]
    intro t ht
    rw [eval_esymm_eq_sum_powersetCard] at ht
    have hcards : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    rw [hcards, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at ht
    simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht
    rcases mul_eq_zero.mp (show (4 + t) * (3 * t) = 0 by linarith) with h1 | h2 <;> linarith
  have hneg :
      (Finset.univ.filter fun i : Fin 3 ↦ (![4, 4, -2] : Fin 3 → ℝ) i < 0).card = 3 - 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (![4, 4, -2] : Fin 3 → ℝ) i < 0) = {2} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; decide
  exact ⟨![4, 4, -2], hmem, hneg,
    other_entries_pos_of_mem_esymmHyperbolicityCone (by omega) hmem hneg⟩

/-- Endpoint counterexample (`k = n = 2`) for Section 2, line 130, sentence 2: `lam = (1, 0)` is
a nonzero vector in `H(e^2_2)` with `2 - 2 = 0` negative entries, yet `lam 1 = 0` is not
positive. -/
theorem esymmHyperbolicityCone_boundary_zero_counterexample :
    ∃ lam : Fin 2 → ℝ,
      lam ≠ 0 ∧
      lam ∈ esymmHyperbolicityCone 2 2 ∧
      (Finset.univ.filter fun i : Fin 2 ↦ lam i < 0).card = 2 - 2 ∧
      ∃ i : Fin 2, ¬ lam i < 0 ∧ ¬ 0 < lam i := by
  refine ⟨![1, 0], ?_, ?_, ?_, 1, ?_⟩
  · intro h0; have := congr_fun h0 0; norm_num at this
  · rw [show esymmHyperbolicityCone 2 2 = {y : Fin 2 → ℝ | ∀ i, 0 ≤ y i} from
      MvPolynomial.hyperbolicityCone_esymm_card (ι := Fin 2)]
    intro i; fin_cases i <;> norm_num
  · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i < 0) = ∅ := by
      ext i; fin_cases i <;> norm_num
    simp [hfilt]
  · norm_num

end HyperbolicityNegativeEntries

end Papers.arxiv_2103_15811

end
