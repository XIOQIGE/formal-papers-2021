module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04148.Defs
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card

/-!
# Convex Matrices with Constant Row and Column Sums

Formalization of the constant-line-sum classification in Section 3 of
*Convex $(0,1)$-Matrices and Their Epitopes* (`arXiv:2101.04148v1`, Theorem `\ref{pr:convex-k-e}`
and the succeeding Kronecker product characterization and enumeration).

## Main results

* `Papers.arxiv_2101_04148.kroneckerReindex_permMatrix_allOnes_mem_convexClass`: for every
  `σ : Equiv.Perm (Fin p)`, `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` lies in
  $\mathcal{C}_{pl, pk}(ke, le)$.
* `Papers.arxiv_2101_04148.kroneckerReindex_permMatrix_allOnes_injective`: injectivity of
  `σ ↦ Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` when `0 < k` and `0 < l`.
* `Papers.arxiv_2101_04148.exists_convexClass_constLineSums_iff`: repaired Theorem
  `\ref{pr:convex-k-e}` — for positive `k` and `l`, $\mathcal{C}_{m,n}(ke, le)$ is nonempty iff
  `m = p * l` and `n = p * k` for some `p : ℕ`.
* `Papers.arxiv_2101_04148.existsUnique_perm_eq_kroneckerReindex_of_convexClass`: structural block
  decomposition showing every matrix in $\mathcal{C}_{pl, pk}(ke, le)$ equals
  `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` for a unique permutation `σ`.
* `Papers.arxiv_2101_04148.convexClass_constLineSums_eq_kronecker`,
  `Papers.arxiv_2101_04148.convexClass_constLineSums_eq_kronecker_isPermutationMatrix`, and
  `Papers.arxiv_2101_04148.ncard_convexClass_constLineSums`: Kronecker characterization
  $\mathcal{C}_{pl, pk}(ke, le) = \{ P \otimes J_{l,k} \}$ (in both `Equiv.Perm` and
  `Matrix.IsPermutationMatrix` forms) and $|\mathcal{C}_{pl, pk}(ke, le)| = p!$.
* `Papers.arxiv_2101_04148.pr_convex_k_e_swapped_counterexample_4x2` and
  `Papers.arxiv_2101_04148.pr_convex_k_e_swapped_counterexample_2x4`: counterexamples with
  `0 < k ≤ m` and `0 < l ≤ n` refuting the unamended swapped condition `m = p * k ∧ n = p * l`.

## Source correspondence

Corresponds to Section 3 (`\ref{pr:convex-k-e}` and the Kronecker product remark, lines 763–796)
of `main.tex` (`arXiv:2101.04148v1`).

## Formalization notes

Theorem `\ref{pr:convex-k-e}` in `arXiv:2101.04148v1` swaps `k` and `l`, assuming `k ≤ m, l ≤ n`
and concluding `m = p * k, n = p * l` (and writing `J_{k,l}` instead of `J_{l,k}`). Since row sums
are `k` and column sums are `l`, the sharp conditions for positive `k` and `l` are `m = p * l` and
`n = p * k` (forcing `k ≤ n` and `l ≤ m` whenever `p ≥ 1`). See `Papers/arxiv_2101_04148/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_04148

open Finset PaperLib

/-! ### 1. Kronecker block-permutation matrices `P ⊗ J_{l,k}` -/

section KroneckerBlocks

private lemma val_finProdFinEquiv {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).1 = b.1 + n * a.1 := rfl

private lemma divNat_finProdFinEquiv {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))

private lemma divNat_mono {m n : ℕ} {a b : Fin (m * n)} (hab : a ≤ b) :
    a.divNat ≤ b.divNat := by
  change a.1 / n ≤ b.1 / n
  exact Nat.div_le_div_right hab

/-- Entrywise formula for `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)`. -/
lemma kroneckerReindex_permMatrix_allOnes_apply {p l k : ℕ} (σ : Equiv.Perm (Fin p))
    (i : Fin (p * l)) (j : Fin (p * k)) :
    Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k) i j =
      if σ i.divNat = j.divNat then 1 else 0 := by
  rw [Matrix.kroneckerReindex_apply, Matrix.permMatrix_apply, allOnes_apply, mul_one]

/-- Characterization of the `1`-entries of `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)`.
-/
lemma kroneckerReindex_permMatrix_allOnes_eq_one_iff {p l k : ℕ} (σ : Equiv.Perm (Fin p))
    (i : Fin (p * l)) (j : Fin (p * k)) :
    Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k) i j = 1 ↔ σ i.divNat = j.divNat := by
  rw [kroneckerReindex_permMatrix_allOnes_apply]
  split_ifs with h <;> simp [h]

/-- Every block-permutation matrix `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` is
`{0, 1}`-valued. -/
lemma isZeroOneValued_kroneckerReindex_permMatrix_allOnes {p l k : ℕ} (σ : Equiv.Perm (Fin p)) :
    (Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)).IsZeroOneValued := by
  intro i j
  rw [kroneckerReindex_permMatrix_allOnes_apply]
  split_ifs <;> simp

/-- Every block-permutation matrix `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` is
convex. -/
theorem isConvex_kroneckerReindex_permMatrix_allOnes {p l k : ℕ} (σ : Equiv.Perm (Fin p)) :
    IsConvex (Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)) := by
  have hzo := isZeroOneValued_kroneckerReindex_permMatrix_allOnes (l := l) (k := k) σ
  rw [isConvex_iff, isRowConvex_iff, isColConvex_iff]
  refine ⟨⟨hzo, fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_⟩,
    ⟨hzo, fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_⟩⟩
  · rw [kroneckerReindex_permMatrix_allOnes_eq_one_iff] at h1 h3 ⊢
    exact (le_antisymm (h3 ▸ divNat_mono h23) (h1 ▸ divNat_mono h12)).symm
  · rw [kroneckerReindex_permMatrix_allOnes_eq_one_iff] at h1 h3 ⊢
    have hi13 : i₁.divNat = i₃.divNat := σ.injective (h1.trans h3.symm)
    have hi2 : i₂.divNat = i₁.divNat :=
      le_antisymm (hi13 ▸ divNat_mono h23) (divNat_mono h12)
    rw [hi2, h1]

/-- Every row of `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` has sum `k`. -/
@[simp, grind =]
theorem rowSum_kroneckerReindex_permMatrix_allOnes {p l k : ℕ} (σ : Equiv.Perm (Fin p))
    (i : Fin (p * l)) :
    (Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)).rowSum i = k := by
  rw [Matrix.rowSum_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kroneckerReindex_permMatrix_allOnes_apply, divNat_finProdFinEquiv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_one, mul_zero]

/-- Every column of `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` has sum `l`. -/
@[simp, grind =]
theorem colSum_kroneckerReindex_permMatrix_allOnes {p l k : ℕ} (σ : Equiv.Perm (Fin p))
    (j : Fin (p * k)) :
    (Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)).colSum j = l := by
  rw [Matrix.colSum_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kroneckerReindex_permMatrix_allOnes_apply, divNat_finProdFinEquiv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_eq_single (σ.symm j.divNat)]
  · simp
  · intro a _ ha
    have hne : σ a ≠ j.divNat := fun heq ↦ ha (σ.symm_apply_eq.mpr heq.symm).symm
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- For every permutation `σ : Equiv.Perm (Fin p)`,
`Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)` lies in $\mathcal{C}_{pl, pk}(ke, le)$.
-/
theorem kroneckerReindex_permMatrix_allOnes_mem_convexClass {p l k : ℕ}
    (σ : Equiv.Perm (Fin p)) :
    Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k) ∈
      convexClass (fun _ : Fin (p * l) ↦ k) (fun _ : Fin (p * k) ↦ l) := by
  rw [mem_convexClass]
  refine ⟨isConvex_kroneckerReindex_permMatrix_allOnes σ, ?_, ?_⟩
  · ext i; exact rowSum_kroneckerReindex_permMatrix_allOnes σ i
  · ext j; exact colSum_kroneckerReindex_permMatrix_allOnes σ j

/-- When `0 < k` and `0 < l`, the map `σ ↦ Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)`
is injective on `Equiv.Perm (Fin p)`. -/
theorem kroneckerReindex_permMatrix_allOnes_injective {p l k : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Function.Injective
      (fun σ : Equiv.Perm (Fin p) ↦ Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)) := by
  intro σ τ h
  apply Matrix.permMatrix_injective (R := ℕ)
  ext a b
  have hij := congrFun (congrFun h (finProdFinEquiv (a, ⟨0, hl⟩))) (finProdFinEquiv (b, ⟨0, hk⟩))
  dsimp only at hij
  rw [Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.kroneckerReindex_apply_finProdFinEquiv,
    allOnes_apply, mul_one, mul_one] at hij
  exact hij

end KroneckerBlocks

/-! ### 2. Submatrix preservation and divisibility (`\ref{pr:convex-k-e}`) -/

section SubmatrixAndDivisibility

private lemma filter_eq_Icc_of_interval {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hconv : ∀ a b c : Fin N, a ≤ b → b ≤ c → P a → P c → P b)
    (hne : (univ.filter P).Nonempty) :
    univ.filter P = Finset.Icc ((univ.filter P).min' hne) ((univ.filter P).max' hne) ∧
      (univ.filter P).min' hne ≤ (univ.filter P).max' hne := by
  let a := (univ.filter P).min' hne
  let b := (univ.filter P).max' hne
  have ha_mem : P a := (mem_filter.mp (min'_mem _ hne)).2
  have hb_mem : P b := (mem_filter.mp (max'_mem _ hne)).2
  refine ⟨?_, min'_le _ _ (max'_mem _ hne)⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, Finset.mem_Icc]
  exact ⟨fun hx ↦ ⟨min'_le _ _ (mem_filter.mpr ⟨mem_univ x, hx⟩),
      le_max' _ _ (mem_filter.mpr ⟨mem_univ x, hx⟩)⟩,
    fun ⟨hax, hxb⟩ ↦ hconv a x b hax hxb ha_mem hb_mem⟩

private lemma pred_iff_lt_card_of_zero {N d : ℕ} (hN : 0 < N) (P : Fin N → Prop) [DecidablePred P]
    (hconv : ∀ a b c : Fin N, a ≤ b → b ≤ c → P a → P c → P b)
    (h0 : P ⟨0, hN⟩) (hcard : (univ.filter P).card = d) (x : Fin N) :
    P x ↔ x.1 < d := by
  let r0 : Fin N := ⟨0, hN⟩
  have hne : (univ.filter P).Nonempty := ⟨r0, mem_filter.mpr ⟨mem_univ r0, h0⟩⟩
  let mx := (univ.filter P).max' hne
  have hmx : P mx := (mem_filter.mp (max'_mem _ hne)).2
  have hset : univ.filter P = Finset.Icc r0 mx := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Finset.mem_Icc]
    exact ⟨fun hy ↦ ⟨Fin.le_iff_val_le_val.mpr (Nat.zero_le _),
        le_max' _ _ (mem_filter.mpr ⟨mem_univ y, hy⟩)⟩,
      fun ⟨_, hyb⟩ ↦ hconv r0 y mx (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) hyb h0 hmx⟩
  have hcard_icc : (Finset.Icc r0 mx).card = d := hset ▸ hcard
  rw [Fin.card_Icc] at hcard_icc
  have hx_mem : P x ↔ x ∈ Finset.Icc r0 mx := by
    have := congrArg (x ∈ ·) hset
    simpa using this
  rw [hx_mem, Finset.mem_Icc, Fin.le_def, Fin.le_def]
  dsimp [r0] at hcard_icc ⊢
  omega

private lemma isConvex_submatrix_of_strictMono {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {f : Fin m' → Fin m} {g : Fin n' → Fin n} (hf : StrictMono f) (hg : StrictMono g) :
    IsConvex (A.submatrix f g) := by
  have hzo : (A.submatrix f g).IsZeroOneValued := hA.isZeroOneValued.submatrix f g
  rw [isConvex_iff, isRowConvex_iff, isColConvex_iff] at hA ⊢
  refine ⟨⟨hzo, fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_⟩,
    ⟨hzo, fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_⟩⟩
  · exact hA.1.2 (f i) (g j₁) (g j₂) (g j₃) (hg.monotone h12) (hg.monotone h23) h1 h3
  · exact hA.2.2 (g j) (f i₁) (f i₂) (f i₃) (hf.monotone h12) (hf.monotone h23) h1 h3

private lemma rowSum_submatrix_eq_of_subset_range {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    {f : Fin m' → Fin m} {g : Fin n' → Fin n} (hg : Function.Injective g)
    (hsub : ∀ (i : Fin m') (j : Fin n), A (f i) j = 1 → ∃ j' : Fin n', g j' = j)
    (i : Fin m') :
    (A.submatrix f g).rowSum i = A.rowSum (f i) := by
  have hzo_sub : (A.submatrix f g).IsZeroOneValued := hA.submatrix f g
  rw [rowSum_eq_card_filter hzo_sub, rowSum_eq_card_filter hA]
  have hset : univ.filter (fun j : Fin n ↦ A (f i) j = 1) =
      (univ.filter fun j' : Fin n' ↦ (A.submatrix f g) i j' = 1).map ⟨g, hg⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Matrix.submatrix_apply]
    constructor
    · intro hj
      obtain ⟨j', rfl⟩ := hsub i j hj
      exact ⟨j', mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact (mem_filter.mp hj').2
  rw [hset, card_map]

private lemma colSum_submatrix_eq_of_subset_range {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    {f : Fin m' → Fin m} {g : Fin n' → Fin n} (hf : Function.Injective f)
    (hsub : ∀ (j : Fin n') (i : Fin m), A i (g j) = 1 → ∃ i' : Fin m', f i' = i)
    (j : Fin n') :
    (A.submatrix f g).colSum j = A.colSum (g j) := by
  have hzo_sub : (A.submatrix f g).IsZeroOneValued := hA.submatrix f g
  rw [colSum_eq_card_filter hzo_sub, colSum_eq_card_filter hA]
  have hset : univ.filter (fun i : Fin m ↦ A i (g j) = 1) =
      (univ.filter fun i' : Fin m' ↦ (A.submatrix f g) i' j = 1).map ⟨f, hf⟩ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Matrix.submatrix_apply]
    constructor
    · intro hi
      obtain ⟨i', rfl⟩ := hsub j i hi
      exact ⟨i', mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    · rintro ⟨i', hi', rfl⟩
      exact (mem_filter.mp hi').2
  rw [hset, card_map]

private lemma exists_mul_eq_of_convex_aux {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∀ m' n' : ℕ, ∀ B : Matrix (Fin m') (Fin n') ℕ,
      IsConvex B → (∀ i : Fin m', B.rowSum i = k) → (∀ j : Fin n', B.colSum j = l) →
      ∃ p : ℕ, m' = p * l ∧ n' = p * k := by
  intro m'
  induction m' using Nat.strong_induction_on with
  | ind m' ih =>
    intro n' B hBC hBR hBS
    have hzo : B.IsZeroOneValued := hBC.isZeroOneValued
    by_cases hm0 : m' = 0
    · subst hm0
      have hsum := Matrix.sum_rowSum_eq_sum_colSum B
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have hn0 : n' = 0 := by
        by_contra hn_pos
        have hn_p : 0 < n' := Nat.pos_of_ne_zero hn_pos
        have hlt : ∑ j : Fin n', B.colSum j = n' * l := by simp [hBS]
        nlinarith
      exact ⟨0, by simp, by simp [hn0]⟩
    · have hmpos : 0 < m' := Nat.pos_of_ne_zero hm0
      have hnpos : 0 < n' := by
        have hi : B.rowSum ⟨0, hmpos⟩ = k := hBR ⟨0, hmpos⟩
        have hle := rowSum_le hzo ⟨0, hmpos⟩
        omega
      let col0 : Fin n' := ⟨0, hnpos⟩
      have hcol0_ne : (univ.filter fun i : Fin m' ↦ B i col0 = 1).Nonempty := by
        rw [← Finset.card_pos, ← colSum_eq_card_filter hzo col0, hBS col0]
        exact hl
      obtain ⟨hcol0_eq, hi0_le_mx⟩ := filter_eq_Icc_of_interval (fun i ↦ B i col0 = 1)
        (fun _ _ _ hab hbc ha hc ↦ hBC.col_eq_one_of_le_of_le col0 hab hbc ha hc)
        hcol0_ne
      let i0 := (univ.filter fun i : Fin m' ↦ B i col0 = 1).min' hcol0_ne
      let mx := (univ.filter fun i : Fin m' ↦ B i col0 = 1).max' hcol0_ne
      have hcol0_card : (Finset.Icc i0 mx).card = l := by
        rw [← hcol0_eq, ← colSum_eq_card_filter hzo col0, hBS col0]
      rw [Fin.card_Icc] at hcol0_card
      have hlm' : i0.1 + l ≤ m' := by have := mx.2; omega
      have hrow_block : ∀ i : Fin m', i0.1 ≤ i.1 → i.1 < i0.1 + l →
          ∀ j : Fin n', B i j = 1 ↔ j.1 < k := by
        intro i hi1 hi2 j
        have hi_mem : i ∈ Finset.Icc i0 mx := Finset.mem_Icc.mpr ⟨hi1, by dsimp [mx]; omega⟩
        have hi_col0 : B i col0 = 1 := by
          rw [← hcol0_eq, mem_filter] at hi_mem
          exact hi_mem.2
        have hcard_row : (univ.filter fun j' : Fin n' ↦ B i j' = 1).card = k := by
          rw [← rowSum_eq_card_filter hzo i, hBR i]
        exact pred_iff_lt_card_of_zero hnpos (fun j' ↦ B i j' = 1)
          (fun _ _ _ hab hbc ha hc ↦ hBC.row_eq_one_of_le_of_le i hab hbc ha hc)
          hi_col0 hcard_row j
      have hkn' : k ≤ n' := by
        have := rowSum_le hzo i0
        rw [hBR i0] at this
        exact this
      have hblock_zero_col : ∀ i : Fin m', ¬ (i0.1 ≤ i.1 ∧ i.1 < i0.1 + l) →
          ∀ j : Fin n', j.1 < k → B i j = 0 := by
        intro i hnot j hj
        apply eq_zero_of_ne_one hzo
        intro hij
        have hrow_full : (univ.filter fun i' : Fin m' ↦ B i' j = 1).card = l := by
          rw [← colSum_eq_card_filter hzo j, hBS j]
        have hsub : Finset.Icc i0 mx ⊆ univ.filter fun i' : Fin m' ↦ B i' j = 1 := by
          intro i' hi'
          simp only [Finset.mem_Icc, mem_filter, mem_univ, true_and, Fin.le_def] at hi' ⊢
          exact (hrow_block i' hi'.1 (by omega) j).mpr hj
        have hcard_icc : (Finset.Icc i0 mx).card = l := by rw [Fin.card_Icc]; omega
        have heq := eq_of_subset_of_card_le hsub (by omega)
        have hi_mem : i ∈ Finset.Icc i0 mx := by rw [heq]; simp [hij]
        simp only [Finset.mem_Icc, Fin.le_def] at hi_mem
        exact hnot ⟨hi_mem.1, by omega⟩
      let m'' := m' - l
      let n'' := n' - k
      let rowMap (i : Fin m'') : Fin m' :=
        ⟨if i.1 < i0.1 then i.1 else i.1 + l, by split_ifs <;> omega⟩
      let colMap (j : Fin n'') : Fin n' := ⟨j.1 + k, by omega⟩
      let B' : Matrix (Fin m'') (Fin n'') ℕ := B.submatrix rowMap colMap
      have hrowMap_mono : StrictMono rowMap := by
        intro a b hab
        simp only [rowMap, Fin.lt_def]
        split_ifs with ha hb <;> omega
      have hcolMap_mono : StrictMono colMap := fun a b hab ↦
        Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hab) k)
      have hB'C : IsConvex B' := isConvex_submatrix_of_strictMono hBC hrowMap_mono hcolMap_mono
      have hrowMap_outside :
          ∀ i : Fin m'', ¬ (i0.1 ≤ (rowMap i).1 ∧ (rowMap i).1 < i0.1 + l) := by
        intro i ⟨h1, h2⟩
        simp only [rowMap] at h1 h2
        split_ifs at h1 h2 <;> omega
      have hB'R : ∀ i : Fin m'', B'.rowSum i = k := by
        intro i
        rw [rowSum_submatrix_eq_of_subset_range hzo hcolMap_mono.injective]
        · exact hBR (rowMap i)
        · intro i' j hj
          have hj_ge : k ≤ j.1 := by
            by_contra hlt
            have hz := hblock_zero_col (rowMap i') (hrowMap_outside i') j (by omega)
            omega
          exact ⟨⟨j.1 - k, by omega⟩, Fin.ext (Nat.sub_add_cancel hj_ge)⟩
      have hB'S : ∀ j : Fin n'', B'.colSum j = l := by
        intro j
        rw [colSum_submatrix_eq_of_subset_range hzo hrowMap_mono.injective]
        · exact hBS (colMap j)
        · intro j' i hi
          have hout : ¬ (i0.1 ≤ i.1 ∧ i.1 < i0.1 + l) := by
            rintro ⟨ha, hb⟩
            have hlt := (hrow_block i ha hb (colMap j')).mp hi
            simp [colMap] at hlt
          by_cases hlt : i.1 < i0.1
          · exact ⟨⟨i.1, by omega⟩, Fin.ext (by dsimp [rowMap]; simp [hlt])⟩
          · refine ⟨⟨i.1 - l, by omega⟩, Fin.ext ?_⟩
            dsimp [rowMap]
            split_ifs <;> omega
      obtain ⟨q, hmq, hnq⟩ := ih m'' (by omega) n'' B' hB'C hB'R hB'S
      refine ⟨q + 1, ?_, ?_⟩
      · dsimp [m''] at hmq
        have : (q + 1) * l = q * l + l := by ring
        omega
      · dsimp [n''] at hnq
        have : (q + 1) * k = q * k + k := by ring
        omega

/-- If $\mathcal{C}_{m,n}(ke, le)$ contains a matrix and `0 < k`, `0 < l`, then `m = p * l` and
`n = p * k` for some `p : ℕ`. -/
theorem exists_mul_eq_of_convexClass {m n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A ∈ convexClass (fun _ : Fin m ↦ k) (fun _ : Fin n ↦ l)) :
    ∃ p : ℕ, m = p * l ∧ n = p * k := by
  rw [mem_convexClass] at hA
  exact exists_mul_eq_of_convex_aux hk hl m n A hA.1 (congrFun hA.2.1) (congrFun hA.2.2)

/-- **Theorem (`\ref{pr:convex-k-e}`, repaired):** Let $k$ and $l$ be positive integers. The class
$\mathcal{C}_{m,n}(ke, le)$ is nonempty if and only if there exists $p \in \mathbb{N}$ with
$m = p \cdot l$ and $n = p \cdot k$. -/
theorem exists_convexClass_constLineSums_iff {m n k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (convexClass (fun _ : Fin m ↦ k) (fun _ : Fin n ↦ l)).Nonempty ↔
      ∃ p : ℕ, m = p * l ∧ n = p * k := by
  constructor
  · rintro ⟨A, hA⟩
    exact exists_mul_eq_of_convexClass hk hl hA
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨Matrix.kroneckerReindex ((1 : Equiv.Perm (Fin p)).permMatrix ℕ) (allOnes l k),
      kroneckerReindex_permMatrix_allOnes_mem_convexClass (1 : Equiv.Perm (Fin p))⟩

end SubmatrixAndDivisibility

/-! ### 3. Kronecker product characterization and `p!` enumeration -/

section KroneckerCharacterization

private lemma divNat_eq_iff_bounds {p d : ℕ} (x : Fin (p * d)) (b : Fin p) :
    x.divNat = b ↔ b.1 * d ≤ x.1 ∧ x.1 < b.1 * d + d := by
  have hx : x = finProdFinEquiv (x.divNat, x.modNat) := by
    simpa using (finProdFinEquiv.apply_symm_apply x).symm
  have hval : x.1 = x.modNat.1 + d * x.divNat.1 := by
    conv_lhs => rw [hx, val_finProdFinEquiv]
  have hmod : x.modNat.1 < d := x.modNat.isLt
  constructor
  · rintro rfl
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x.divNat.1 + 1 ≤ b.1 := hlt
      nlinarith
    · have : b.1 + 1 ≤ x.divNat.1 := hgt
      nlinarith

private lemma exists_perm_eq_kroneckerReindex_aux {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∀ p : ℕ, ∀ A : Matrix (Fin (p * l)) (Fin (p * k)) ℕ,
      A ∈ convexClass (fun _ : Fin (p * l) ↦ k) (fun _ : Fin (p * k) ↦ l) →
      ∃ σ : Equiv.Perm (Fin p), A = Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k) := by
  intro p
  induction p with
  | zero =>
    intro A _
    exact ⟨1, by ext i; exact Fin.elim0 (i.cast (Nat.zero_mul l))⟩
  | succ p' ih =>
    intro A hA
    classical
    rw [mem_convexClass] at hA
    rcases hA with ⟨hC, hR, hS⟩
    have hzo : A.IsZeroOneValued := hC.isZeroOneValued
    have hmpos : 0 < (p' + 1) * l := Nat.mul_pos (Nat.succ_pos p') hl
    have hnpos : 0 < (p' + 1) * k := Nat.mul_pos (Nat.succ_pos p') hk
    let r0 : Fin ((p' + 1) * l) := ⟨0, hmpos⟩
    have hrow0_ne : (univ.filter fun j : Fin ((p' + 1) * k) ↦ A r0 j = 1).Nonempty := by
      rw [← Finset.card_pos, ← rowSum_eq_card_filter hzo r0, congrFun hR r0]
      exact hk
    obtain ⟨hrow0_eq, hc0_le_mxc⟩ := filter_eq_Icc_of_interval (fun j ↦ A r0 j = 1)
      (fun _ _ _ hab hbc ha hc ↦ hC.row_eq_one_of_le_of_le r0 hab hbc ha hc)
      hrow0_ne
    let c0 := (univ.filter fun j : Fin ((p' + 1) * k) ↦ A r0 j = 1).min' hrow0_ne
    let mx_c := (univ.filter fun j : Fin ((p' + 1) * k) ↦ A r0 j = 1).max' hrow0_ne
    have hrow0_card : (Finset.Icc c0 mx_c).card = k := by
      rw [← hrow0_eq, ← rowSum_eq_card_filter hzo r0, congrFun hR r0]
    rw [Fin.card_Icc] at hrow0_card
    have hck_le : c0.1 + k ≤ (p' + 1) * k := by have := mx_c.2; omega
    have hcol_band : ∀ j : Fin ((p' + 1) * k), c0.1 ≤ j.1 → j.1 < c0.1 + k →
        ∀ i : Fin ((p' + 1) * l), A i j = 1 ↔ i.1 < l := by
      intro j hj1 hj2 i
      have hj_mem : j ∈ Finset.Icc c0 mx_c := by
        rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
        omega
      have hr0_j : A r0 j = 1 := by
        rw [← hrow0_eq, mem_filter] at hj_mem
        exact hj_mem.2
      have hcard_col : (univ.filter fun i' : Fin ((p' + 1) * l) ↦ A i' j = 1).card = l := by
        rw [← colSum_eq_card_filter hzo j, congrFun hS j]
      exact pred_iff_lt_card_of_zero hmpos (fun i' ↦ A i' j = 1)
        (fun _ _ _ hab hbc ha hc ↦ hC.col_eq_one_of_le_of_le j hab hbc ha hc)
        hr0_j hcard_col i
    have htop_block : ∀ i : Fin ((p' + 1) * l), i.1 < l →
        ∀ j : Fin ((p' + 1) * k), A i j = 1 ↔ c0.1 ≤ j.1 ∧ j.1 < c0.1 + k := by
      intro i hi j
      have hrow_full : (univ.filter fun j' : Fin ((p' + 1) * k) ↦ A i j' = 1).card = k := by
        rw [← rowSum_eq_card_filter hzo i, congrFun hR i]
      have hsub : Finset.Icc c0 mx_c ⊆ univ.filter fun j' : Fin ((p' + 1) * k) ↦ A i j' = 1 := by
        intro j' hj'
        simp only [Finset.mem_Icc, mem_filter, mem_univ, true_and, Fin.le_def] at hj' ⊢
        exact (hcol_band j' hj'.1 (by omega) i).mpr hi
      have hcard_icc : (Finset.Icc c0 mx_c).card = k := by rw [Fin.card_Icc]; omega
      have heq := eq_of_subset_of_card_le hsub (by omega)
      have hj_mem : A i j = 1 ↔ j ∈ Finset.Icc c0 mx_c := by
        have := congrArg (j ∈ ·) heq
        simpa using this.symm
      rw [hj_mem, Finset.mem_Icc, Fin.le_def, Fin.le_def]
      omega
    have hbelow_zero : ∀ i : Fin ((p' + 1) * l), l ≤ i.1 →
        ∀ j : Fin ((p' + 1) * k), c0.1 ≤ j.1 → j.1 < c0.1 + k → A i j = 0 := by
      intro i hi j hj1 hj2
      apply eq_zero_of_ne_one hzo
      intro hij
      have hlt := (hcol_band j hj1 hj2 i).mp hij
      omega
    let L : Finset (Fin ((p' + 1) * l)) :=
      univ.filter fun i ↦ ∃ j : Fin ((p' + 1) * k), j.1 < c0.1 ∧ A i j = 1
    have hL_left : ∀ i ∈ L, ∀ j : Fin ((p' + 1) * k), A i j = 1 → j.1 < c0.1 := by
      intro i hiL j hij
      simp only [L, mem_filter, mem_univ, true_and] at hiL
      obtain ⟨j₁, hj₁_lt, hj₁_eq⟩ := hiL
      have hi_ge : l ≤ i.1 := by
        by_contra hlt
        have := (htop_block i (by omega) j₁).mp hj₁_eq
        omega
      by_contra hj_ge
      push Not at hj_ge
      have hj_gt : c0.1 + k ≤ j.1 := by
        by_contra hj_lt
        have hz := hbelow_zero i hi_ge j hj_ge (by omega)
        omega
      have hc0_eq := hC.row_eq_one_of_le_of_le i
        (Fin.le_iff_val_le_val.mpr (le_of_lt hj₁_lt)) (Fin.le_iff_val_le_val.mpr hj_ge)
        hj₁_eq hij
      have hc0_zero := hbelow_zero i hi_ge c0 le_rfl (by omega)
      omega
    let rowL : Fin L.card → Fin ((p' + 1) * l) := fun a ↦ L.orderEmbOfFin rfl a
    let colL : Fin c0.1 → Fin ((p' + 1) * k) := fun b ↦ ⟨b.1, lt_trans b.2 c0.2⟩
    let AL : Matrix (Fin L.card) (Fin c0.1) ℕ := A.submatrix rowL colL
    have hrowL_mono : StrictMono rowL := (L.orderEmbOfFin rfl).strictMono
    have hcolL_mono : StrictMono colL := fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp hab)
    have hAL_conv : IsConvex AL := isConvex_submatrix_of_strictMono hC hrowL_mono hcolL_mono
    have hAL_row : ∀ a : Fin L.card, AL.rowSum a = k := by
      intro a
      rw [rowSum_submatrix_eq_of_subset_range hzo hcolL_mono.injective]
      · exact congrFun hR (rowL a)
      · intro a' j hj
        have hj_lt := hL_left (rowL a') (Finset.orderEmbOfFin_mem L rfl a') j hj
        exact ⟨⟨j.1, hj_lt⟩, Fin.ext rfl⟩
    have hAL_col : ∀ b : Fin c0.1, AL.colSum b = l := by
      intro b
      rw [colSum_submatrix_eq_of_subset_range hzo hrowL_mono.injective]
      · exact congrFun hS (colL b)
      · intro b' i hi
        have hiL : i ∈ L := mem_filter.mpr ⟨mem_univ i, ⟨colL b', b'.2, hi⟩⟩
        exact (Finset.range_orderEmbOfFin L rfl).ge hiL
    have hAL_mem : AL ∈ convexClass (fun _ : Fin L.card ↦ k) (fun _ : Fin c0.1 ↦ l) := by
      rw [mem_convexClass]
      exact ⟨hAL_conv, funext hAL_row, funext hAL_col⟩
    obtain ⟨qNat, _, hc0_div⟩ := exists_mul_eq_of_convexClass hk hl hAL_mem
    have hq_lt : qNat < p' + 1 := by
      have : (qNat + 1) * k ≤ (p' + 1) * k := by
        calc (qNat + 1) * k = qNat * k + k := by ring
          _ = c0.1 + k := by rw [hc0_div]
          _ ≤ (p' + 1) * k := hck_le
      exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le (by nlinarith) this)
    let q : Fin (p' + 1) := ⟨qNat, hq_lt⟩
    have hc0_eq_qk : c0.1 = q.1 * k := hc0_div
    let rowMap (i' : Fin (p' * l)) : Fin ((p' + 1) * l) :=
      ⟨i'.1 + l, by nlinarith [i'.isLt]⟩
    let colMap (j' : Fin (p' * k)) : Fin ((p' + 1) * k) :=
      ⟨if j'.1 < q.1 * k then j'.1 else j'.1 + k, by split_ifs <;> nlinarith [j'.isLt, q.isLt]⟩
    have hrowMap_mono : StrictMono rowMap := fun a b hab ↦
      Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hab) l)
    have hcolMap_mono : StrictMono colMap := by
      intro a b hab
      simp only [colMap, Fin.lt_def] at hab ⊢
      split_ifs <;> omega
    let A' : Matrix (Fin (p' * l)) (Fin (p' * k)) ℕ := A.submatrix rowMap colMap
    have hA'C : IsConvex A' := isConvex_submatrix_of_strictMono hC hrowMap_mono hcolMap_mono
    have hA'R : ∀ i' : Fin (p' * l), A'.rowSum i' = k := by
      intro i'
      rw [rowSum_submatrix_eq_of_subset_range hzo hcolMap_mono.injective]
      · exact congrFun hR (rowMap i')
      · intro i'' j hj
        have hge : l ≤ (rowMap i'').1 := by dsimp [rowMap]; omega
        have hout : ¬ (c0.1 ≤ j.1 ∧ j.1 < c0.1 + k) := by
          rintro ⟨hj1, hj2⟩
          have hz := hbelow_zero (rowMap i'') hge j hj1 hj2
          omega
        rw [hc0_eq_qk] at hout
        by_cases hlt : j.1 < q.1 * k
        · exact ⟨⟨j.1, by nlinarith [q.isLt]⟩, Fin.ext (by dsimp [colMap]; simp [hlt])⟩
        · have hmul : (p' + 1) * k = p' * k + k := by ring
          have hj_lt : j.1 < (p' + 1) * k := j.2
          refine ⟨⟨j.1 - k, by omega⟩, Fin.ext ?_⟩
          dsimp [colMap]
          split_ifs <;> omega
    have hA'S : ∀ j' : Fin (p' * k), A'.colSum j' = l := by
      intro j'
      rw [colSum_submatrix_eq_of_subset_range hzo hrowMap_mono.injective]
      · exact congrFun hS (colMap j')
      · intro j'' i hi
        have hi_ge : l ≤ i.1 := by
          by_contra hlt
          have hmem := (htop_block i (by omega) (colMap j'')).mp hi
          simp only [colMap, hc0_eq_qk] at hmem
          split_ifs at hmem <;> omega
        have hmul : (p' + 1) * l = p' * l + l := by ring
        have hi_lt : i.1 < (p' + 1) * l := i.2
        exact ⟨⟨i.1 - l, by omega⟩, Fin.ext (by dsimp [rowMap]; omega)⟩
    have hA'_mem : A' ∈ convexClass (fun _ : Fin (p' * l) ↦ k) (fun _ : Fin (p' * k) ↦ l) := by
      rw [mem_convexClass]
      exact ⟨hA'C, funext hA'R, funext hA'S⟩
    obtain ⟨τ, hτ⟩ := ih A' hA'_mem
    let fPerm : Fin (p' + 1) → Fin (p' + 1) := Fin.cases q (fun a ↦ q.succAbove (τ a))
    have hfPerm_inj : Function.Injective fPerm := by
      intro x y hxy
      induction x using Fin.cases with
      | zero =>
        cases y using Fin.cases with
        | zero => rfl
        | succ b =>
          simp only [fPerm, Fin.cases_zero, Fin.cases_succ] at hxy
          exact False.elim ((Fin.succAbove_ne q (τ b)).symm hxy)
      | succ a =>
        cases y using Fin.cases with
        | zero =>
          simp only [fPerm, Fin.cases_zero, Fin.cases_succ] at hxy
          exact False.elim (Fin.succAbove_ne q (τ a) hxy)
        | succ b =>
          simp only [fPerm, Fin.cases_succ] at hxy
          exact congrArg Fin.succ (τ.injective ((Fin.strictMono_succAbove q).injective hxy))
    let σ : Equiv.Perm (Fin (p' + 1)) :=
      Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hfPerm_inj)
    have hσ0 : σ 0 = q := by simp [σ, fPerm]
    have hσsucc : ∀ a : Fin p', σ a.succ = q.succAbove (τ a) := fun a ↦ by simp [σ, fPerm]
    refine ⟨σ, ?_⟩
    ext i j
    rw [kroneckerReindex_permMatrix_allOnes_apply]
    have hrowMap_eq : ∀ (a' : Fin p') (r : Fin l),
        rowMap (finProdFinEquiv (a', r)) = finProdFinEquiv (a'.succ, r) := fun a' r ↦ by
      apply Fin.ext; dsimp [rowMap]
      rw [val_finProdFinEquiv, val_finProdFinEquiv, Fin.val_succ]; ring
    have hcolMap_eq : ∀ (b' : Fin p') (s : Fin k),
        colMap (finProdFinEquiv (b', s)) = finProdFinEquiv (q.succAbove b', s) := fun b' s ↦ by
      apply Fin.ext; dsimp [colMap]; rw [val_finProdFinEquiv]
      have hs : s.1 < k := s.isLt
      by_cases hlt : b'.castSucc < q
      · have hcond : s.1 + k * b'.1 < q.1 * k := by
          have hb1 : b'.1 + 1 ≤ q.1 := hlt
          nlinarith
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
          Fin.succAbove_of_castSucc_lt _ _ hlt, val_finProdFinEquiv, Fin.val_castSucc]
      · have hle : q ≤ b'.castSucc := le_of_not_gt hlt
        have hcond : ¬ (s.1 + k * b'.1 < q.1 * k) := by
          have hqb : q.1 ≤ b'.1 := hle
          nlinarith
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond),
          Fin.succAbove_of_le_castSucc _ _ hle, val_finProdFinEquiv, Fin.val_succ]; ring
    have hi_eq : i = finProdFinEquiv (i.divNat, i.modNat) :=
      by simpa using (finProdFinEquiv.apply_symm_apply i).symm
    have hj_eq : j = finProdFinEquiv (j.divNat, j.modNat) :=
      by simpa using (finProdFinEquiv.apply_symm_apply j).symm
    have hdiv_i_zero : i.divNat = 0 ↔ i.1 < l := by rw [divNat_eq_iff_bounds]; simp
    have hdiv_j_q : j.divNat = q ↔ c0.1 ≤ j.1 ∧ j.1 < c0.1 + k := by
      rw [divNat_eq_iff_bounds, hc0_eq_qk]
    rcases Fin.eq_zero_or_eq_succ i.divNat with ha0 | ⟨a', ha'⟩
    · have hi_lt : i.1 < l := hdiv_i_zero.mp ha0
      by_cases hbq : j.divNat = q
      · have hA1 : A i j = 1 := (htop_block i hi_lt j).mpr (hdiv_j_q.mp hbq)
        rw [ha0, hbq, hσ0]; simp [hA1]
      · have hj_not : ¬ (c0.1 ≤ j.1 ∧ j.1 < c0.1 + k) := fun h ↦ hbq (hdiv_j_q.mpr h)
        have hA0 : A i j = 0 := eq_zero_of_ne_one hzo (mt (htop_block i hi_lt j).mp hj_not)
        have hne : σ i.divNat ≠ j.divNat := by rw [ha0, hσ0]; exact Ne.symm hbq
        simp [hA0, hne]
    · have hi_ge : l ≤ i.1 := by
        by_contra hlt
        have ha0 := hdiv_i_zero.mpr (by omega)
        rw [ha0] at ha'; exact absurd ha' (Fin.succ_ne_zero a').symm
      by_cases hbq : j.divNat = q
      · have hj_band := hdiv_j_q.mp hbq
        have hA0 : A i j = 0 := hbelow_zero i hi_ge j hj_band.1 hj_band.2
        have hne : σ i.divNat ≠ j.divNat := by
          rw [ha', hσsucc, hbq]; exact Fin.succAbove_ne q (τ a')
        simp [hA0, hne]
      · obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbq
        let i' := finProdFinEquiv (a', i.modNat)
        let j' := finProdFinEquiv (b', j.modNat)
        have hA_sub : A i j = A' i' j' := by
          change A i j = A (rowMap i') (colMap j')
          rw [show rowMap i' = i from by dsimp [i']; rw [hrowMap_eq, ← ha']; exact hi_eq.symm,
            show colMap j' = j from by dsimp [j']; rw [hcolMap_eq, hb']; exact hj_eq.symm]
        rw [hA_sub, hτ, kroneckerReindex_permMatrix_allOnes_apply,
          divNat_finProdFinEquiv, divNat_finProdFinEquiv, ha', hσsucc, ← hb']
        simp only [(Fin.strictMono_succAbove q).injective.eq_iff]

/-- **Structural block-decomposition theorem:** For `0 < k` and `0 < l`, every matrix in
$\mathcal{C}_{pl, pk}(ke, le)$ equals `Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)`
for a unique permutation `σ : Equiv.Perm (Fin p)`. -/
theorem existsUnique_perm_eq_kroneckerReindex_of_convexClass {p k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {A : Matrix (Fin (p * l)) (Fin (p * k)) ℕ}
    (hA : A ∈ convexClass (fun _ : Fin (p * l) ↦ k) (fun _ : Fin (p * k) ↦ l)) :
    ∃! σ : Equiv.Perm (Fin p), A = Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k) := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_kroneckerReindex_aux hk hl p A hA
  refine ⟨σ, hσ, fun τ hτ ↦ ?_⟩
  exact kroneckerReindex_permMatrix_allOnes_injective hk hl (hτ.symm.trans hσ)

/-- **Kronecker product characterization (`main.tex` §3):** For `0 < k` and `0 < l`,
$\mathcal{C}_{pl, pk}(ke, le)$ is the set of matrices `Matrix.kroneckerReindex P (allOnes l k)`
as `P` ranges over `p × p` permutation matrices. -/
theorem convexClass_constLineSums_eq_kronecker {p k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    convexClass (fun _ : Fin (p * l) ↦ k) (fun _ : Fin (p * k) ↦ l) =
      { M | ∃ σ : Equiv.Perm (Fin p),
        M = Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k) } := by
  ext M
  exact ⟨fun hM ↦ exists_perm_eq_kroneckerReindex_aux hk hl p M hM,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ kroneckerReindex_permMatrix_allOnes_mem_convexClass σ⟩

/-- **Kronecker product characterization (`main.tex` §3, `Matrix.IsPermutationMatrix` form):**
For `0 < k` and `0 < l`, $\mathcal{C}_{pl, pk}(ke, le)$ is the set of matrices
`Matrix.kroneckerReindex P (allOnes l k)` as `P` ranges over `p × p` permutation matrices. -/
theorem convexClass_constLineSums_eq_kronecker_isPermutationMatrix {p k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) :
    convexClass (fun _ : Fin (p * l) ↦ k) (fun _ : Fin (p * k) ↦ l) =
      { M | ∃ P : Matrix (Fin p) (Fin p) ℕ,
        P.IsPermutationMatrix ∧ M = Matrix.kroneckerReindex P (allOnes l k) } := by
  rw [convexClass_constLineSums_eq_kronecker hk hl]
  ext M
  simp only [Set.mem_ofPred_eq, Matrix.isPermutationMatrix_def]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.permMatrix ℕ, ⟨σ, rfl⟩, rfl⟩
  · rintro ⟨P, ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ, rfl⟩

/-- **Cardinality formula (`main.tex` §3):** For `0 < k` and `0 < l`,
$|\mathcal{C}_{pl, pk}(ke, le)| = p!$. -/
theorem ncard_convexClass_constLineSums {p k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (convexClass (fun _ : Fin (p * l) ↦ k) (fun _ : Fin (p * k) ↦ l)).ncard = Nat.factorial p := by
  rw [convexClass_constLineSums_eq_kronecker hk hl]
  let f : Equiv.Perm (Fin p) → Matrix (Fin (p * l)) (Fin (p * k)) ℕ :=
    fun σ ↦ Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k)
  have himg :
      { M | ∃ σ : Equiv.Perm (Fin p),
          M = Matrix.kroneckerReindex (σ.permMatrix ℕ) (allOnes l k) } =
        f '' (Set.univ : Set (Equiv.Perm (Fin p))) := by
    ext M; simp [f, eq_comm]
  rw [himg, (kroneckerReindex_permMatrix_allOnes_injective hk hl).injOn.ncard_image,
    Set.ncard_univ, Nat.card_perm, Nat.card_fin]

end KroneckerCharacterization

/-! ### 4. Counterexamples to the unamended swapped statement -/

section SwappedCounterexamples

/-- First counterexample to the unamended swapped statement of Theorem `\ref{pr:convex-k-e}`:
for `m = 4, n = 2, k = 1, l = 2`, both `0 < k ≤ m` and `0 < l ≤ n` hold, and
$\mathcal{C}_{4,2}(1e, 2e)$ is nonempty (witnessed by $J_{2,1} \oplus J_{2,1}$), whereas
`4 = p * 1 ∧ 2 = p * 2` has no solution `p : ℕ`. -/
theorem pr_convex_k_e_swapped_counterexample_4x2 :
    (0 < 1 ∧ 1 ≤ 4 ∧ 0 < 2 ∧ 2 ≤ 2) ∧
      (convexClass (fun _ : Fin 4 ↦ 1) (fun _ : Fin 2 ↦ 2)).Nonempty ∧
      ¬ ∃ p : ℕ, 4 = p * 1 ∧ 2 = p * 2 := by
  refine ⟨by omega, ⟨Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ if i.1 / 2 = j.1 then 1 else 0, ?_⟩,
    ?_⟩
  · have heq :
        (Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ if i.1 / 2 = j.1 then 1 else 0) =
          Matrix.kroneckerReindex ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) (allOnes 2 1) := by
      ext i j
      rw [Matrix.of_apply, kroneckerReindex_permMatrix_allOnes_apply, Equiv.Perm.one_apply]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; ext; change i.1 / 2 = j.1 / 1; simpa using h1
      · exfalso; apply h1; have h := congrArg Fin.val h3; change i.1 / 2 = j.1 / 1 at h
        simpa using h
      · rfl
    rw [heq]
    exact kroneckerReindex_permMatrix_allOnes_mem_convexClass (p := 2) (l := 2) (k := 1) 1
  · rintro ⟨p, h4, h2⟩
    omega

/-- Second counterexample to the unamended swapped statement of Theorem `\ref{pr:convex-k-e}`:
for `m = 2, n = 4, k = 2, l = 1`, both `0 < k ≤ m` and `0 < l ≤ n` hold, and
$\mathcal{C}_{2,4}(2e, 1e)$ is nonempty (witnessed by $J_{1,2} \oplus J_{1,2}$), whereas
`2 = p * 2 ∧ 4 = p * 1` has no solution `p : ℕ`. -/
theorem pr_convex_k_e_swapped_counterexample_2x4 :
    (0 < 2 ∧ 2 ≤ 2 ∧ 0 < 1 ∧ 1 ≤ 4) ∧
      (convexClass (fun _ : Fin 2 ↦ 2) (fun _ : Fin 4 ↦ 1)).Nonempty ∧
      ¬ ∃ p : ℕ, 2 = p * 2 ∧ 4 = p * 1 := by
  refine ⟨by omega, ⟨Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i.1 = j.1 / 2 then 1 else 0, ?_⟩,
    ?_⟩
  · have heq :
        (Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i.1 = j.1 / 2 then 1 else 0) =
          Matrix.kroneckerReindex ((1 : Equiv.Perm (Fin 2)).permMatrix ℕ) (allOnes 1 2) := by
      ext i j
      rw [Matrix.of_apply, kroneckerReindex_permMatrix_allOnes_apply, Equiv.Perm.one_apply]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; ext; change i.1 / 1 = j.1 / 2; simpa using h1
      · exfalso; apply h1; have h := congrArg Fin.val h3; change i.1 / 1 = j.1 / 2 at h
        simpa using h
      · rfl
    rw [heq]
    exact kroneckerReindex_permMatrix_allOnes_mem_convexClass (p := 2) (l := 1) (k := 2) 1
  · rintro ⟨p, h2, h4⟩
    omega

end SwappedCounterexamples

end Papers.arxiv_2101_04148
