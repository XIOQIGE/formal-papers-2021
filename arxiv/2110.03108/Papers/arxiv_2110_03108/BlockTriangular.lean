module

public import PaperLib.LinearAlgebra.Matrix.NoncommDet
import Mathlib.GroupTheory.Perm.Fin

/-!
# Bottom-Row Laplace Expansion and Block-Triangular Noncommutative Determinants

This module establishes the bottom-row Laplace expansion for the row-ordered noncommutative
determinant `Matrix.ncDet` over an arbitrary associative ring `R` (without assuming commutativity),
together with its applications to matrices whose last row vanishes outside the bottom-right entry
and to block upper-triangular matrices.

For a square matrix `M : Matrix (Fin (n + 1)) (Fin (n + 1)) R`, expanding along the bottom row
yields
$$
  \mathrm{ncDet}(M)
  = \sum_{j=0}^{n} (-1)^{n + j}\, \mathrm{ncDet}(M_{\mathrm{castSucc},\, \mathrm{succAbove}_j})
    \cdot M_{n, j},
$$
preserving the strict top-to-bottom multiplication order of rows. As immediate consequences, a
matrix whose bottom row vanishes except at the last entry factors on the right by its bottom-right
entry, and a block upper-triangular matrix with zero lower-left `(n - k) × k` block satisfies
$$
  \mathrm{ncDet}(A)
  = \mathrm{ncDet}(A_{[k],[k]}) \cdot \mathrm{ncDet}(A_{[k+1..n],[k+1..n]}).
$$

## Main declarations

* `Papers.arxiv_2110_03108.ncDet_succ_row_last`: bottom-row Laplace expansion for
  `Matrix.ncDet` over `[Ring R]`.
* `Papers.arxiv_2110_03108.ncDet_succ_eq_mul_last_of_last_row_zero`: single-entry bottom-row
  factorization for `(n + 1) × (n + 1)` matrices over `[Ring R]`.
* `Papers.arxiv_2110_03108.ncDet_eq_mul_last_of_last_row_zero`: single-entry bottom-row
  factorization for positive `n × n` matrices over `[Ring R]`.
* `Papers.arxiv_2110_03108.ncDet_block_upperTriangular`: block upper-triangular factorization of
  `Matrix.ncDet` over `[Ring R]`.
* `Papers.arxiv_2110_03108.ncDet_fin_three_last_row_zero`,
  `Papers.arxiv_2110_03108.ncDet_fin_four_block_upperTriangular`: concrete `3 × 3` and `4 × 4`
  block examples over `[Ring R]`.

## Source correspondence

Corresponds to `prepieri.tex` (`arXiv:2110.03108v2`):
* Footnote in proof of Lemma 4.10:
  `Papers.arxiv_2110_03108.ncDet_succ_row_last`.
* Lemma 3.2: `Papers.arxiv_2110_03108.ncDet_succ_eq_mul_last_of_last_row_zero`,
  `Papers.arxiv_2110_03108.ncDet_eq_mul_last_of_last_row_zero`.
* Example 3.3 (following Lemma 3.2):
  `Papers.arxiv_2110_03108.ncDet_fin_three_last_row_zero`.
* Lemma 4.10: `Papers.arxiv_2110_03108.ncDet_block_upperTriangular`.
* Example 4.11 (following Lemma 4.10):
  `Papers.arxiv_2110_03108.ncDet_fin_four_block_upperTriangular`.
-/

@[expose] public section

namespace Papers.arxiv_2110_03108

section NoncommDetBlock

variable {R : Type*} [Ring R]

private lemma finRotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

private lemma list_prod_ofFn_succ' {n : ℕ} (f : Fin (n + 1) → R) :
    (List.ofFn f).prod = (List.ofFn fun i : Fin n ↦ f i.castSucc).prod * f (Fin.last n) := by
  rw [List.ofFn_succ', List.prod_concat]

private lemma neg_one_pow_add_twice (k a : ℕ) :
    (-1 : ℤ) ^ (k + a + k) = (-1 : ℤ) ^ a := by
  have hexp : k + a + k = 2 * k + a := by omega
  rw [hexp, pow_add, pow_mul]
  simp

private lemma neg_one_pow_self_add (n : ℕ) :
    (-1 : ℤ) ^ (n + n) = 1 := by
  have hexp : n + n = 2 * n := by omega
  rw [hexp, pow_mul]
  simp

private lemma ncDet_reindex_eq {m n : ℕ} (h : m = n) (M : Matrix (Fin m) (Fin m) R) :
    M.ncDet = (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)).ncDet := by
  subst h
  rfl

private lemma natAdd_succAbove_castAdd {k m : ℕ} (j : Fin (m + 1)) (i : Fin k) :
    (Fin.natAdd k j).succAbove (Fin.castAdd m i) = Fin.castAdd (m + 1) i := by
  rw [Fin.succAbove_of_castSucc_lt]
  · ext
    simp
  · rw [Fin.lt_def]
    simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]
    omega

private lemma natAdd_succAbove_natAdd {k m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (Fin.natAdd k j).succAbove (Fin.natAdd k i) = Fin.natAdd k (j.succAbove i) := by
  by_cases h : i.castSucc < j
  · have h' : (Fin.natAdd k i).castSucc < Fin.natAdd k j := by
      rw [Fin.lt_def] at h ⊢
      simp only [Fin.val_castSucc, Fin.val_natAdd] at h ⊢
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
    ext
    simp
  · have hle : j ≤ i.castSucc := not_lt.mp h
    have hle' : Fin.natAdd k j ≤ (Fin.natAdd k i).castSucc := by
      rw [Fin.le_def] at hle ⊢
      simp only [Fin.val_castSucc, Fin.val_natAdd] at hle ⊢
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]
    ext
    simp
    omega

/-- Bottom-row Laplace expansion of the row-ordered noncommutative determinant over any associative
ring `R`:
$$\mathrm{ncDet}(M) = \sum_{j=0}^{n} (-1)^{n + j}\,
  \mathrm{ncDet}(M_{\mathrm{castSucc},\, \mathrm{succAbove}_j}) \cdot M_{n, j}.$$ -/
theorem ncDet_succ_row_last {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.ncDet = ∑ j : Fin (n + 1),
      (-1 : ℤ) ^ (n + (j : ℕ)) •
        ((M.submatrix Fin.castSucc j.succAbove).ncDet * M (Fin.last n) j) := by
  rcases n with _ | m
  · simp
  · let e : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 2)) :=
      Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight (finRotate (m + 2)))
    rw [Matrix.ncDet_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.ncDet_def, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have he_eq : e (j, τ) = Equiv.Perm.decomposeFin'Symm j τ * finRotate (m + 2) := rfl
    have he_last : e (j, τ) (Fin.last (m + 1)) = j := by
      rw [he_eq, Equiv.Perm.mul_apply, finRotate_last, Equiv.Perm.decomposeFin'Symm_zero]
    have he_castSucc : ∀ i : Fin (m + 1), e (j, τ) i.castSucc = j.succAbove (τ i) := by
      intro i
      rw [he_eq, Equiv.Perm.mul_apply, finRotate_castSucc, Equiv.Perm.decomposeFin'Symm_succ]
    have hsign : Equiv.Perm.sign (e (j, τ)) =
        (-1 : ℤˣ) ^ (m + 1 + (j : ℕ)) * Equiv.Perm.sign τ := by
      rw [he_eq, map_mul, Equiv.Perm.sign_decomposeFin'Symm, sign_finRotate,
        show m + 2 - 1 = m + 1 from rfl, mul_right_comm, ← pow_add, add_comm (j : ℕ) (m + 1)]
    rw [hsign, list_prod_ofFn_succ', he_last]
    simp only [he_castSucc, Matrix.submatrix_apply, Units.smul_def,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_smul, smul_mul_assoc]

/-- If the last row of an `(n + 1) × (n + 1)` matrix `M` over an associative ring `R` vanishes
outside its rightmost entry, then `M.ncDet` equals the product of its leading `n × n` principal
minor's noncommutative determinant and `M (Fin.last n) (Fin.last n)`. -/
theorem ncDet_succ_eq_mul_last_of_last_row_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hM : ∀ j : Fin n, M (Fin.last n) j.castSucc = 0) :
    M.ncDet = (M.submatrix Fin.castSucc Fin.castSucc).ncDet * M (Fin.last n) (Fin.last n) := by
  rw [ncDet_succ_row_last]
  refine (Finset.sum_eq_single (Fin.last n) ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  · intro j _ hj
    have hjlt : (j : ℕ) < n := Fin.val_lt_last hj
    have hjcast : (⟨(j : ℕ), hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
    rw [← hjcast, hM ⟨(j : ℕ), hjlt⟩, mul_zero, smul_zero]
  · rw [Fin.val_last, neg_one_pow_self_add, one_smul, Fin.succAbove_last]

/-- If `0 < n` and the last row of an `n × n` matrix `A` over an associative ring `R` vanishes in
all columns `j` with `j + 1 < n`, then `A.ncDet` equals the product of the noncommutative
determinant of its leading `(n - 1) × (n - 1)` principal submatrix and its bottom-right entry. -/
theorem ncDet_eq_mul_last_of_last_row_zero {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ j : Fin n, (j : ℕ) + 1 < n → A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ j = 0) :
    A.ncDet =
      (Matrix.of fun i j : Fin (n - 1) ↦
        A (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j)).ncDet *
        A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hM : ∀ j : Fin m, A (Fin.last m) j.castSucc = 0 := fun j ↦
    hA j.castSucc (Nat.succ_lt_succ j.isLt)
  have hsub : (Matrix.of fun i j : Fin ((m + 1) - 1) ↦
      A (Fin.castLE (Nat.sub_le (m + 1) 1) i) (Fin.castLE (Nat.sub_le (m + 1) 1) j)) =
      A.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    rfl
  rw [hsub]
  exact ncDet_succ_eq_mul_last_of_last_row_zero A hM

private lemma ncDet_block_upperTriangular_add (k : ℕ) :
    ∀ (m : ℕ) (A : Matrix (Fin (k + m)) (Fin (k + m)) R),
      (∀ i j : Fin (k + m), k ≤ (i : ℕ) → (j : ℕ) < k → A i j = 0) →
      A.ncDet =
        (Matrix.of fun i j : Fin k ↦ A (Fin.castAdd m i) (Fin.castAdd m j)).ncDet *
        (Matrix.of fun i j : Fin m ↦ A (Fin.natAdd k i) (Fin.natAdd k j)).ncDet
  | 0, A, _ => by
    rw [Matrix.ncDet_fin_zero, mul_one]
    rfl
  | m + 1, A, hA => by
    let TL : Matrix (Fin k) (Fin k) R :=
      Matrix.of fun i j ↦ A (Fin.castAdd (m + 1) i) (Fin.castAdd (m + 1) j)
    let BR : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j ↦ A (Fin.natAdd k i) (Fin.natAdd k j)
    change A.ncDet = TL.ncDet * BR.ncDet
    have hexpand : A.ncDet = ∑ j : Fin (k + (m + 1)),
        (-1 : ℤ) ^ (k + m + (j : ℕ)) •
          ((A.submatrix Fin.castSucc j.succAbove).ncDet * A (Fin.last (k + m)) j) :=
      ncDet_succ_row_last (n := k + m) A
    rw [hexpand, Fin.sum_univ_add (a := k) (b := m + 1)]
    have hleft : ∑ j : Fin k,
        (-1 : ℤ) ^ (k + m + (Fin.castAdd (m + 1) j : ℕ)) •
          ((A.submatrix Fin.castSucc (Fin.castAdd (m + 1) j).succAbove).ncDet *
            A (Fin.last (k + m)) (Fin.castAdd (m + 1) j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hzero : A (Fin.last (k + m)) (Fin.castAdd (m + 1) j) = 0 :=
        hA (Fin.last (k + m)) (Fin.castAdd (m + 1) j) (by simp) (by simp)
      rw [hzero, mul_zero, smul_zero]
    rw [hleft, zero_add, ncDet_succ_row_last BR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hB_tria : ∀ r c : Fin (k + m), k ≤ (r : ℕ) → (c : ℕ) < k →
        (A.submatrix Fin.castSucc (Fin.natAdd k j).succAbove) r c = 0 := by
      intro r c hr hc
      rw [Matrix.submatrix_apply]
      have hlt : c.castSucc < Fin.natAdd k j := by
        rw [Fin.lt_def]
        simp only [Fin.val_castSucc, Fin.val_natAdd]
        omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      exact hA r.castSucc c.castSucc (by simpa using hr) (by simpa using hc)
    have hih := ncDet_block_upperTriangular_add k m
      (A.submatrix Fin.castSucc (Fin.natAdd k j).succAbove) hB_tria
    have hTL : (Matrix.of fun r c : Fin k ↦
        (A.submatrix Fin.castSucc (Fin.natAdd k j).succAbove)
          (Fin.castAdd m r) (Fin.castAdd m c)) = TL := by
      ext r c
      simp only [TL, Matrix.of_apply, Matrix.submatrix_apply, natAdd_succAbove_castAdd]
      congr 1
    have hBR : (Matrix.of fun r c : Fin m ↦
        (A.submatrix Fin.castSucc (Fin.natAdd k j).succAbove)
          (Fin.natAdd k r) (Fin.natAdd k c)) = BR.submatrix Fin.castSucc j.succAbove := by
      ext r c
      simp only [BR, Matrix.of_apply, Matrix.submatrix_apply, natAdd_succAbove_natAdd]
      congr 1
    have hlast : A (Fin.last (k + m)) (Fin.natAdd k j) = BR (Fin.last m) j := by
      simp only [BR, Matrix.of_apply]
      congr 1
    have hsign : (-1 : ℤ) ^ (k + m + (Fin.natAdd k j : ℕ)) = (-1 : ℤ) ^ (m + (j : ℕ)) := by
      have hexp : k + m + (Fin.natAdd k j : ℕ) = k + (m + (j : ℕ)) + k := by
        simp only [Fin.val_natAdd]
        omega
      rw [hexp, neg_one_pow_add_twice]
    rw [hih, hTL, hBR, hlast, hsign, mul_assoc, mul_smul_comm]

/-- Block upper-triangular factorization of `Matrix.ncDet` over any associative ring `R`: if
`k ≤ n` and `A i j = 0` whenever `k ≤ i` and `j < k`, then `A.ncDet` equals the product of the
noncommutative determinants of the top-left `k × k` block and bottom-right `(n - k) × (n - k)`
block. -/
theorem ncDet_block_upperTriangular {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → A i j = 0) :
    A.ncDet =
      (Matrix.of fun i j : Fin k ↦ A (Fin.castLE hk i) (Fin.castLE hk j)).ncDet *
      (Matrix.of fun i j : Fin (n - k) ↦
        A ⟨k + (i : ℕ), by omega⟩ ⟨k + (j : ℕ), by omega⟩).ncDet := by
  have hkn : k + (n - k) = n := Nat.add_sub_of_le hk
  rw [ncDet_reindex_eq hkn.symm A]
  have hA' : ∀ i j : Fin (k + (n - k)), k ≤ (i : ℕ) → (j : ℕ) < k →
      (A.submatrix (Fin.cast hkn) (Fin.cast hkn)) i j = 0 := by
    intro i j hi hj
    exact hA (Fin.cast hkn i) (Fin.cast hkn j) (by simpa using hi) (by simpa using hj)
  rw [ncDet_block_upperTriangular_add k (n - k) _ hA']
  rfl

/-- Concrete `3 × 3` single-entry bottom-row factorization over any associative ring `R`:
a `3 × 3` matrix with bottom row `(0, 0, g)` has noncommutative determinant equal to the
noncommutative determinant of its top-left `2 × 2` block multiplied on the right by `g`. -/
theorem ncDet_fin_three_last_row_zero (a b c d e f g : R) :
    (Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => a | 0, 1 => b | 0, 2 => c
      | 1, 0 => d | 1, 1 => e | 1, 2 => f
      | _, 0 => 0 | _, 1 => 0 | _, _ => g).ncDet =
      (Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => a | 0, 1 => b
        | _, 0 => d | _, _ => e).ncDet * g := by
  have h := ncDet_succ_eq_mul_last_of_last_row_zero
    (Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => a | 0, 1 => b | 0, 2 => c
      | 1, 0 => d | 1, 1 => e | 1, 2 => f
      | _, 0 => 0 | _, 1 => 0 | _, _ => g)
    (fun j ↦ by fin_cases j <;> rfl)
  exact h.trans (by congr 1)

/-- Concrete `4 × 4` block upper-triangular factorization with `2 × 2` blocks over any associative
ring `R`. -/
theorem ncDet_fin_four_block_upperTriangular
    (a11 a12 a13 a14 a21 a22 a23 a24 a33 a34 a43 a44 : R) :
    (Matrix.of fun i j : Fin 4 ↦
      match i.1, j.1 with
      | 0, 0 => a11 | 0, 1 => a12 | 0, 2 => a13 | 0, 3 => a14
      | 1, 0 => a21 | 1, 1 => a22 | 1, 2 => a23 | 1, 3 => a24
      | 2, 0 => 0   | 2, 1 => 0   | 2, 2 => a33 | 2, 3 => a34
      | _, 0 => 0   | _, 1 => 0   | _, 2 => a43 | _, _ => a44).ncDet =
      (Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => a11 | 0, 1 => a12
        | _, 0 => a21 | _, _ => a22).ncDet *
      (Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => a33 | 0, 1 => a34
        | _, 0 => a43 | _, _ => a44).ncDet := by
  have h := ncDet_block_upperTriangular (n := 4) (k := 2) (by decide)
    (Matrix.of fun i j : Fin 4 ↦
      match i.1, j.1 with
      | 0, 0 => a11 | 0, 1 => a12 | 0, 2 => a13 | 0, 3 => a14
      | 1, 0 => a21 | 1, 1 => a22 | 1, 2 => a23 | 1, 3 => a24
      | 2, 0 => 0   | 2, 1 => 0   | 2, 2 => a33 | 2, 3 => a34
      | _, 0 => 0   | _, 1 => 0   | _, 2 => a43 | _, _ => a44)
    (fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  exact h.trans (by congr 1)

end NoncommDetBlock

end Papers.arxiv_2110_03108
