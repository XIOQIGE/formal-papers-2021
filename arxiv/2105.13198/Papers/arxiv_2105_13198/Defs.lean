module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, "On the Sparsity Bound
   for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem",
   arXiv:2105.13198 (v1), https://arxiv.org/abs/2105.13198. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.Spark

import Mathlib.Data.List.Sort

/-!
# Compressive Sensing Sparsity, Submatrices, Coherence, and Row-Sorted Averages

Core definitions and API for Stankovic (2021), *On the Sparsity Bound for the Existence of a
Unique Solution in Compressive Sensing by the Gershgorin Theorem* (`arXiv:2105.13198v1`):

1. **Signal sparsity (`\ell_0`-norm)**: `l0Norm`, `IsSparse`, support finset bridges, and
   subadditivity under vector subtraction (`isSparse_sub_two_mul`).
2. **Column-restricted submatrices**: `submatrixCols` (`\mathbf{A}_K` / `\mathbf{A}_{2K}`) and
   `restrictSupport` (`\mathbf{X}_K`), with `mulVec_submatrixCols_restrictSupport`.
3. **Energy normalization and coherence indices**: `IsEnergyNormalized`, `normPairCoherence`
   (`|\mu_{mk}|`), `colCoherence` (`\mu`), and equality with `Matrix.mutualCoherence` over `ℝ`.
4. **Row-sorted off-diagonal coherence averages**: `sortedRowOffDiagCoherence` (`s(m, p)`),
   `rowTopAvgCoherence` (`\beta_{\mathbf{A}}(p)`), `globalTopAvgCoherence`
   (`\alpha_{\mathbf{A}}(p)`), and `secondRowTopAvgCoherence` (`\gamma_{\mathbf{A}}(p)`),
   together with order-statistic sum dominance lemmas.

## Main declarations

- `l0Norm`, `IsSparse`, `supportFinset`, `submatrixCols`, `restrictSupport`.
- `IsEnergyNormalized`, `normPairCoherence`, `colCoherence`.
- `sortedRowOffDiagCoherence`, `rowTopAvgCoherence`, `globalTopAvgCoherence`,
  `secondRowTopAvgCoherence`.

## Source correspondence

- `Coherence_gersh_T.tex` (`arXiv:2105.13198v1`):
  - Section 2 (`Definitions`): `l0Norm`, `IsSparse`, `supportFinset`, `submatrixCols`,
    `restrictSupport`, `IsEnergyNormalized`.
  - Section 4 (`Coherence`): `normPairCoherence`, `colCoherence`,
    `colCoherence_eq_mutualCoherence`.
  - Section 6 (`Improved Bound`, Eqs. (14), (15), (17), (18)) and Figure 1:
    `sortedRowOffDiagCoherence`, `rowTopAvgCoherence`, `globalTopAvgCoherence`,
    `secondRowTopAvgCoherence`.

## Formalization notes

None in the definitions of Sections 2, 4, and 6 (see `README.md#formalization-notes` for a
numerical-table typo in Section 7).
-/

@[expose] public section

namespace Papers.arxiv_2105_13198

open scoped InnerProductSpace Matrix

/-! ### Section 1: Signal sparsity and `\ell_0`-norm -/

section Sparsity

variable {n 𝕜 : Type*} [Zero 𝕜]

/-- The `\ell_0`-norm `\|\mathbf{X}\|_0` of a signal `x : n → 𝕜`, defined as the cardinality of
its support `{k | x k ≠ 0}`. -/
noncomputable def l0Norm (x : n → 𝕜) : ℕ :=
  (Function.support x).ncard

theorem l0Norm_def (x : n → 𝕜) : l0Norm x = (Function.support x).ncard := rfl

@[simp]
theorem l0Norm_zero : l0Norm (0 : n → 𝕜) = 0 := by
  simp [l0Norm_def]

/-- A signal `x : n → 𝕜` is `K`-sparse if `l0Norm x ≤ K`. -/
def IsSparse (x : n → 𝕜) (K : ℕ) : Prop :=
  l0Norm x ≤ K

theorem isSparse_def (x : n → 𝕜) (K : ℕ) : IsSparse x K = (l0Norm x ≤ K) := rfl

@[simp]
theorem isSparse_iff {x : n → 𝕜} {K : ℕ} : IsSparse x K ↔ l0Norm x ≤ K := Iff.rfl

theorem isSparse_zero (K : ℕ) : IsSparse (0 : n → 𝕜) K := by
  simp

theorem isSparse_of_l0Norm_eq {x : n → 𝕜} {K : ℕ} (h : l0Norm x = K) : IsSparse x K :=
  h.le

/-- The finite support `{k : n | x k ≠ 0}` of a signal on a finite index type. -/
noncomputable def supportFinset [Fintype n] (x : n → 𝕜) : Finset n := by
  classical exact Finset.univ.filter fun k ↦ x k ≠ 0

theorem supportFinset_def [Fintype n] (x : n → 𝕜) :
    supportFinset x = by classical exact Finset.univ.filter fun k ↦ x k ≠ 0 := by
  rfl

@[simp]
theorem mem_supportFinset_iff [Fintype n] {x : n → 𝕜} {k : n} :
    k ∈ supportFinset x ↔ x k ≠ 0 := by
  classical
  simp [supportFinset_def]

theorem coe_supportFinset [Fintype n] (x : n → 𝕜) :
    (supportFinset x : Set n) = Function.support x := by
  ext k; simp

theorem card_supportFinset_eq_l0Norm [Fintype n] (x : n → 𝕜) :
    (supportFinset x).card = l0Norm x := by
  rw [l0Norm_def, ← coe_supportFinset, Set.ncard_coe_finset]

end Sparsity

section SparsityGroup

variable {n 𝕜 : Type*} [AddGroup 𝕜] [Finite n]

/-- Triangle inequality for `l0Norm`: `l0Norm (x - y) ≤ l0Norm x + l0Norm y`. -/
theorem l0Norm_sub_le (x y : n → 𝕜) : l0Norm (x - y) ≤ l0Norm x + l0Norm y := by
  classical
  let _ := Fintype.ofFinite n
  rw [← card_supportFinset_eq_l0Norm, ← card_supportFinset_eq_l0Norm,
    ← card_supportFinset_eq_l0Norm]
  refine (Finset.card_le_card fun k hk ↦ ?_).trans (Finset.card_union_le _ _)
  rw [mem_supportFinset_iff, Pi.sub_apply, sub_ne_zero] at hk
  rw [Finset.mem_union, mem_supportFinset_iff, mem_supportFinset_iff]
  by_cases hx : x k = 0
  · exact Or.inr fun hy ↦ hk (hx.trans hy.symm)
  · exact Or.inl hx

/-- The difference of two `K`-sparse signals is `(2 * K)`-sparse. -/
theorem isSparse_sub_two_mul {x y : n → 𝕜} {K : ℕ} (hx : IsSparse x K) (hy : IsSparse y K) :
    IsSparse (x - y) (2 * K) := by
  rw [isSparse_iff] at hx hy ⊢
  calc l0Norm (x - y) ≤ l0Norm x + l0Norm y := l0Norm_sub_le x y
    _ ≤ K + K := Nat.add_le_add hx hy
    _ = 2 * K := (Nat.two_mul K).symm

end SparsityGroup

/-! ### Section 2: Column-restricted submatrices and restricted signals -/

section Submatrix

variable {m n 𝕜 : Type*}

/-- The column-restricted submatrix `\mathbf{A}_S` selecting columns in `S : Finset n`. -/
def submatrixCols (A : Matrix m n 𝕜) (S : Finset n) : Matrix m S 𝕜 :=
  A.submatrix id (Subtype.val : S → n)

theorem submatrixCols_def (A : Matrix m n 𝕜) (S : Finset n) :
    submatrixCols A S = A.submatrix id (Subtype.val : S → n) := rfl

@[simp]
theorem submatrixCols_apply (A : Matrix m n 𝕜) (S : Finset n) (i : m) (j : S) :
    submatrixCols A S i j = A i j.1 := rfl

/-- Restriction of a signal `x : n → 𝕜` to a support set `S : Finset n`. -/
def restrictSupport (x : n → 𝕜) (S : Finset n) : S → 𝕜 :=
  fun j ↦ x j.1

theorem restrictSupport_def (x : n → 𝕜) (S : Finset n) :
    restrictSupport x S = fun j : S ↦ x j.1 := rfl

@[simp]
theorem restrictSupport_apply (x : n → 𝕜) (S : Finset n) (j : S) :
    restrictSupport x S j = x j.1 := rfl

/-- When `Function.support x ⊆ (S : Set n)`, multiplying by `submatrixCols A S` agrees with
multiplying `x` by `A`. -/
theorem mulVec_submatrixCols_restrictSupport [Semiring 𝕜] [Fintype n] (A : Matrix m n 𝕜)
    {x : n → 𝕜} {S : Finset n} (hsupp : Function.support x ⊆ (S : Set n)) :
    (submatrixCols A S).mulVec (restrictSupport x S) = A.mulVec x := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, submatrixCols_apply, restrictSupport_apply]
  rw [Finset.sum_coe_sort S (fun j ↦ A i j * x j)]
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
  have hxj : x j = 0 := by
    by_contra hne
    exact hjS (Finset.mem_coe.mp (hsupp hne))
  simp [hxj]

end Submatrix

/-! ### Section 3: Energy normalization and coherence indices -/

section Coherence

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- A measurement matrix `A : Matrix m n 𝕜` is energy-normalized if every column has unit
Euclidean norm `\|\mathbf{a}_k\|_2 = 1`. -/
def IsEnergyNormalized (A : Matrix m n 𝕜) : Prop :=
  ∀ k : n, ‖A.frameCol k‖ = 1

theorem isEnergyNormalized_def (A : Matrix m n 𝕜) :
    IsEnergyNormalized A = ∀ k : n, ‖A.frameCol k‖ = 1 := rfl

@[simp]
theorem isEnergyNormalized_iff {A : Matrix m n 𝕜} :
    IsEnergyNormalized A ↔ ∀ k : n, ‖A.frameCol k‖ = 1 := Iff.rfl

/-- For an energy-normalized matrix, every diagonal entry of `Aᴴ * A` equals `1`. -/
theorem conjTranspose_mul_self_diag_of_isEnergyNormalized {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) (k : n) : (Aᴴ * A) k k = 1 := by
  rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, hA k]
  simp

/-- For an energy-normalized matrix, `‖(Aᴴ * A) i j‖ = ‖⟪A.frameCol i, A.frameCol j⟫_𝕜‖`. -/
theorem norm_conjTranspose_mul_self_of_isEnergyNormalized {A : Matrix m n 𝕜}
    (_ : IsEnergyNormalized A) (i j : n) :
    ‖(Aᴴ * A) i j‖ = ‖⟪A.frameCol i, A.frameCol j⟫_𝕜‖ := by
  rw [← Matrix.inner_frameCol_eq_conjTranspose_mul]

/-- The normalized pairwise coherence magnitude
`|\mu_{ij}| = |\langle \mathbf{a}_i, \mathbf{a}_j \rangle|` divided by
`\|\mathbf{a}_i\|_2 \|\mathbf{a}_j\|_2`. -/
noncomputable def normPairCoherence (A : Matrix m n 𝕜) (i j : n) : ℝ :=
  ‖⟪A.frameCol i, A.frameCol j⟫_𝕜‖ / (‖A.frameCol i‖ * ‖A.frameCol j‖)

theorem normPairCoherence_def (A : Matrix m n 𝕜) (i j : n) :
    normPairCoherence A i j =
      ‖⟪A.frameCol i, A.frameCol j⟫_𝕜‖ / (‖A.frameCol i‖ * ‖A.frameCol j‖) := rfl

theorem normPairCoherence_symm (A : Matrix m n 𝕜) (i j : n) :
    normPairCoherence A i j = normPairCoherence A j i := by
  rw [normPairCoherence_def, normPairCoherence_def, ← inner_conj_symm, RCLike.norm_conj, mul_comm]

theorem normPairCoherence_nonneg (A : Matrix m n 𝕜) (i j : n) :
    0 ≤ normPairCoherence A i j := by
  unfold normPairCoherence; positivity

theorem normPairCoherence_le_one (A : Matrix m n 𝕜) (i j : n) :
    normPairCoherence A i j ≤ 1 := by
  unfold normPairCoherence
  by_cases h : ‖A.frameCol i‖ * ‖A.frameCol j‖ = 0
  · rw [h, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    exact norm_inner_le_norm (A.frameCol i) (A.frameCol j)

theorem normPairCoherence_eq_norm_inner_of_isEnergyNormalized {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) (i j : n) :
    normPairCoherence A i j = ‖⟪A.frameCol i, A.frameCol j⟫_𝕜‖ := by
  simp [normPairCoherence_def, hA i, hA j]

theorem normPairCoherence_eq_norm_gram_of_isEnergyNormalized {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) (i j : n) :
    normPairCoherence A i j = ‖(Aᴴ * A) i j‖ := by
  rw [normPairCoherence_eq_norm_inner_of_isEnergyNormalized hA,
    Matrix.inner_frameCol_eq_conjTranspose_mul]

/-- The coherence index `\mu = \max_{i \ne j} |\mu_{ij}|` of a matrix `A : Matrix m n 𝕜`. -/
noncomputable def colCoherence (A : Matrix m n 𝕜) : ℝ :=
  sSup (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧ c = normPairCoherence A i j})

theorem colCoherence_def (A : Matrix m n 𝕜) :
    colCoherence A =
      sSup (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧ c = normPairCoherence A i j}) := rfl

private lemma bddAbove_colCoherence_set (A : Matrix m n 𝕜) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧ c = normPairCoherence A i j}) :=
  ⟨1, by rintro c (rfl | ⟨i, j, -, rfl⟩); exacts [zero_le_one, normPairCoherence_le_one A i j]⟩

theorem colCoherence_nonneg (A : Matrix m n 𝕜) : 0 ≤ colCoherence A :=
  le_csSup (bddAbove_colCoherence_set A) (Set.mem_insert 0 _)

theorem colCoherence_le_iff (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    colCoherence A ≤ C ↔ ∀ i j : n, i ≠ j → normPairCoherence A i j ≤ C :=
  ⟨fun h i j hij ↦ (le_csSup (bddAbove_colCoherence_set A)
      (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)).trans h,
   fun h ↦ csSup_le (Set.insert_nonempty 0 _) <| by
     rintro c (rfl | ⟨i, j, hij, rfl⟩); exacts [hC, h i j hij]⟩

theorem colCoherence_le_one (A : Matrix m n 𝕜) : colCoherence A ≤ 1 :=
  (colCoherence_le_iff A zero_le_one).mpr fun i j _ ↦ normPairCoherence_le_one A i j

theorem normPairCoherence_le_colCoherence (A : Matrix m n 𝕜) {i j : n} (hij : i ≠ j) :
    normPairCoherence A i j ≤ colCoherence A :=
  le_csSup (bddAbove_colCoherence_set A) (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)

/-- Over `ℝ`, `colCoherence A` agrees with `Matrix.mutualCoherence A`. -/
theorem colCoherence_eq_mutualCoherence (A : Matrix m n ℝ) :
    colCoherence A = A.mutualCoherence := by
  have hset : {c : ℝ | ∃ i j : n, i ≠ j ∧ c = normPairCoherence A i j} =
      {c : ℝ | ∃ i j : n, i ≠ j ∧
        c = |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| /
          (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖)} := by
    ext c
    have hcol (k : n) : A.frameCol k = A.colEuclidean k := rfl
    simp only [Set.mem_ofPred_eq, normPairCoherence_def, hcol, Real.norm_eq_abs]
  rw [colCoherence_def, Matrix.mutualCoherence_def, hset]

end Coherence

/-! ### Section 4: Row-sorted off-diagonal magnitudes and top-`p` averages -/

section SortedAverages

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Nonincreasingly sorted list `s(i, ·)` of off-diagonal normalized inner-product magnitudes
`{normPairCoherence A i j | j ≠ i}` in row `i` of `Aᴴ * A`. -/
noncomputable def sortedRowOffDiagCoherence [DecidableEq n] (A : Matrix m n 𝕜) (i : n) : List ℝ :=
  ((Finset.univ.erase i).val.map (fun j ↦ normPairCoherence A i j)).sort (· ≥ ·)

theorem sortedRowOffDiagCoherence_def [DecidableEq n] (A : Matrix m n 𝕜) (i : n) :
    sortedRowOffDiagCoherence A i =
      ((Finset.univ.erase i).val.map (fun j ↦ normPairCoherence A i j)).sort (· ≥ ·) := rfl

theorem sortedRowOffDiagCoherence_length [DecidableEq n] (A : Matrix m n 𝕜) (i : n) :
    (sortedRowOffDiagCoherence A i).length = Fintype.card n - 1 := by
  simp [sortedRowOffDiagCoherence_def]

theorem sortedRowOffDiagCoherence_pairwise [DecidableEq n] (A : Matrix m n 𝕜) (i : n) :
    (sortedRowOffDiagCoherence A i).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem sortedRowOffDiagCoherence_perm [DecidableEq n] (A : Matrix m n 𝕜) (i : n) :
    (sortedRowOffDiagCoherence A i : Multiset ℝ) =
      (Finset.univ.erase i).val.map (fun j ↦ normPairCoherence A i j) :=
  Multiset.sort_eq _ _

theorem sortedRowOffDiagCoherence_nonneg [DecidableEq n] (A : Matrix m n 𝕜) (i : n) :
    ∀ x ∈ sortedRowOffDiagCoherence A i, 0 ≤ x := by
  intro x hx
  have hmem : x ∈ (sortedRowOffDiagCoherence A i : Multiset ℝ) := hx
  rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
  obtain ⟨j, -, rfl⟩ := hmem
  exact normPairCoherence_nonneg A i j

private lemma take_sum_nonneg :
    ∀ {l : List ℝ}, (∀ a ∈ l, 0 ≤ a) → ∀ p : ℕ, 0 ≤ (l.take p).sum
  | [], _, _ => by simp
  | x :: xs, hnonneg, p => by
    cases p with
    | zero => simp
    | succ q =>
      simp only [List.take_succ_cons, List.sum_cons]
      have hx : 0 ≤ x := hnonneg x (by simp)
      have hxs : 0 ≤ (xs.take q).sum :=
        take_sum_nonneg (fun a ha ↦ hnonneg a (List.mem_cons_of_mem x ha)) q
      linarith

/-- For any nonincreasing nonnegative list `l : List ℝ` and any sublist `s` of `l` with
`s.length ≤ p`, `s.sum ≤ (l.take p).sum`. -/
private lemma sublist_sum_le_take_sum :
    ∀ {l s : List ℝ}, l.Pairwise (· ≥ ·) → (∀ a ∈ l, 0 ≤ a) → s.Sublist l →
      ∀ p : ℕ, s.length ≤ p → s.sum ≤ (l.take p).sum
  | [], [], _, _, _, _, _ => by simp
  | x :: xs, [], _, hnonneg, _, p, _ => by
    simpa using take_sum_nonneg hnonneg p
  | x :: xs, y :: ys, hpair, hnonneg, hsub, p, hlen => by
    cases p with
    | zero => simp at hlen
    | succ q =>
      rw [List.pairwise_cons] at hpair
      have hnonneg_xs : ∀ a ∈ xs, 0 ≤ a := fun a ha ↦ hnonneg a (List.mem_cons_of_mem x ha)
      cases hsub with
      | cons _ hsub' =>
        have hy_le : y ≤ x := hpair.1 y (hsub'.mem (by simp))
        have hsub_ys : ys.Sublist xs := List.Sublist.trans (List.sublist_cons_self y ys) hsub'
        have hrec := sublist_sum_le_take_sum hpair.2 hnonneg_xs hsub_ys q
          (by simp only [List.length_cons] at hlen; omega)
        simp only [List.sum_cons, List.take_succ_cons]
        linarith
      | cons_cons _ hsub' =>
        have hrec := sublist_sum_le_take_sum hpair.2 hnonneg_xs hsub' q
          (by simp only [List.length_cons] at hlen; omega)
        simp only [List.sum_cons, List.take_succ_cons]
        linarith

/-- If a multiset `M` is a sub-multiset of `(l : Multiset ℝ)` where `l.Pairwise (· ≥ ·)` and
`0 ≤ a` for all `a ∈ l`, and `Multiset.card M ≤ p`, then `M.sum ≤ (l.take p).sum`. -/
theorem multiset_sum_le_take_sum_of_le {l : List ℝ} (hpair : l.Pairwise (· ≥ ·))
    (hnonneg : ∀ a ∈ l, 0 ≤ a) {M : Multiset ℝ} (hM : M ≤ (l : Multiset ℝ))
    {p : ℕ} (hcard : Multiset.card M ≤ p) :
    M.sum ≤ (l.take p).sum := by
  let s : List ℝ := M.sort (· ≥ ·)
  have hsM : (s : Multiset ℝ) = M := Multiset.sort_eq M (· ≥ ·)
  have hle : (s : Multiset ℝ) ≤ (l : Multiset ℝ) := hsM.symm ▸ hM
  obtain ⟨s', hperm, hsub⟩ := Multiset.coe_le.mp hle
  rw [← hsM, ← Multiset.coe_eq_coe.mpr hperm, Multiset.sum_coe]
  refine sublist_sum_le_take_sum hpair hnonneg hsub p ?_
  rwa [hperm.length_eq, ← Multiset.coe_card, hsM]

/-- For any subset `T ⊆ Finset.univ.erase i` with `T.card ≤ p`, the sum of `normPairCoherence A i j`
over `j ∈ T` is bounded above by the sum of the `p` largest off-diagonal entries in row `i`. -/
theorem sum_le_sum_take_sortedRowOffDiagCoherence [DecidableEq n] (A : Matrix m n 𝕜) (i : n)
    {T : Finset n} (hT : T ⊆ Finset.univ.erase i) {p : ℕ} (hp : T.card ≤ p) :
    ∑ j ∈ T, normPairCoherence A i j ≤ ((sortedRowOffDiagCoherence A i).take p).sum := by
  have hle : T.val.map (fun j ↦ normPairCoherence A i j) ≤
      (sortedRowOffDiagCoherence A i : Multiset ℝ) := by
    rw [sortedRowOffDiagCoherence_perm]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr hT)
  have hsum : (∑ j ∈ T, normPairCoherence A i j) =
      (T.val.map (fun j ↦ normPairCoherence A i j)).sum := rfl
  rw [hsum]
  exact multiset_sum_le_take_sum_of_le (sortedRowOffDiagCoherence_pairwise A i)
    (sortedRowOffDiagCoherence_nonneg A i) hle (by simpa using hp)

/-- The row-wise top-`p` off-diagonal coherence average `\beta_{\mathbf{A}}(p)`
(Eq. (15)): for `p ≥ 1`, the maximum over rows `i : n` of the mean of the `p`
largest off-diagonal normalized inner-product magnitudes in row `i`. -/
noncomputable def rowTopAvgCoherence [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) : ℝ :=
  if p = 0 then 0
  else sSup (insert (0 : ℝ) {c : ℝ | ∃ i : n,
    c = ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ)})

theorem rowTopAvgCoherence_def [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    rowTopAvgCoherence A p =
      if p = 0 then 0
      else sSup (insert (0 : ℝ) {c : ℝ | ∃ i : n,
        c = ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ)}) := rfl

@[simp]
theorem rowTopAvgCoherence_zero [DecidableEq n] (A : Matrix m n 𝕜) :
    rowTopAvgCoherence A 0 = 0 := by
  simp [rowTopAvgCoherence_def]

/-- Nonincreasingly sorted list of all off-diagonal normalized inner-product magnitudes
`{normPairCoherence A i j | i ≠ j}` across `\mathbf{A}^H\mathbf{A} - \mathbf{I}`. -/
noncomputable def sortedGlobalOffDiagCoherence (A : Matrix m n 𝕜) : List ℝ :=
  ((Finset.univ.offDiag).val.map (fun q : n × n ↦ normPairCoherence A q.1 q.2)).sort (· ≥ ·)

theorem sortedGlobalOffDiagCoherence_def (A : Matrix m n 𝕜) :
    sortedGlobalOffDiagCoherence A =
      ((Finset.univ.offDiag).val.map (fun q : n × n ↦ normPairCoherence A q.1 q.2)).sort (· ≥ ·) :=
  rfl

theorem sortedGlobalOffDiagCoherence_pairwise (A : Matrix m n 𝕜) :
    (sortedGlobalOffDiagCoherence A).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem sortedGlobalOffDiagCoherence_perm (A : Matrix m n 𝕜) :
    (sortedGlobalOffDiagCoherence A : Multiset ℝ) =
      (Finset.univ.offDiag).val.map (fun q : n × n ↦ normPairCoherence A q.1 q.2) :=
  Multiset.sort_eq _ _

theorem sortedGlobalOffDiagCoherence_nonneg (A : Matrix m n 𝕜) :
    ∀ x ∈ sortedGlobalOffDiagCoherence A, 0 ≤ x := by
  intro x hx
  have hmem : x ∈ (sortedGlobalOffDiagCoherence A : Multiset ℝ) := hx
  rw [sortedGlobalOffDiagCoherence_perm, Multiset.mem_map] at hmem
  obtain ⟨q, -, rfl⟩ := hmem
  exact normPairCoherence_nonneg A q.1 q.2

/-- The global top-`p` off-diagonal coherence average `\alpha_{\mathbf{A}}(p)` (Eq. (17)):
the mean of the `p` largest off-diagonal normalized inner-product magnitudes across the entire
matrix `\mathbf{A}^H\mathbf{A} - \mathbf{I}`. -/
noncomputable def globalTopAvgCoherence (A : Matrix m n 𝕜) (p : ℕ) : ℝ :=
  if p = 0 then 0
  else ((sortedGlobalOffDiagCoherence A).take p).sum / (p : ℝ)

theorem globalTopAvgCoherence_def (A : Matrix m n 𝕜) (p : ℕ) :
    globalTopAvgCoherence A p =
      if p = 0 then 0
      else ((sortedGlobalOffDiagCoherence A).take p).sum / (p : ℝ) := rfl

@[simp]
theorem globalTopAvgCoherence_zero (A : Matrix m n 𝕜) : globalTopAvgCoherence A 0 = 0 := by
  simp [globalTopAvgCoherence_def]

/-- The second-row top-`p` off-diagonal coherence average `\gamma_{\mathbf{A}}(p)`
(Eq. (18)): for `p ≥ 1`, the maximum over distinct row pairs `i₁ ≠ i₂` of the minimum
of their row top-`p` averages. -/
noncomputable def secondRowTopAvgCoherence [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) : ℝ :=
  if p = 0 then 0
  else sSup (insert (0 : ℝ) {c : ℝ | ∃ i₁ i₂ : n, i₁ ≠ i₂ ∧
    c = min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
            (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ))})

theorem secondRowTopAvgCoherence_def [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    secondRowTopAvgCoherence A p =
      if p = 0 then 0
      else sSup (insert (0 : ℝ) {c : ℝ | ∃ i₁ i₂ : n, i₁ ≠ i₂ ∧
        c = min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
                (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ))}) := rfl

@[simp]
theorem secondRowTopAvgCoherence_zero [DecidableEq n] (A : Matrix m n 𝕜) :
    secondRowTopAvgCoherence A 0 = 0 := by
  simp [secondRowTopAvgCoherence_def]

end SortedAverages

end Papers.arxiv_2105_13198
