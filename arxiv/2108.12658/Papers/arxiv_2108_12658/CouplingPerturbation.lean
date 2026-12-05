module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Cole, Steve Kirkland, "Clusters in
   Markov chains via singular vectors of Laplacian matrices", arXiv:2108.12658 (arXiv:2108.12658v1),
   https://arxiv.org/abs/2108.12658, DOI: https://doi.org/10.1016/j.laa.2022.11.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2108_12658.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Papers.arxiv_2108_12658.SpectralBounds

/-!
# Diagonally Dominant Coupling Matrix Implies Nearly Decoupled

Formalizes Section 2.5 (*"Diagonally dominant coupling matrix implies nearly decoupled"*, lines
622–762) of Sam Cole and Steve Kirkland, *"Clusters in
Markov chains via singular vectors of Laplacian matrices"* (`arXiv:2108.12658v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Block-Diagonal Projection and Direct-Sum Equivalence**: `diagBlockMatrix`, permutation
   equivalence `fiberSigmaEquiv` identifying `diagBlockMatrix π T` with `Matrix.blockDiagonal'`
   of the principal submatrices `T_{kk}`, and preservation of diagonal coupling entries.
2. **Substochastic Decomposition**: off-diagonal coupling row-sum
   identity, per-block quadratic off-diagonal bound
   `min (δ n_k) (δ² n_k²)`, and Frobenius / `ℓ∞` perturbation bounds on `T - diagBlockMatrix π T`.
3. **Stochastic Direct-Sum Decomposition**: blockwise
   dangling-node-fix direct sum `dnfBlockDirectSum`, row-stochasticity and complete decoupling,
   exact per-block `ℓ∞` error `2 (1 - r_k)` bounded by `2 min (1 - r_k) (δ n_k)`, Frobenius
   orthogonality and bounds (`\label{eq:dnfub}` and `\label{thm:directsum_stochastic}`), and a
   `3 × 3` counterexample to the intermediate proof inequality at L698.
4. **Nearly Decoupled Consequences and `O(n^{-3/2})` Scaling**:
   `IsNearlyDecoupled` in both `Matrix.maxRowL1Norm` and Frobenius norm, absence of zero rows in
   `T_{kk}` when `δ < 1 / n_k`, and the resulting `2 δ n^{3/2}` bound on the `m` smallest
   Laplacian singular values of `1 - T`.

## Main declarations

- `diagBlockMatrix`, `fiberSigmaEquiv`, `reindex_blockDiagonal'_submatrix_eq_diagBlockMatrix`
- `sum_offDiag_couplingEntry_ones_eq`, `offDiag_block_sum_sq_le`,
  `sub_stochastic_decomp_of_coupling_diag`
- `dnfBlockDirectSum`, `dnfBlockDirectSum_mem_rowStochastic`,
  `isCompletelyDecoupled_dnfBlockDirectSum`, `maxRowL1Norm_block_sub_dnfBlockDirectSum`,
  `frobenius_sub_dnfBlockDirectSum_le_two_mul_min`, `directsum_stochastic_decomp_of_coupling_diag`,
  `dnfBlock_frobenius_gt_offDiag_witness_fin_three`
- `isNearlyDecoupled_of_coupling_diag`, `no_zero_row_of_small_delta`,
  `no_zero_row_submatrix_of_coupling_diag`, `laplacian_singularValues_le_of_coupling_diag`

## Source correspondence

- `paper.tex` (`arXiv:2108.12658v1`), Section 2.5 (L622–762):
  - L637–644: `diagBlockMatrix`, `couplingEntry_diagBlockMatrix_diag`,
    `sum_offDiag_couplingEntry_ones_eq`.
  - Lemma `\label{lemma:sub-stochastic}` (L628–658): `offDiag_block_sum_sq_le`,
    `sub_stochastic_decomp_of_coupling_diag`.
  - Theorem `\label{thm:directsum_stochastic}` (L670–724) & `\label{eq:dnfub}` (L701):
    `dnfBlockDirectSum`, `maxRowL1Norm_block_sub_dnfBlockDirectSum`,
    `frobenius_sub_dnfBlockDirectSum_le_two_mul_min`,
    `directsum_stochastic_decomp_of_coupling_diag`, `isNearlyDecoupled_of_coupling_diag`.
  - Remark `\label{rmk:n^-3/2}` (L756–760): `no_zero_row_of_small_delta`,
    `no_zero_row_submatrix_of_coupling_diag`, `laplacian_singularValues_le_of_coupling_diag`.

## Formalization Notes

- **Section 2.5 (`arXiv:2108.12658v1`, L698)**: The proof of Theorem
  `\label{thm:directsum_stochastic}` invokes Proposition `\label{prop:dang}` to claim
  `‖(T₁₁ ⊕ ⋯ ⊕ T_{mm}) - B‖_F ≤ ‖T - (T₁₁ ⊕ ⋯ ⊕ T_{mm})‖_F` for `B = dnf(T₁₁) ⊕ ⋯ ⊕ dnf(T_{mm})`.
  Proposition `\label{prop:dang}` applies to the global `n × n` dangling node fix rather than the
  blockwise direct sum, and `dnfBlock_frobenius_gt_offDiag_witness_fin_three` exhibits a `3 × 3`
  row-stochastic matrix satisfying all hypotheses of Theorem `\label{thm:directsum_stochastic}` for
  which `‖T - diagBlockMatrix π T‖_F < ‖diagBlockMatrix π T - dnfBlockDirectSum π T‖_F`. Bounding
  each diagonal block directly via `∑_{i ∈ S_k} (1 - sᵢ)² ≤ (δ n_k)²` establishes both
  `\label{eq:dnfub}` (L701) and Theorem `\label{thm:directsum_stochastic}` unconditionally.
-/

public section

namespace Papers.arxiv_2108_12658

open scoped Matrix InnerProductSpace

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) : ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-! ### 1. Diagonal-Block Projection and Direct-Sum Equivalence -/

section DiagBlockProjection

/-- Block-diagonal projection of a matrix `T` along a partition `π : ι → κ`, retaining entries
`T i j` with `π i = π j` and setting off-block entries to `0`. -/
def diagBlockMatrix {ι κ : Type*} [DecidableEq κ] (π : ι → κ)
    (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if π i = π j then T i j else 0

/-- Definitional unfolding of `diagBlockMatrix`. -/
theorem diagBlockMatrix_def {ι κ : Type*} [DecidableEq κ] (π : ι → κ) (T : Matrix ι ι ℝ) :
    diagBlockMatrix π T = Matrix.of fun i j ↦ if π i = π j then T i j else 0 := by rfl

@[simp, grind =]
theorem diagBlockMatrix_apply {ι κ : Type*} [DecidableEq κ] (π : ι → κ) (T : Matrix ι ι ℝ)
    (i j : ι) :
    diagBlockMatrix π T i j = if π i = π j then T i j else 0 := by rfl

/-- Within the same block (`π i = π j`), `diagBlockMatrix π T` agrees with `T`. -/
theorem diagBlockMatrix_apply_of_eq {ι κ : Type*} [DecidableEq κ] (π : ι → κ) (T : Matrix ι ι ℝ)
    {i j : ι} (h : π i = π j) : diagBlockMatrix π T i j = T i j := by simp [h]

/-- Across distinct blocks (`π i ≠ π j`), `diagBlockMatrix π T` vanishes. -/
theorem diagBlockMatrix_apply_of_ne {ι κ : Type*} [DecidableEq κ] (π : ι → κ) (T : Matrix ι ι ℝ)
    {i j : ι} (h : π i ≠ π j) : diagBlockMatrix π T i j = 0 := by simp [h]

/-- For every block index `k : κ`, the `k`-th principal submatrix of `diagBlockMatrix π T` equals
the `k`-th principal submatrix of `T`. -/
@[simp]
theorem diagBlockMatrix_submatrix_eq {ι κ : Type*} [DecidableEq κ] (π : ι → κ) (T : Matrix ι ι ℝ)
    (k : κ) :
    (diagBlockMatrix π T).submatrix (fun x : {i : ι // π i = k} ↦ x.1)
      (fun x : {i : ι // π i = k} ↦ x.1) =
    T.submatrix (fun x : {i : ι // π i = k} ↦ x.1) (fun x : {i : ι // π i = k} ↦ x.1) := by
  ext x y; simp [x.2, y.2]

/-- Canonical equivalence between the sigma type of fibers of `π : ι → κ` and `ι`. -/
def fiberSigmaEquiv {ι κ : Type*} (π : ι → κ) : (Σ k : κ, {i : ι // π i = k}) ≃ ι where
  toFun u := u.2.1
  invFun i := ⟨π i, ⟨i, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl
  right_inv _ := rfl

@[simp]
theorem fiberSigmaEquiv_apply {ι κ : Type*} (π : ι → κ) (u : Σ k : κ, {i : ι // π i = k}) :
    fiberSigmaEquiv π u = u.2.1 := by rfl

@[simp]
theorem fiberSigmaEquiv_symm_apply {ι κ : Type*} (π : ι → κ) (i : ι) :
    (fiberSigmaEquiv π).symm i = ⟨π i, ⟨i, rfl⟩⟩ := by rfl

private lemma eq_rec_subtype_val {ι κ : Type*} {π : ι → κ} {k₁ k₂ : κ} (h : k₁ = k₂)
    (x : {i : ι // π i = k₁}) : (h ▸ x : {i : ι // π i = k₂}).1 = x.1 := by
  subst h; rfl

private lemma blockDiagonal'_fiber_apply {ι κ : Type*} [DecidableEq κ] (π : ι → κ)
    (B : ∀ k : κ, Matrix {i : ι // π i = k} {i : ι // π i = k} ℝ)
    (a b : Σ k : κ, {i : ι // π i = k}) :
    Matrix.blockDiagonal' B a b =
      if h : a.1 = b.1 then B a.1 a.2 (h.symm ▸ b.2) else 0 := by
  rcases a with ⟨k₁, x₁⟩
  rcases b with ⟨k₂, x₂⟩
  by_cases h : k₁ = k₂
  · subst h; simp
  · simp [Matrix.blockDiagonal'_apply, h]

/-- `diagBlockMatrix π T` is permutation-similar via `fiberSigmaEquiv π` to the direct sum
`Matrix.blockDiagonal'` of the principal submatrices of `T`. -/
theorem reindex_blockDiagonal'_submatrix_eq_diagBlockMatrix {ι κ : Type*} [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) :
    (Matrix.blockDiagonal' fun k : κ ↦
      T.submatrix (fun x : {i : ι // π i = k} ↦ x.1) (fun x : {i : ι // π i = k} ↦ x.1)).reindex
      (fiberSigmaEquiv π) (fiberSigmaEquiv π) = diagBlockMatrix π T := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fiberSigmaEquiv_symm_apply,
    blockDiagonal'_fiber_apply, diagBlockMatrix_apply]
  split_ifs with h
  · exact eq_rec_subtype_val h.symm ⟨j, rfl⟩ ▸ rfl
  · rfl

/-- Diagonal coupling entries of `diagBlockMatrix π T` coincide with those of `T`. -/
theorem couplingEntry_diagBlockMatrix_diag {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (u : ι → ℝ) (T : Matrix ι ι ℝ) (k : κ) :
    couplingEntry π u (diagBlockMatrix π T) k k = couplingEntry π u T k k := by
  simp only [couplingEntry_apply]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  simp [(Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp hs).2]

end DiagBlockProjection

/-! ### 2. Substochastic Block Decomposition -/

section SubstochasticDecomp

private lemma sum_card_fibers_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) :
    (∑ k : κ, (Fintype.card {i : ι // π i = k} : ℝ)) = Fintype.card ι := by
  have hnat : (∑ k : κ, Fintype.card {i : ι // π i = k}) = Fintype.card ι := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (fiberSigmaEquiv π)
  exact_mod_cast hnat

private lemma sum_card_fibers_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) :
    (∑ k : κ, (Fintype.card {i : ι // π i = k} : ℝ) ^ 2) ≤ (Fintype.card ι : ℝ) ^ 2 := by
  calc
    ∑ k : κ, (Fintype.card {i : ι // π i = k} : ℝ) ^ 2
        ≤ (∑ k : κ, (Fintype.card {i : ι // π i = k} : ℝ)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
    _ = (Fintype.card ι : ℝ) ^ 2 := by rw [sum_card_fibers_eq π]

private lemma sum_filter_eq_sum_subtype {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (k : κ) (f : ι → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ π i = k), f i) = ∑ x : {i : ι // π i = k}, f x.1 :=
  Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f

private lemma card_filter_eq_card_subtype {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (k : κ) :
    (Finset.univ.filter (fun i : ι ↦ π i = k)).card = Fintype.card {i : ι // π i = k} :=
  (Fintype.card_subtype (fun i : ι ↦ π i = k)).symm

private lemma sum_filter_eq_add_sum_filter_ne {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (k : κ) (f : ι → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ π j = k), f j) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), f j) = ∑ j : ι, f j := by
  rw [show Finset.univ.filter (fun j : ι ↦ π j ≠ k) =
    Finset.univ.filter (fun j : ι ↦ ¬ π j = k) from Finset.filter_congr fun _ _ ↦ Iff.rfl]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ π j = k) f

/-- Any principal fiber submatrix of a row-substochastic matrix is row-substochastic. -/
theorem submatrix_isRowSubstochastic {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {T : Matrix ι ι ℝ} (hT : T.IsRowSubstochastic) (π : ι → κ) (k : κ) :
    (T.submatrix (fun x : {i : ι // π i = k} ↦ x.1)
      (fun x : {i : ι // π i = k} ↦ x.1)).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨fun x y ↦ hT.nonneg x.1 y.1, fun x ↦ ?_⟩
  simp only [Matrix.submatrix_apply]
  rw [← sum_filter_eq_sum_subtype π k (fun j ↦ T x.1 j)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j _ _ ↦ hT.nonneg x.1 j).trans (hT.rowSum_le_one x.1)

/-- `diagBlockMatrix π T` is row-substochastic whenever `T` is row-substochastic. -/
theorem diagBlockMatrix_isRowSubstochastic {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {T : Matrix ι ι ℝ} (hT : T.IsRowSubstochastic) (π : ι → κ) :
    (diagBlockMatrix π T).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [diagBlockMatrix_apply]; split_ifs; exacts [hT.nonneg i j, le_rfl]
  · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hT.rowSum_le_one i)
    simp only [diagBlockMatrix_apply]; split_ifs; exacts [le_rfl, hT.nonneg i j]

/-- The `(k, k)` coupling entry with respect to the all-ones vector equals the average row sum of
the `k`-th principal block `T_{kk}`. -/
theorem couplingEntry_ones_diag_eq_avg_rowSum {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) (k : κ) :
    couplingEntry π (fun _ ↦ 1) T k k =
      (∑ x : {i : ι // π i = k}, ∑ y : {i : ι // π i = k}, T x.1 y.1) /
        (Fintype.card {i : ι // π i = k} : ℝ) := by
  simp only [couplingEntry_apply, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_eq_card_subtype]
  congr 1
  rw [sum_filter_eq_sum_subtype]
  exact Finset.sum_congr rfl fun x _ ↦ sum_filter_eq_sum_subtype π k (fun j ↦ T x.1 j)

/-- Off-diagonal coupling row-sum identity: for a row-stochastic matrix `T` and any nonempty block
`k : κ`, the sum of off-diagonal coupling entries `∑_{l ≠ k} ω_1(T; k, l)` equals both the
normalized inter-block transition sum `(∑_{i ∈ S_k} ∑_{j ∉ S_k} T i j) / n_k` and
`1 - ω_1(T; k, k)`. -/
theorem sum_offDiag_couplingEntry_ones_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {π : ι → κ} {T : Matrix ι ι ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ ι) {k : κ} (hk : ∃ i, π i = k) :
    let S_k := Finset.univ.filter (fun i : ι ↦ π i = k)
    let S_compl := Finset.univ.filter (fun j : ι ↦ π j ≠ k)
    let n_k : ℝ := Fintype.card {i : ι // π i = k}
    (∑ l ∈ Finset.univ.erase k, couplingEntry π (fun _ ↦ 1) T k l =
      (∑ i ∈ S_k, ∑ j ∈ S_compl, T i j) / n_k) ∧
    ((∑ i ∈ S_k, ∑ j ∈ S_compl, T i j) / n_k =
      1 - couplingEntry π (fun _ ↦ 1) T k k) := by
  intro S_k S_compl n_k
  obtain ⟨i₀, hi₀⟩ := hk
  have hne : S_k.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hn_pos : 0 < n_k := by
    have hcard : 0 < Fintype.card {i : ι // π i = k} := by
      rw [← card_filter_eq_card_subtype]; exact hne.card_pos
    exact Nat.cast_pos.mpr hcard
  have hsplit : ∀ i : ι, (∑ j ∈ S_k, T i j) + (∑ j ∈ S_compl, T i j) = 1 := fun i ↦ by
    rw [sum_filter_eq_add_sum_filter_ne π k, Matrix.sum_row_of_mem_rowStochastic hT i]
  have hpart : ∀ i : ι,
      ∑ l ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.filter (fun j ↦ π j = l), T i j =
        ∑ j ∈ S_compl, T i j := fun i ↦ by
    have hall : (∑ j ∈ S_k, T i j) +
        ∑ l ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.filter (fun j ↦ π j = l), T i j = 1 := by
      rw [Finset.add_sum_erase Finset.univ
        (fun l ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ π j = l), T i j) (Finset.mem_univ k),
        Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (π j)),
        Matrix.sum_row_of_mem_rowStochastic hT i]
    linarith [hsplit i]
  constructor
  · simp only [couplingEntry_apply, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_eq_card_subtype, ← Finset.sum_div]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ hpart i
  · simp only [couplingEntry_apply, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_eq_card_subtype]
    rw [div_eq_iff hn_pos.ne', sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    have htot : (∑ i ∈ S_k, ∑ j ∈ S_k, T i j) + (∑ i ∈ S_k, ∑ j ∈ S_compl, T i j) = n_k := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hsplit i]
      simp [S_k, n_k, card_filter_eq_card_subtype]
    linarith

private lemma offDiag_block_sum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {π : ι → κ} {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} {k : κ} (hcouple : 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ π i = k),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T i j ≤
        δ * (Fintype.card {i : ι // π i = k} : ℝ) := by
  let S_k := Finset.univ.filter (fun i : ι ↦ π i = k)
  let S_compl := Finset.univ.filter (fun j : ι ↦ π j ≠ k)
  by_cases hk : S_k.Nonempty
  · have hcard_pos : (0 : ℝ) < Fintype.card {i : ι // π i = k} := by
      rw [← card_filter_eq_card_subtype]; exact Nat.cast_pos.mpr hk.card_pos
    have h1 : ∀ i : ι, (∑ j ∈ S_k, T i j) + (∑ j ∈ S_compl, T i j) = 1 := fun i ↦ by
      rw [sum_filter_eq_add_sum_filter_ne π k, Matrix.sum_row_of_mem_rowStochastic hT i]
    have hsplit : (∑ i ∈ S_k, ∑ j ∈ S_k, T i j) + (∑ i ∈ S_k, ∑ j ∈ S_compl, T i j) =
        (Fintype.card {i : ι // π i = k} : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ h1 i]
      simp [S_k, card_filter_eq_card_subtype]
    have hdiag_lb : (1 - δ) * (Fintype.card {i : ι // π i = k} : ℝ) ≤
        ∑ i ∈ S_k, ∑ j ∈ S_k, T i j := by
      simp only [couplingEntry_apply, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_eq_card_subtype] at hcouple
      exact (le_div_iff₀ hcard_pos).mp hcouple
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hk
    have hcard0 : Fintype.card {i : ι // π i = k} = 0 := by
      rw [← card_filter_eq_card_subtype]; exact Finset.card_eq_zero.mpr hk
    simp [S_k, hk, hcard0]

/-- Per-block quadratic off-diagonal bound: for a row-stochastic matrix `T` and
`1 - δ ≤ couplingEntry π 1 T k k`, the sum of squared off-block entries in block row `k` satisfies
`∑_{i ∈ S_k} ∑_{j ∉ S_k} T i j ^ 2 ≤ min (δ n_k) (δ ^ 2 n_k ^ 2)`. -/
theorem offDiag_block_sum_sq_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {π : ι → κ} {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} {k : κ} (hcouple : 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ π i = k),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T i j ^ 2 ≤
        min (δ * (Fintype.card {i : ι // π i = k} : ℝ))
          (δ ^ 2 * (Fintype.card {i : ι // π i = k} : ℝ) ^ 2) := by
  let S_k := Finset.univ.filter (fun i : ι ↦ π i = k)
  let S_compl := Finset.univ.filter (fun j : ι ↦ π j ≠ k)
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  have hlin := offDiag_block_sum_le hT hcouple
  refine le_min ?_ ?_
  · refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans hlin
    nlinarith [hsub.nonneg i j, hsub.le_one i j]
  · have hsq1 : ∑ i ∈ S_k, ∑ j ∈ S_compl, T i j ^ 2 ≤ (∑ i ∈ S_k, ∑ j ∈ S_compl, T i j) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hsub.nonneg i j).trans
        (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ hsub.nonneg i j)
    have hsum_nn : 0 ≤ ∑ i ∈ S_k, ∑ j ∈ S_compl, T i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hsub.nonneg i j
    calc
      ∑ i ∈ S_k, ∑ j ∈ S_compl, T i j ^ 2 ≤ (∑ i ∈ S_k, ∑ j ∈ S_compl, T i j) ^ 2 := hsq1
      _ ≤ (δ * (Fintype.card {i : ι // π i = k} : ℝ)) ^ 2 := pow_le_pow_left₀ hsum_nn hlin 2
      _ = δ ^ 2 * (Fintype.card {i : ι // π i = k} : ℝ) ^ 2 := by ring

/-- Per-row `ℓ¹` bound on `T - diagBlockMatrix π T`: for each `i`, row `i` of the off-block error
has `ℓ¹` norm bounded by `min 1 (δ * n_{π i})`. -/
theorem rowL1Norm_sub_diagBlockMatrix_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {π : ι → κ} {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} {i : ι} (hcouple : 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T (π i) (π i)) :
    Matrix.rowL1Norm (T - diagBlockMatrix π T) i ≤
      min 1 (δ * (Fintype.card {r : ι // π r = π i} : ℝ)) := by
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  have hrow_eq : Matrix.rowL1Norm (T - diagBlockMatrix π T) i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ π i), T i j := by
    rw [Matrix.rowL1Norm_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : π i = π j
    · simp [hij]
    · simp [hij, Ne.symm hij, Real.norm_of_nonneg (hsub.nonneg i j)]
  rw [hrow_eq]
  refine le_min ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j _ _ ↦ hsub.nonneg i j).trans (hsub.rowSum_le_one i)) ?_
  have hi_mem : i ∈ Finset.univ.filter (fun r : ι ↦ π r = π i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ hsub.nonneg r j)
    hi_mem).trans (offDiag_block_sum_le hT hcouple)

open scoped Matrix.Norms.Frobenius in
/-- Substochastic block decomposition under diagonally dominant all-ones coupling: if `T` is
row-stochastic, `π : ι → Fin m` is surjective, `0 ≤ δ`, and every diagonal coupling entry
`couplingEntry π 1 T k k` is at least `1 - δ`, then `B := diagBlockMatrix π T` and `E := T - B`
satisfy `T = B + E`, `B` vanishes off diagonal blocks, each principal block `B_k` is nonempty and
row-substochastic with average row sum `≥ 1 - δ`,
`‖E‖ ^ 2 ≤ min (δ n) (δ ^ 2 ∑_k n_k ^ 2)`, `‖E‖ ≤ min (√(δ n)) (δ n)`, and
`Matrix.maxRowL1Norm E ≤ min 1 (δ n)`. -/
theorem sub_stochastic_decomp_of_coupling_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {π : ι → Fin m} (hπ : Function.Surjective π)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcouple : ∀ k : Fin m, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    let B : Matrix ι ι ℝ := diagBlockMatrix π T
    let E : Matrix ι ι ℝ := T - B
    T = B + E ∧
    (∀ i j, π i ≠ π j → B i j = 0) ∧
    (∀ k : Fin m,
      let B_k := B.submatrix (fun x : {i : ι // π i = k} ↦ x.1)
        (fun x : {i : ι // π i = k} ↦ x.1)
      Nonempty {i : ι // π i = k} ∧ B_k.IsRowSubstochastic ∧
        1 - δ ≤ (∑ x, ∑ y, B_k x y) / (Fintype.card {i : ι // π i = k} : ℝ)) ∧
    ‖E‖ ^ 2 ≤ min (δ * Fintype.card ι)
      (δ ^ 2 * ∑ k : Fin m, (Fintype.card {i : ι // π i = k} : ℝ) ^ 2) ∧
    ‖E‖ ≤ min (Real.sqrt (δ * Fintype.card ι)) (δ * Fintype.card ι) ∧
    Matrix.maxRowL1Norm E ≤ min 1 (δ * Fintype.card ι) := by
  intro B E
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  have hE_sq_sum : ‖E‖ ^ 2 = ∑ k : Fin m,
      ∑ i ∈ Finset.univ.filter (fun i ↦ π i = k),
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T i j ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have hrow : ∀ i : ι, (∑ j : ι, E i j ^ 2) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ π i), T i j ^ 2 := fun i ↦ by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : π i = π j
      · simp [E, B, hij]
      · simp [E, B, hij, Ne.symm hij]
    simp_rw [hrow]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
      (fun i _ ↦ Finset.mem_univ (π i))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]
  have hE_sq_min : ‖E‖ ^ 2 ≤ min (δ * Fintype.card ι)
      (δ ^ 2 * ∑ k : Fin m, (Fintype.card {i : ι // π i = k} : ℝ) ^ 2) := by
    rw [hE_sq_sum]
    refine le_min ?_ ?_
    · calc
        ∑ k : Fin m, ∑ i ∈ Finset.univ.filter (fun i ↦ π i = k),
            ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T i j ^ 2
            ≤ ∑ k : Fin m, δ * (Fintype.card {i : ι // π i = k} : ℝ) :=
              Finset.sum_le_sum fun k _ ↦
                (offDiag_block_sum_sq_le hT (hcouple k)).trans (min_le_left _ _)
        _ = δ * ∑ k : Fin m, (Fintype.card {i : ι // π i = k} : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = δ * Fintype.card ι := by rw [sum_card_fibers_eq π]
    · calc
        ∑ k : Fin m, ∑ i ∈ Finset.univ.filter (fun i ↦ π i = k),
            ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T i j ^ 2
            ≤ ∑ k : Fin m, δ ^ 2 * (Fintype.card {i : ι // π i = k} : ℝ) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦
                (offDiag_block_sum_sq_le hT (hcouple k)).trans (min_le_right _ _)
        _ = δ ^ 2 * ∑ k : Fin m, (Fintype.card {i : ι // π i = k} : ℝ) ^ 2 :=
              (Finset.mul_sum _ _ _).symm
  have hE_frob : ‖E‖ ≤ min (Real.sqrt (δ * Fintype.card ι)) (δ * Fintype.card ι) := by
    refine le_min ?_ ?_
    · refine (sq_le_sq₀ (norm_nonneg E) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity)]; exact hE_sq_min.trans (min_le_left _ _)
    · refine (sq_le_sq₀ (norm_nonneg E) (by positivity)).mp ?_
      calc
        ‖E‖ ^ 2 ≤ δ ^ 2 * ∑ k : Fin m, (Fintype.card {i : ι // π i = k} : ℝ) ^ 2 :=
          hE_sq_min.trans (min_le_right _ _)
        _ ≤ δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_card_fibers_sq_le π) (sq_nonneg δ)
        _ = (δ * Fintype.card ι) ^ 2 := by ring
  have hE_inf : Matrix.maxRowL1Norm E ≤ min 1 (δ * Fintype.card ι) := by
    rw [Matrix.maxRowL1Norm_le_iff]
    refine ⟨le_min zero_le_one (by positivity), fun i ↦ ?_⟩
    refine (rowL1Norm_sub_diagBlockMatrix_le hT (hcouple (π i))).trans (min_le_min_left 1 ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fintype.card_subtype_le _)) hδ
  refine ⟨(add_sub_cancel B T).symm, fun i j hij ↦ diagBlockMatrix_apply_of_ne π T hij,
    fun k ↦ ?_, hE_sq_min, hE_frob, hE_inf⟩
  obtain ⟨i₀, hi₀⟩ := hπ k
  dsimp only [B]
  rw [diagBlockMatrix_submatrix_eq]
  refine ⟨⟨⟨i₀, hi₀⟩⟩, submatrix_isRowSubstochastic hsub π k, ?_⟩
  simp only [Matrix.submatrix_apply, ← couplingEntry_ones_diag_eq_avg_rowSum]
  exact hcouple k

end SubstochasticDecomp

/-! ### 3. Blockwise Dangling-Node-Fix Direct Sum and Stochastic Decomposition -/

section StochasticDirectSum

/-- Blockwise dangling-node-fix direct sum `B₁ ⊕ ⋯ ⊕ Bₘ` along a partition `π : ι → κ`, where
each diagonal block `B_k` is the dangling node fix `dnf(T_{kk})` of the principal submatrix of `T`
on `{i : ι // π i = k}` and off-block entries vanish. -/
noncomputable def dnfBlockDirectSum {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if π i = π j then
      T i j + ((Finset.univ.filter (fun r : ι ↦ π r = π i)).card : ℝ)⁻¹ *
        (1 - ∑ s ∈ Finset.univ.filter (fun s : ι ↦ π s = π i), T i s)
    else 0

/-- Definitional unfolding of `dnfBlockDirectSum`. -/
theorem dnfBlockDirectSum_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) :
    dnfBlockDirectSum π T =
      Matrix.of fun i j ↦
        if π i = π j then
          T i j + ((Finset.univ.filter (fun r : ι ↦ π r = π i)).card : ℝ)⁻¹ *
            (1 - ∑ s ∈ Finset.univ.filter (fun s : ι ↦ π s = π i), T i s)
        else 0 := by rfl

@[simp, grind =]
theorem dnfBlockDirectSum_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) (i j : ι) :
    dnfBlockDirectSum π T i j =
      if π i = π j then
        T i j + ((Finset.univ.filter (fun r : ι ↦ π r = π i)).card : ℝ)⁻¹ *
          (1 - ∑ s ∈ Finset.univ.filter (fun s : ι ↦ π s = π i), T i s)
      else 0 := by rfl

/-- Off-block entries of `dnfBlockDirectSum π T` vanish. -/
theorem dnfBlockDirectSum_apply_of_ne {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) {i j : ι} (h : π i ≠ π j) :
    dnfBlockDirectSum π T i j = 0 := by simp [h]

/-- For each block index `k : κ`, the `k`-th principal submatrix of `dnfBlockDirectSum π T` on
`{i : ι // π i = k}` equals `dnf` of the `k`-th principal submatrix of `T`. -/
@[simp]
theorem dnfBlockDirectSum_submatrix_eq_dnf {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) (k : κ) :
    (dnfBlockDirectSum π T).submatrix (fun x : {i : ι // π i = k} ↦ x.1)
      (fun x : {i : ι // π i = k} ↦ x.1) =
    dnf (T.submatrix (fun x : {i : ι // π i = k} ↦ x.1)
      (fun x : {i : ι // π i = k} ↦ x.1)) := by
  ext x y
  simp only [Matrix.submatrix_apply, dnfBlockDirectSum_apply, x.2, y.2, ↓reduceIte, dnf_apply,
    card_filter_eq_card_subtype, sum_filter_eq_sum_subtype]

/-- `dnfBlockDirectSum π T` is permutation-similar via `fiberSigmaEquiv π` to the direct sum
`Matrix.blockDiagonal'` of `dnf(T_{kk})`. -/
theorem reindex_blockDiagonal'_dnf_eq_dnfBlockDirectSum {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (T : Matrix ι ι ℝ) :
    (Matrix.blockDiagonal' fun k : κ ↦
      dnf (T.submatrix (fun x : {i : ι // π i = k} ↦ x.1)
        (fun x : {i : ι // π i = k} ↦ x.1))).reindex
      (fiberSigmaEquiv π) (fiberSigmaEquiv π) = dnfBlockDirectSum π T := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fiberSigmaEquiv_symm_apply,
    blockDiagonal'_fiber_apply, dnfBlockDirectSum_apply]
  split_ifs with h
  · simp only [dnf_apply, Matrix.submatrix_apply, eq_rec_subtype_val h.symm ⟨j, rfl⟩,
      card_filter_eq_card_subtype, sum_filter_eq_sum_subtype]
  · rfl

/-- If `T` is row-substochastic, then `dnfBlockDirectSum π T` is row-stochastic. -/
theorem dnfBlockDirectSum_mem_rowStochastic_of_isRowSubstochastic {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq κ] (π : ι → κ) {T : Matrix ι ι ℝ} (hT : T.IsRowSubstochastic) :
    dnfBlockDirectSum π T ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [dnfBlockDirectSum_apply]
    split_ifs with hij
    · have h1 : 0 ≤ 1 - ∑ s ∈ Finset.univ.filter (fun s ↦ π s = π i), T i s :=
        sub_nonneg.mpr ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun s _ _ ↦ hT.nonneg i s).trans (hT.rowSum_le_one i))
      exact add_nonneg (hT.nonneg i j) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) h1)
    · exact le_rfl
  · let S := Finset.univ.filter (fun j : ι ↦ π j = π i)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hiS⟩).ne'
    have hsum_filter : ∑ j : ι, dnfBlockDirectSum π T i j =
        ∑ j ∈ S, dnfBlockDirectSum π T i j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rfl
      · exact dnfBlockDirectSum_apply_of_ne π T (Ne.symm h)
    rw [hsum_filter]
    have hval : ∀ j ∈ S, dnfBlockDirectSum π T i j =
        T i j + (S.card : ℝ)⁻¹ * (1 - ∑ s ∈ S, T i s) := fun j hj ↦ by
      simp [dnfBlockDirectSum_apply, (Finset.mem_filter.mp hj).2.symm, S]
    rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]; ring

/-- If `T` is row-stochastic, then `dnfBlockDirectSum π T` is row-stochastic. -/
theorem dnfBlockDirectSum_mem_rowStochastic {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (π : ι → κ) {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    dnfBlockDirectSum π T ∈ Matrix.rowStochastic ℝ ι :=
  dnfBlockDirectSum_mem_rowStochastic_of_isRowSubstochastic π
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hT)

/-- When `2 ≤ m` and `π : ι → Fin m` is surjective, `dnfBlockDirectSum π T` is completely decoupled
for any row-stochastic matrix `T`. -/
theorem isCompletelyDecoupled_dnfBlockDirectSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {π : ι → Fin m} (hπ : Function.Surjective π)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    IsCompletelyDecoupled (dnfBlockDirectSum π T) := by
  refine ⟨m, π, hm, hπ, fun i j hij ↦ dnfBlockDirectSum_apply_of_ne π T hij, fun c ↦ ?_⟩
  rw [dnfBlockDirectSum_submatrix_eq_dnf]
  exact dnf_mem_rowStochastic
    (submatrix_isRowSubstochastic (Matrix.IsRowSubstochastic.of_mem_rowStochastic hT) π c)

/-- Exact row `ℓ¹` norm of `T - dnfBlockDirectSum π T`: for every row `i` of a row-stochastic
matrix `T`, `Matrix.rowL1Norm (T - dnfBlockDirectSum π T) i` equals twice the off-block row
deficit `2 * (1 - ∑_{s ∈ S_{π i}} T i s)`. -/
theorem rowL1Norm_sub_dnfBlockDirectSum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (π : ι → κ) {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) (i : ι) :
    Matrix.rowL1Norm (T - dnfBlockDirectSum π T) i =
      2 * (1 - ∑ s ∈ Finset.univ.filter (fun s ↦ π s = π i), T i s) := by
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  let S := Finset.univ.filter (fun s : ι ↦ π s = π i)
  let S_compl := Finset.univ.filter (fun s : ι ↦ π s ≠ π i)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hiS⟩).ne'
  have hdef_nn : 0 ≤ 1 - ∑ s ∈ S, T i s :=
    sub_nonneg.mpr ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun s _ _ ↦ hsub.nonneg i s).trans (hsub.rowSum_le_one i))
  rw [Matrix.rowL1Norm_def, ← sum_filter_eq_add_sum_filter_ne π (π i)]
  have hdiag : ∑ j ∈ S, ‖(T - dnfBlockDirectSum π T) i j‖ = 1 - ∑ s ∈ S, T i s := by
    have hterm : ∀ j ∈ S, ‖(T - dnfBlockDirectSum π T) i j‖ =
        (S.card : ℝ)⁻¹ * (1 - ∑ s ∈ S, T i s) := fun j hj ↦ by
      have hj_eq : π i = π j := (Finset.mem_filter.mp hj).2.symm
      have hdiff : (T - dnfBlockDirectSum π T) i j = -((S.card : ℝ)⁻¹ * (1 - ∑ s ∈ S, T i s)) := by
        simp [dnfBlockDirectSum_apply, hj_eq, S]
      rw [hdiff, norm_neg, Real.norm_of_nonneg (mul_nonneg (by positivity) hdef_nn)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hoff : ∑ j ∈ S_compl, ‖(T - dnfBlockDirectSum π T) i j‖ = 1 - ∑ s ∈ S, T i s := by
    have hterm : ∀ j ∈ S_compl, ‖(T - dnfBlockDirectSum π T) i j‖ = T i j := fun j hj ↦ by
      have hj_ne : π i ≠ π j := Ne.symm (Finset.mem_filter.mp hj).2
      simp [dnfBlockDirectSum_apply, hj_ne, Real.norm_of_nonneg (hsub.nonneg i j)]
    rw [Finset.sum_congr rfl hterm]
    have htot := sum_filter_eq_add_sum_filter_ne π (π i) (fun s ↦ T i s)
    rw [Matrix.sum_row_of_mem_rowStochastic hT i] at htot
    linarith
  change (∑ j ∈ S, ‖(T - dnfBlockDirectSum π T) i j‖) +
    (∑ j ∈ S_compl, ‖(T - dnfBlockDirectSum π T) i j‖) = 2 * (1 - ∑ s ∈ S, T i s)
  rw [hdiag, hoff]; ring

/-- Per-block `ℓ∞` identity and bound: for a nonempty block `k : κ` of a row-stochastic matrix `T`
with minimum principal-block row sum `r_k`, the `n_k × n` block row `E_k` and `n_k × n_k` diagonal
block `E_{kk}` of `E := T - dnfBlockDirectSum π T` satisfy
`Matrix.maxRowL1Norm E_k = 2 * Matrix.maxRowL1Norm E_{kk} = 2 * (1 - r_k)`, and under
`1 - δ ≤ couplingEntry π 1 T k k` one has
`Matrix.maxRowL1Norm E_k ≤ 2 * min (1 - r_k) (δ n_k)`. -/
theorem maxRowL1Norm_block_sub_dnfBlockDirectSum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {π : ι → κ} {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    (k : κ) [Nonempty {i : ι // π i = k}]
    {δ : ℝ} (hcouple : 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    let E : Matrix ι ι ℝ := T - dnfBlockDirectSum π T
    let E_k : Matrix {i : ι // π i = k} ι ℝ := E.submatrix Subtype.val id
    let E_kk : Matrix {i : ι // π i = k} {i : ι // π i = k} ℝ :=
      E.submatrix Subtype.val Subtype.val
    let r_k : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun x : {i : ι // π i = k} ↦ ∑ y : {i : ι // π i = k}, T x.1 y.1)
    Matrix.maxRowL1Norm E_k = 2 * Matrix.maxRowL1Norm E_kk ∧
    Matrix.maxRowL1Norm E_k = 2 * (1 - r_k) ∧
    Matrix.maxRowL1Norm E_k ≤
      2 * min (1 - r_k) (δ * (Fintype.card {i : ι // π i = k} : ℝ)) := by
  intro E E_k E_kk r_k
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  have hcard_ne : (Fintype.card {i : ι // π i = k} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow_le_one : ∀ x : {i : ι // π i = k},
      ∑ y : {i : ι // π i = k}, T x.1 y.1 ≤ 1 := fun x ↦ by
    simpa [Matrix.submatrix_apply] using (submatrix_isRowSubstochastic hsub π k).rowSum_le_one x
  have hrow_kk : ∀ x : {i : ι // π i = k},
      Matrix.rowL1Norm E_kk x = 1 - ∑ y : {i : ι // π i = k}, T x.1 y.1 := fun x ↦ by
    have hdef_nn : 0 ≤ 1 - ∑ y : {i : ι // π i = k}, T x.1 y.1 := sub_nonneg.mpr (hrow_le_one x)
    rw [Matrix.rowL1Norm_def]
    have hterm : ∀ y : {i : ι // π i = k}, ‖E_kk x y‖ =
        (Fintype.card {i : ι // π i = k} : ℝ)⁻¹ *
          (1 - ∑ z : {i : ι // π i = k}, T x.1 z.1) := fun y ↦ by
      have hdiff : E_kk x y = -((Fintype.card {i : ι // π i = k} : ℝ)⁻¹ *
          (1 - ∑ z : {i : ι // π i = k}, T x.1 z.1)) := by
        simp [E_kk, E, dnfBlockDirectSum_apply, x.2, y.2, card_filter_eq_card_subtype,
          sum_filter_eq_sum_subtype]
      rw [hdiff, norm_neg, Real.norm_of_nonneg (mul_nonneg (by positivity) hdef_nn)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hrow_k : ∀ x : {i : ι // π i = k},
      Matrix.rowL1Norm E_k x = 2 * Matrix.rowL1Norm E_kk x := fun x ↦ by
    change Matrix.rowL1Norm E x.1 = 2 * Matrix.rowL1Norm E_kk x
    rw [rowL1Norm_sub_dnfBlockDirectSum π hT x.1, hrow_kk x]
    simp [x.2, sum_filter_eq_sum_subtype]
  obtain ⟨x_min, _, hmin_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : {i : ι // π i = k} ↦ ∑ y : {i : ι // π i = k}, T x.1 y.1)
  have hr_eq : r_k = ∑ y : {i : ι // π i = k}, T x_min.1 y.1 := hmin_eq
  have h1mr_nn : 0 ≤ 1 - r_k := by linarith [hrow_le_one x_min]
  have hmax_kk : Matrix.maxRowL1Norm E_kk = 1 - r_k := by
    apply le_antisymm
    · rw [Matrix.maxRowL1Norm_le_iff]
      refine ⟨h1mr_nn, fun x ↦ ?_⟩
      rw [hrow_kk x]; linarith [Finset.inf'_le (fun x : {i : ι // π i = k} ↦
        ∑ y : {i : ι // π i = k}, T x.1 y.1) (Finset.mem_univ x)]
    · rw [hr_eq, ← hrow_kk x_min]; exact Matrix.rowL1Norm_le_maxRowL1Norm E_kk x_min
  have hmax_k : Matrix.maxRowL1Norm E_k = 2 * Matrix.maxRowL1Norm E_kk := by
    apply le_antisymm
    · rw [Matrix.maxRowL1Norm_le_iff]
      refine ⟨mul_nonneg zero_le_two (Matrix.maxRowL1Norm_nonneg _), fun x ↦ ?_⟩
      rw [hrow_k x]
      exact mul_le_mul_of_nonneg_left (Matrix.rowL1Norm_le_maxRowL1Norm E_kk x) zero_le_two
    · have hval : 2 * Matrix.maxRowL1Norm E_kk = Matrix.rowL1Norm E_k x_min := by
        rw [hmax_kk, hrow_k x_min, hrow_kk x_min, ← hr_eq]
      rw [hval]; exact Matrix.rowL1Norm_le_maxRowL1Norm E_k x_min
  have h1mr_le_delta : 1 - r_k ≤ δ * (Fintype.card {i : ι // π i = k} : ℝ) := by
    have htot := sum_filter_eq_add_sum_filter_ne π k (fun j ↦ T x_min.1 j)
    rw [Matrix.sum_row_of_mem_rowStochastic hT x_min.1, sum_filter_eq_sum_subtype, ← hr_eq] at htot
    have hrow_eq : 1 - r_k = ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T x_min.1 j := by linarith
    rw [hrow_eq]
    have hx_mem : x_min.1 ∈ Finset.univ.filter (fun i : ι ↦ π i = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x_min.2⟩
    exact (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hsub.nonneg i j)
      hx_mem).trans (offDiag_block_sum_le hT hcouple)
  refine ⟨hmax_k, by rw [hmax_k, hmax_kk], ?_⟩
  rw [hmax_k, hmax_kk, mul_min_of_nonneg _ _ zero_le_two]
  exact le_min le_rfl (mul_le_mul_of_nonneg_left h1mr_le_delta zero_le_two)

open scoped Matrix.Norms.Frobenius in
/-- Orthogonal Frobenius-norm decomposition of `T - dnfBlockDirectSum π T` into off-block entries
and diagonal-block dangling-node-fix corrections. -/
theorem frobenius_sub_dnfBlockDirectSum_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (π : ι → κ) (T : Matrix ι ι ℝ) :
    ‖T - dnfBlockDirectSum π T‖ ^ 2 =
      ‖T - diagBlockMatrix π T‖ ^ 2 +
        ∑ k : κ, ((Fintype.card {i : ι // π i = k} : ℝ)⁻¹ *
          ∑ x : {i : ι // π i = k}, (1 - ∑ y : {i : ι // π i = k}, T x.1 y.1) ^ 2) := by
  have hpyth : ‖T - dnfBlockDirectSum π T‖ ^ 2 =
      ‖T - diagBlockMatrix π T‖ ^ 2 + ‖diagBlockMatrix π T - dnfBlockDirectSum π T‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, dnfBlockDirectSum_apply, diagBlockMatrix_apply]
    split_ifs <;> ring
  rw [hpyth]
  congr 1
  rw [frobenius_norm_sq_eq_sum_sq, ← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset κ)) (fun i _ ↦ Finset.mem_univ (π i))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (Finset.univ.filter (fun i : ι ↦ π i = k)).Nonempty
  · have hcard_ne : (Fintype.card {i : ι // π i = k} : ℝ) ≠ 0 := by
      rw [← card_filter_eq_card_subtype]; exact Nat.cast_ne_zero.mpr hk.card_pos.ne'
    have hrow : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ π i = k),
        (∑ j : ι, (diagBlockMatrix π T - dnfBlockDirectSum π T) i j ^ 2) =
          (Fintype.card {r : ι // π r = k} : ℝ)⁻¹ *
            (1 - ∑ y : {r : ι // π r = k}, T i y.1) ^ 2 := fun i hi ↦ by
      have hik : π i = k := (Finset.mem_filter.mp hi).2
      have hfilt : ∑ j : ι, (diagBlockMatrix π T - dnfBlockDirectSum π T) i j ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j ↦ π j = k),
            (diagBlockMatrix π T - dnfBlockDirectSum π T) i j ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hjk
        · rfl
        · have hij : π i ≠ π j := by rw [hik]; exact Ne.symm hjk
          simp [diagBlockMatrix_apply, dnfBlockDirectSum_apply, hij]
      rw [hfilt]
      have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ π j = k),
          (diagBlockMatrix π T - dnfBlockDirectSum π T) i j ^ 2 =
            ((Fintype.card {r : ι // π r = k} : ℝ)⁻¹) ^ 2 *
              (1 - ∑ y : {r : ι // π r = k}, T i y.1) ^ 2 := fun j hj ↦ by
        have hjk : π j = k := (Finset.mem_filter.mp hj).2
        simp only [Matrix.sub_apply, diagBlockMatrix_apply, dnfBlockDirectSum_apply, hik, hjk,
          ↓reduceIte, card_filter_eq_card_subtype, sum_filter_eq_sum_subtype]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_filter_eq_card_subtype]
      field_simp [hcard_ne]
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, sum_filter_eq_sum_subtype]
  · rw [Finset.not_nonempty_iff_eq_empty] at hk
    have hcard0 : Fintype.card {i : ι // π i = k} = 0 := by
      rw [← card_filter_eq_card_subtype]; exact Finset.card_eq_zero.mpr hk
    simp [hk, hcard0]

private lemma diag_dnf_frobenius_sq_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {π : ι → Fin m} (hπ : Function.Surjective π)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} (hcouple : ∀ k : Fin m, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    let D := ∑ k : Fin m, ((Fintype.card {i : ι // π i = k} : ℝ)⁻¹ *
      ∑ x : {i : ι // π i = k}, (1 - ∑ y : {i : ι // π i = k}, T x.1 y.1) ^ 2)
    D ≤ δ * m ∧ D ≤ δ ^ 2 * Fintype.card ι := by
  intro D
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  have hrow_le_one : ∀ (k : Fin m) (x : {i : ι // π i = k}),
      ∑ y : {i : ι // π i = k}, T x.1 y.1 ≤ 1 := fun k x ↦ by
    simpa [Matrix.submatrix_apply] using (submatrix_isRowSubstochastic hsub π k).rowSum_le_one x
  have hdef_eq : ∀ (k : Fin m) (x : {i : ι // π i = k}),
      1 - ∑ y : {i : ι // π i = k}, T x.1 y.1 =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T x.1 j := fun k x ↦ by
    have htot := sum_filter_eq_add_sum_filter_ne π k (fun j ↦ T x.1 j)
    rw [Matrix.sum_row_of_mem_rowStochastic hT x.1, sum_filter_eq_sum_subtype] at htot
    linarith
  have hsum_def_le : ∀ k : Fin m,
      ∑ x : {i : ι // π i = k}, (1 - ∑ y : {i : ι // π i = k}, T x.1 y.1) ≤
        δ * (Fintype.card {i : ι // π i = k} : ℝ) := fun k ↦ by
    have heq : (∑ x : {i : ι // π i = k}, (1 - ∑ y : {i : ι // π i = k}, T x.1 y.1)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ π i = k),
          ∑ j ∈ Finset.univ.filter (fun j ↦ π j ≠ k), T i j := by
      rw [sum_filter_eq_sum_subtype]
      exact Finset.sum_congr rfl fun x _ ↦ hdef_eq k x
    rw [heq]; exact offDiag_block_sum_le hT (hcouple k)
  constructor
  · calc
      D ≤ ∑ _k : Fin m, δ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        obtain ⟨i₀, hi₀⟩ := hπ k
        have : Nonempty {i : ι // π i = k} := ⟨⟨i₀, hi₀⟩⟩
        have hcard_pos : (0 : ℝ) < Fintype.card {i : ι // π i = k} :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [inv_mul_le_iff₀ hcard_pos, mul_comm]
        refine (Finset.sum_le_sum fun x _ ↦ ?_).trans (hsum_def_le k)
        have h0 : 0 ≤ 1 - ∑ y : {i : ι // π i = k}, T x.1 y.1 := sub_nonneg.mpr (hrow_le_one k x)
        have hsum_y_nn : 0 ≤ ∑ y : {i : ι // π i = k}, T x.1 y.1 :=
          Finset.sum_nonneg fun y _ ↦ hsub.nonneg x.1 y.1
        have h1 : 1 - ∑ y : {i : ι // π i = k}, T x.1 y.1 ≤ 1 := by linarith
        nlinarith
      _ = δ * m := by simp [mul_comm]
  · calc
      D ≤ ∑ k : Fin m, δ ^ 2 * (Fintype.card {i : ι // π i = k} : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        obtain ⟨i₀, hi₀⟩ := hπ k
        have : Nonempty {i : ι // π i = k} := ⟨⟨i₀, hi₀⟩⟩
        have hcard_pos : (0 : ℝ) < Fintype.card {i : ι // π i = k} :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [inv_mul_le_iff₀ hcard_pos]
        have hnn : ∀ x : {i : ι // π i = k}, 0 ≤ 1 - ∑ y : {i : ι // π i = k}, T x.1 y.1 :=
          fun x ↦ sub_nonneg.mpr (hrow_le_one k x)
        calc
          ∑ x : {i : ι // π i = k}, (1 - ∑ y : {i : ι // π i = k}, T x.1 y.1) ^ 2
              ≤ (∑ x : {i : ι // π i = k}, (1 - ∑ y : {i : ι // π i = k}, T x.1 y.1)) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun x _ ↦ hnn x
          _ ≤ (δ * (Fintype.card {i : ι // π i = k} : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun x _ ↦ hnn x) (hsum_def_le k) 2
          _ = (Fintype.card {i : ι // π i = k} : ℝ) *
                (δ ^ 2 * (Fintype.card {i : ι // π i = k} : ℝ)) := by ring
      _ = δ ^ 2 * ∑ k : Fin m, (Fintype.card {i : ι // π i = k} : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = δ ^ 2 * Fintype.card ι := by rw [sum_card_fibers_eq π]

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Frobenius-norm upper bound `‖T - dnfBlockDirectSum π T‖ ≤ 2 * min (δ n) (√(δ n))`
under diagonally dominant all-ones coupling. -/
theorem frobenius_sub_dnfBlockDirectSum_le_two_mul_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {π : ι → Fin m} (hπ : Function.Surjective π)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcouple : ∀ k : Fin m, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    ‖T - dnfBlockDirectSum π T‖ ≤
      2 * min (δ * Fintype.card ι) (Real.sqrt (δ * Fintype.card ι)) := by
  obtain ⟨_, _, _, hE0_sq, _, _⟩ := sub_stochastic_decomp_of_coupling_diag hπ hT hδ hcouple
  obtain ⟨hD_m, hD_sq⟩ := diag_dnf_frobenius_sq_bounds hπ hT hcouple
  have hm_le_n : m ≤ Fintype.card ι := by simpa using Fintype.card_le_of_surjective π hπ
  rw [mul_min_of_nonneg _ _ zero_le_two]
  refine le_min ?_ ?_
  · have hn_le_sq : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero (Fintype.card ι)
    have hsq : ‖T - dnfBlockDirectSum π T‖ ^ 2 ≤ (2 * (δ * Fintype.card ι)) ^ 2 := by
      rw [frobenius_sub_dnfBlockDirectSum_sq_eq π T]
      have hoff : ‖T - diagBlockMatrix π T‖ ^ 2 ≤ δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 :=
        (hE0_sq.trans (min_le_right _ _)).trans
          (mul_le_mul_of_nonneg_left (sum_card_fibers_sq_le π) (sq_nonneg δ))
      have hdiag : δ ^ 2 * (Fintype.card ι : ℝ) ≤ δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn_le_sq (sq_nonneg δ)
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hsq : ‖T - dnfBlockDirectSum π T‖ ^ 2 ≤ (2 * Real.sqrt (δ * Fintype.card ι)) ^ 2 := by
      rw [frobenius_sub_dnfBlockDirectSum_sq_eq π T, mul_pow, Real.sq_sqrt (by positivity)]
      have hoff : ‖T - diagBlockMatrix π T‖ ^ 2 ≤ δ * Fintype.card ι :=
        hE0_sq.trans (min_le_left _ _)
      have hdiag : δ * (m : ℝ) ≤ δ * Fintype.card ι :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_le_n) hδ
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

open scoped Matrix.Norms.Frobenius in
/-- Direct-sum stochastic decomposition from diagonally dominant all-ones coupling: if `T` is
row-stochastic, `π : ι → Fin m` is surjective, `0 ≤ δ`, and every diagonal coupling entry
`couplingEntry π 1 T k k` is at least `1 - δ`, then `B := dnfBlockDirectSum π T` and `E := T - B`
satisfy `T = B + E`, `B` is row-stochastic and vanishes off diagonal blocks with row-stochastic
principal blocks `B_k = dnf(T_{kk})`, `Matrix.maxRowL1Norm E ≤ 2 * min 1 (δ n)`, and
`‖E‖ ≤ min (2 δ n) (min (√(δ ^ 2 n ^ 2 + δ m)) (√(δ n + δ m)))`. -/
theorem directsum_stochastic_decomp_of_coupling_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {π : ι → Fin m} (hπ : Function.Surjective π)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcouple : ∀ k : Fin m, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    let B : Matrix ι ι ℝ := dnfBlockDirectSum π T
    let E : Matrix ι ι ℝ := T - B
    T = B + E ∧
    B ∈ Matrix.rowStochastic ℝ ι ∧
    (∀ i j, π i ≠ π j → B i j = 0) ∧
    (∀ k : Fin m,
      let B_k := B.submatrix (fun x : {i : ι // π i = k} ↦ x.1)
        (fun x : {i : ι // π i = k} ↦ x.1)
      B_k = dnf (T.submatrix (fun x : {i : ι // π i = k} ↦ x.1)
        (fun x : {i : ι // π i = k} ↦ x.1)) ∧
        B_k ∈ Matrix.rowStochastic ℝ {i : ι // π i = k}) ∧
    Matrix.maxRowL1Norm E ≤ 2 * min 1 (δ * Fintype.card ι) ∧
    ‖E‖ ≤ min (2 * δ * Fintype.card ι)
      (min (Real.sqrt (δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 + δ * m))
        (Real.sqrt (δ * Fintype.card ι + δ * m))) := by
  intro B E
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hT
  obtain ⟨_, _, _, hE0_sq, _, _⟩ := sub_stochastic_decomp_of_coupling_diag hπ hT hδ hcouple
  obtain ⟨hD_m, _⟩ := diag_dnf_frobenius_sq_bounds hπ hT hcouple
  have hcards_sq := sum_card_fibers_sq_le π
  have hinf : Matrix.maxRowL1Norm E ≤ 2 * min 1 (δ * Fintype.card ι) := by
    rw [Matrix.maxRowL1Norm_le_iff]
    refine ⟨mul_nonneg zero_le_two (le_min zero_le_one (by positivity)), fun i ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := hπ (π i)
    have : Nonempty {r : ι // π r = π i} := ⟨⟨i₀, hi₀⟩⟩
    obtain ⟨_, _, hblk⟩ := maxRowL1Norm_block_sub_dnfBlockDirectSum hT (π i) (hcouple (π i))
    have hrow_le : Matrix.rowL1Norm E i ≤
        Matrix.maxRowL1Norm (E.submatrix (Subtype.val : {r : ι // π r = π i} → ι) id) :=
      Matrix.rowL1Norm_le_maxRowL1Norm
        (E.submatrix (Subtype.val : {r : ι // π r = π i} → ι) id)
        (⟨i, rfl⟩ : {r : ι // π r = π i})
    refine hrow_le.trans (hblk.trans (mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) zero_le_two))
    · obtain ⟨x_min, _, hmin_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun x : {r : ι // π r = π i} ↦ ∑ y : {r : ι // π r = π i}, T x.1 y.1)
      have hr_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
          (fun x : {r : ι // π r = π i} ↦ ∑ y : {r : ι // π r = π i}, T x.1 y.1) := by
        rw [hmin_eq]; exact Finset.sum_nonneg fun y _ ↦ hsub.nonneg x_min.1 y.1
      linarith
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fintype.card_subtype_le _)) hδ
  have hfrob : ‖E‖ ≤ min (2 * δ * Fintype.card ι)
      (min (Real.sqrt (δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 + δ * m))
        (Real.sqrt (δ * Fintype.card ι + δ * m))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · have h2min := frobenius_sub_dnfBlockDirectSum_le_two_mul_min hπ hT hδ hcouple
      rw [mul_min_of_nonneg _ _ zero_le_two, ← mul_assoc] at h2min
      exact h2min.trans (min_le_left _ _)
    · refine (sq_le_sq₀ (norm_nonneg E) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), frobenius_sub_dnfBlockDirectSum_sq_eq π T]
      have hoff : ‖T - diagBlockMatrix π T‖ ^ 2 ≤ δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 :=
        (hE0_sq.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hcards_sq (sq_nonneg δ))
      linarith
    · refine (sq_le_sq₀ (norm_nonneg E) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), frobenius_sub_dnfBlockDirectSum_sq_eq π T]
      linarith [hE0_sq.trans (min_le_left _ _)]
  refine ⟨(add_sub_cancel B T).symm, dnfBlockDirectSum_mem_rowStochastic π hT,
    fun i j hij ↦ dnfBlockDirectSum_apply_of_ne π T hij, fun k ↦ ?_, hinf, hfrob⟩
  dsimp only [B]
  exact ⟨dnfBlockDirectSum_submatrix_eq_dnf π T k, by
    rw [dnfBlockDirectSum_submatrix_eq_dnf]
    exact dnf_mem_rowStochastic (submatrix_isRowSubstochastic hsub π k)⟩

open scoped Matrix.Norms.Frobenius in
/-- `3 × 3` counterexample showing that even under all hypotheses of the stochastic direct-sum
decomposition (`T ∈ Matrix.rowStochastic ℝ (Fin 3)`, surjective `π : Fin 3 → Fin 2`,
`δ = 3 / 5 ∈ (0, 1)`, and `1 - δ ≤ couplingEntry π 1 T k k` for all `k`), the diagonal-block
dangling-node-fix correction can have strictly larger Frobenius norm than the off-block part:
`‖T - diagBlockMatrix π T‖ < ‖diagBlockMatrix π T - dnfBlockDirectSum π T‖`. -/
theorem dnfBlock_frobenius_gt_offDiag_witness_fin_three :
    let π : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    let T : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 1 / 4, 1 / 4; 0, 1, 0; 0, 0, 1]
    let δ : ℝ := 3 / 5
    Function.Surjective π ∧
    T ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
    δ ∈ Set.Ioo 0 1 ∧
    (∀ k : Fin 2, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) ∧
    ‖T - diagBlockMatrix π T‖ < ‖diagBlockMatrix π T - dnfBlockDirectSum π T‖ := by
  intro π T δ
  have hsurj : Function.Surjective π := fun k ↦ by
    fin_cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hstoch : T ∈ Matrix.rowStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [T]
    · fin_cases i <;> norm_num [T, Fin.sum_univ_three]
  have hδ : δ ∈ Set.Ioo 0 1 := by simp only [Set.mem_Ioo, δ]; constructor <;> norm_num
  have hcouple : ∀ k : Fin 2, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k := fun k ↦ by
    fin_cases k <;>
      · rw [couplingEntry_apply]
        simp only [Finset.sum_filter, Fin.sum_univ_three]
        dsimp [π, T, δ]
        norm_num
  have hoff_sq : ‖T - diagBlockMatrix π T‖ ^ 2 = 1 / 8 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_three, Matrix.sub_apply, diagBlockMatrix_apply]
    dsimp [π, T]; norm_num
  have hdiag_sq : ‖diagBlockMatrix π T - dnfBlockDirectSum π T‖ ^ 2 = 1 / 4 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.sub_apply, diagBlockMatrix_apply, dnfBlockDirectSum_apply,
      Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
    dsimp [π, T]
    norm_num
  have hlt : ‖T - diagBlockMatrix π T‖ < ‖diagBlockMatrix π T - dnfBlockDirectSum π T‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [hoff_sq, hdiag_sq]; norm_num)
  exact ⟨hsurj, hstoch, hδ, hcouple, hlt⟩

end StochasticDirectSum

/-! ### 4. Nearly Decoupled Consequences -/

section NearlyDecoupledCorollary

open scoped Matrix.Norms.Frobenius in
/-- When `2 ≤ m` and `0 < δ`, any row-stochastic matrix `T` whose all-ones coupling matrix along a
surjective partition `π : ι → Fin m` has diagonal entries at least `1 - δ` is `IsNearlyDecoupled`
with respect to both `Matrix.maxRowL1Norm` and the Frobenius norm. -/
theorem isNearlyDecoupled_of_coupling_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {π : ι → Fin m} (hπ : Function.Surjective π)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} (hδ : 0 < δ)
    (hcouple : ∀ k : Fin m, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k) :
    IsNearlyDecoupled (2 * min 1 (δ * Fintype.card ι)) Matrix.maxRowL1Norm T ∧
    IsNearlyDecoupled
      (min (2 * δ * Fintype.card ι)
        (min (Real.sqrt (δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 + δ * m))
          (Real.sqrt (δ * Fintype.card ι + δ * m))))
      (fun M ↦ ‖M‖) T := by
  have hn : 2 ≤ Fintype.card ι := by
    simpa using (hm.trans (Fintype.card_fin m ▸ Fintype.card_le_of_surjective π hπ))
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, _, _, _, hinf, hfrob⟩ :=
    directsum_stochastic_decomp_of_coupling_diag hπ hT hδ.le hcouple
  have hB_dec : IsCompletelyDecoupled (dnfBlockDirectSum π T) :=
    isCompletelyDecoupled_dnfBlockDirectSum hm hπ hT
  constructor
  · refine ⟨mul_pos zero_lt_two (lt_min zero_lt_one (mul_pos hδ hn_pos)), hT,
      dnfBlockDirectSum π T, hB_dec, ?_⟩
    rw [show dnfBlockDirectSum π T - T = -(T - dnfBlockDirectSum π T) by abel,
      Matrix.maxRowL1Norm_neg]
    exact hinf
  · have hpos1 : 0 < 2 * δ * Fintype.card ι := mul_pos (mul_pos zero_lt_two hδ) hn_pos
    have hpos2 : 0 < Real.sqrt (δ ^ 2 * (Fintype.card ι : ℝ) ^ 2 + δ * m) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hδ hm_pos))
    have hpos3 : 0 < Real.sqrt (δ * Fintype.card ι + δ * m) :=
      Real.sqrt_pos.mpr (add_pos (mul_pos hδ hn_pos) (mul_pos hδ hm_pos))
    refine ⟨lt_min hpos1 (lt_min hpos2 hpos3), hT, dnfBlockDirectSum π T, hB_dec, ?_⟩
    dsimp only
    rw [show dnfBlockDirectSum π T - T = -(T - dnfBlockDirectSum π T) by abel, norm_neg]
    exact hfrob

end NearlyDecoupledCorollary

/-! ### 5. Zero-Row Obstruction and `O(n^{-3/2})` Singular-Value Scaling -/

section ScalingAndZeroRow

/-- If `T` is row-substochastic, `1 - δ ≤ couplingEntry π 1 T k k`, and `δ < 1 / n_k` on a
nonempty block `S_k = {i | π i = k}`, then no row of `T_{kk}` vanishes: every `i ∈ S_k` has
strictly positive intra-block row sum and at least one strictly positive intra-block transition
entry. -/
theorem no_zero_row_submatrix_of_coupling_diag {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} {T : Matrix ι ι ℝ} (hT : T.IsRowSubstochastic)
    (k : κ) [Nonempty {i : ι // π i = k}]
    {δ : ℝ} (hcouple : 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k)
    (hδ : δ < 1 / (Fintype.card {i : ι // π i = k} : ℝ)) :
    ∀ x : {i : ι // π i = k},
      0 < (∑ y : {i : ι // π i = k}, T x.1 y.1) ∧
        ∃ y : {i : ι // π i = k}, 0 < T x.1 y.1 := by
  classical
  intro x₀
  have hblk := submatrix_isRowSubstochastic hT π k
  have hn_pos : (0 : ℝ) < Fintype.card {i : ι // π i = k} := Nat.cast_pos.mpr Fintype.card_pos
  have hpos_sum : 0 < ∑ y : {i : ι // π i = k}, T x₀.1 y.1 := by
    by_contra hle
    push Not at hle
    have hzero : ∑ y : {i : ι // π i = k}, T x₀.1 y.1 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun y _ ↦ hT.nonneg x₀.1 y.1)
    have htot_le : (∑ x : {i : ι // π i = k}, ∑ y : {i : ι // π i = k}, T x.1 y.1) ≤
        (Fintype.card {i : ι // π i = k} : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hzero, zero_add]
      calc
        ∑ x ∈ Finset.univ.erase x₀, ∑ y : {i : ι // π i = k}, T x.1 y.1
            ≤ ∑ _x ∈ Finset.univ.erase x₀, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ ↦ by
                simpa [Matrix.submatrix_apply] using hblk.rowSum_le_one x
        _ = ((Finset.univ.erase x₀).card : ℝ) := by simp
        _ = (Fintype.card {i : ι // π i = k} : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
                Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have havg_le : couplingEntry π (fun _ ↦ 1) T k k ≤
        1 - 1 / (Fintype.card {i : ι // π i = k} : ℝ) := by
      rw [couplingEntry_ones_diag_eq_avg_rowSum]
      have hdiv := (div_le_div_iff_of_pos_right hn_pos).mpr htot_le
      rwa [sub_div, div_self hn_pos.ne'] at hdiv
    linarith
  refine ⟨hpos_sum, ?_⟩
  by_contra hall
  push Not at hall
  linarith [Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) ↦ hall y]

/-- Filter-indexed form of `no_zero_row_submatrix_of_coupling_diag` for row-stochastic `T`. -/
theorem no_zero_row_of_small_delta {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {π : ι → κ} {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {k : κ} {i : ι} (hi : π i = k)
    {δ : ℝ} (hcouple : 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k)
    (hδ : δ < 1 / (Fintype.card {r : ι // π r = k} : ℝ)) :
    0 < (∑ j ∈ Finset.univ.filter (fun j ↦ π j = k), T i j) ∧
      ∃ j : ι, π j = k ∧ 0 < T i j := by
  have : Nonempty {r : ι // π r = k} := ⟨⟨i, hi⟩⟩
  obtain ⟨hsum, y, hy⟩ := no_zero_row_submatrix_of_coupling_diag
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hT) k hcouple hδ ⟨i, hi⟩
  rw [sum_filter_eq_sum_subtype]
  exact ⟨hsum, y.1, y.2, hy⟩

/-- Small Laplacian singular-value bound from diagonally dominant all-ones coupling: if `2 ≤ m`,
`π : ι → Fin m` is surjective, `T` is row-stochastic, `0 ≤ δ`, and every diagonal coupling entry
`couplingEntry π 1 T k k` is at least `1 - δ`, then for every `j ≥ Fintype.card ι - m`,
`σ_j(1 - T) ≤ min 1 (δ n) * √(2 n) ≤ 2 * δ * n ^ (3 / 2)`, showing that `δ = O(n^{-3/2})` suffices
to make the `m` smallest singular values of `1 - T` arbitrarily small. -/
theorem laplacian_singularValues_le_of_coupling_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {π : ι → Fin m} (hπ : Function.Surjective π)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcouple : ∀ k : Fin m, 1 - δ ≤ couplingEntry π (fun _ ↦ 1) T k k)
    {j : ℕ} (hj : Fintype.card ι - m ≤ j) :
    ((1 - T).toEuclideanLin).singularValues j ≤
      min 1 (δ * Fintype.card ι) * Real.sqrt (2 * Fintype.card ι) ∧
    ((1 - T).toEuclideanLin).singularValues j ≤
      2 * δ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨_, _, hB_off, hB_blk, hinf, _⟩ :=
    directsum_stochastic_decomp_of_coupling_diag hπ hT hδ hcouple
  have hsharp := nearlyDecoupled_laplacian_singularValues_le_sharp hm hπ hB_off
    (fun c ↦ (hB_blk c).2) hT hj
  have heps : Matrix.maxRowL1Norm (T - dnfBlockDirectSum π T) / 2 ≤
      min 1 (δ * Fintype.card ι) := by linarith
  have h1 : ((1 - T).toEuclideanLin).singularValues j ≤
      min 1 (δ * Fintype.card ι) * Real.sqrt (2 * Fintype.card ι) :=
    hsharp.trans (mul_le_mul_of_nonneg_right heps (Real.sqrt_nonneg _))
  refine ⟨h1, h1.trans ?_⟩
  have hn : 2 ≤ Fintype.card ι := by
    simpa using (hm.trans (Fintype.card_fin m ▸ Fintype.card_le_of_surjective π hπ))
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt (2 * Fintype.card ι) ≤ 2 * Real.sqrt (Fintype.card ι) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]; linarith
  have hrpow : (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι) =
      (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
  calc
    min 1 (δ * Fintype.card ι) * Real.sqrt (2 * Fintype.card ι)
        ≤ (δ * Fintype.card ι) * (2 * Real.sqrt (Fintype.card ι)) :=
          mul_le_mul (min_le_right _ _) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * δ * ((Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι)) := by ring
    _ = 2 * δ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by rw [hrpow]

end ScalingAndZeroRow

end Papers.arxiv_2108_12658
