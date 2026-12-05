module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc P. Truong, Erik Skau, Derek Desantis,
   Boian Alexandrov, "Boolean Matrix Factorization via Nonnegative Auxiliary Optimization",
   arXiv:2106.04708 (v1), https://arxiv.org/abs/2106.04708, DOI:
   https://doi.org/10.1109/ACCESS.2021.3107189. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegRank
public import Papers.arxiv_2106_04708.Convergence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Boolean vs. Nonnegative vs. Real Rank, Synthetic Data Generation, and Bernoulli Noise

This file formalizes the rank comparisons, rank-gap lower bound, concrete rank-separation
witnesses, synthetic Boolean data density inversion, and Bernoulli noise-flipping model from
Sections 1, 4.1, 4.3, and 4.4 of Duc P. Truong, Erik Skau, Derek Desantis, and Boian Alexandrov,
*Boolean Matrix Factorization via Nonnegative Auxiliary Optimization* (`arXiv:2106.04708v1`),
verified under standard Lean axioms.

Nonnegative rank $\mathrm{rank}_+(X)$ uses the canonical `PaperLib` definition
`Matrix.nonnegRank` (`PaperLib.LinearAlgebra.Matrix.NonnegRank`), and the $4 \times 4$
separation witness ($\mathrm{rank}(X) = 3 < 4 = \mathrm{rank}_{\mathbb{B}}(X) = \mathrm{rank}_+(X)$)
uses the canonical `Matrix.squareSlackMatrix`.

## Main declarations

- `Papers.arxiv_2106_04708.booleanRank`: the Boolean rank $\mathrm{rank}_{\mathbb{B}}(X)$ of a
  finite `{0, 1}`-matrix $X$.
- `Papers.arxiv_2106_04708.booleanRank_map_toReal_le_nonnegRank`,
  `Papers.arxiv_2106_04708.booleanRank_le_nonnegRank_map_toNNReal`,
  `Papers.arxiv_2106_04708.rank_le_nonnegRank_map_toNNReal`, and
  `Papers.arxiv_2106_04708.rank_sub_le_nonnegRank_sub_booleanRank`: the fundamental inequalities
  $\mathrm{rank}_{\mathbb{B}}(X) \le \mathrm{rank}_+(X)$ (for $\{0, 1\}$-matrices),
  $\mathrm{rank}(X) \le \mathrm{rank}_+(X)$ (for entrywise nonnegative matrices), and the rank-gap
  lower bound $\mathrm{rank}(X) - k \le \mathrm{rank}_+(X) - \mathrm{rank}_{\mathbb{B}}(X)$ when
  $X = W \otimes_B H$ of inner dimension $k \le \mathrm{rank}(X)$.
- `Papers.arxiv_2106_04708.rankGapWitness3` and `Matrix.squareSlackMatrix`:
  concrete $\{0, 1\}$-matrices exhibiting $\mathrm{rank}_{\mathbb{B}}(X) = 2 < 3 =
  \mathrm{rank}(X) = \mathrm{rank}_+(X)$ and $\mathrm{rank}(X) = 3 < 4 =
  \mathrm{rank}_{\mathbb{B}}(X) = \mathrm{rank}_+(X)$, together with the joint non-vacuity witness
  `Papers.arxiv_2106_04708.joint_nonvacuity_rankGapWitness3`.
- `Papers.arxiv_2106_04708.probBooleanMulEntryOne`,
  `Papers.arxiv_2106_04708.syntheticFactorProb`,
  `Papers.arxiv_2106_04708.probBooleanMulEntryOne_syntheticFactorProb`,
  `Papers.arxiv_2106_04708.measureReal_booleanMatrixMul_apply_eq_one`, and
  `Papers.arxiv_2106_04708.measureReal_booleanMatrixMul_apply_eq_one_of_syntheticFactorProb`:
  the entrywise probability $1 - (1 - p_W p_H)^k$ of a Bernoulli Boolean matrix product
  $W \otimes_B H$ and its closed-form density inversion $p = \sqrt{1 - (1 - d)^{1/k}}$.
- `Papers.arxiv_2106_04708.flipBooleanMatrix`, `Papers.arxiv_2106_04708.flippedEntryProb`, and
  `Papers.arxiv_2106_04708.measureReal_flipBooleanMatrix_apply_eq_one`: the Bernoulli
  noise-flipping operation $+_f$ and its corrupted entry density $d (1 - p_E) + (1 - d) p_E$.

## Source correspondence

- Section 1 (`main_text.tex:18-20`): `booleanRank`, `booleanRank_one_fin`,
  `booleanRank_lt_rank_rankGapWitness3`, `rank_lt_booleanRank_squareSlackMatrix`.
- Section 4.1 (`\label{generating data}`, `main_text.tex:248-258`): `probBooleanMulEntryOne`,
  `syntheticFactorProb`, `probBooleanMulEntryOne_syntheticFactorProb`,
  `measureReal_booleanMatrixMul_unit_eq_one`, `measureReal_booleanMatrixMul_apply_eq_one`,
  `measureReal_booleanMatrixMul_apply_eq_one_of_syntheticFactorProb`.
- Section 4.3 (`main_text.tex:282-296`): `flipBooleanMatrix`, `isZeroOne_flipBooleanMatrix`,
  `flipBooleanMatrix_flipBooleanMatrix`, `flippedEntryProb`,
  `measureReal_flipBooleanMatrix_unit_eq_one`, `measureReal_flipBooleanMatrix_apply_eq_one`.
- Section 4.4 (`\label{rank difference subsection}`, `main_text.tex:298-311`):
  `booleanRank_map_toReal_le_nonnegRank`, `booleanRank_le_nonnegRank_map_toNNReal`,
  `rank_le_nonnegRank_map_toNNReal`, `rank_sub_le_nonnegRank_sub_booleanRank`,
  `booleanRank_lt_nonnegRank_rankGapWitness3`, `joint_nonvacuity_rankGapWitness3`.
-/

public section

namespace Papers.arxiv_2106_04708

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Frobenius NNReal unitInterval

/-! ### Boolean rank, canonical nonnegative rank, and rank-gap inequalities -/

section Ranks

variable {m n : Type*}

/-- The Boolean rank $\mathrm{rank}_{\mathbb{B}}(X)$ of a real matrix $X$, defined on finite
`{0, 1}`-matrices as the least $k \in \mathbb{N}$ admitting binary factor matrices
$W \in \mathbb{B}^{m \times k}$ and $H \in \mathbb{B}^{k \times n}$ with $X = W \otimes_B H$. -/
noncomputable def booleanRank (X : Matrix m n ℝ) : ℕ :=
  sInf {k : ℕ | ∃ (W : Matrix m (Fin k) ℝ) (H : Matrix (Fin k) n ℝ), IsExactBMFSolution X W H}

theorem booleanRank_def (X : Matrix m n ℝ) :
    booleanRank X =
      sInf {k : ℕ | ∃ (W : Matrix m (Fin k) ℝ) (H : Matrix (Fin k) n ℝ),
        IsExactBMFSolution X W H} := by
  rfl

/-- Reindexing the inner dimension of an exact BMF solution along an equivalence preserves
exactness. -/
private theorem isExactBMFSolution_submatrix_equiv {κ κ' : Type*} (e : κ' ≃ κ)
    {X : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactBMFSolution X W H) :
    IsExactBMFSolution X (W.submatrix id e) (H.submatrix e id) := by
  rw [isExactBMFSolution_def, isBMFFeasible_iff] at h ⊢
  refine ⟨⟨fun i l ↦ h.1.1 i (e l), fun l j ↦ h.1.2 (e l) j⟩, ?_⟩
  rw [h.2]
  classical
  ext i j
  rw [booleanMatrixMul_apply, booleanMatrixMul_apply]
  have heq : (∃ l : κ, W i l = 1 ∧ H l j = 1) ↔
      ∃ l' : κ', W.submatrix id e i l' = 1 ∧ H.submatrix e id l' j = 1 :=
    ⟨fun ⟨l, hW, hH⟩ ↦ ⟨e.symm l, by simpa using hW, by simpa using hH⟩,
      fun ⟨l', hW, hH⟩ ↦ ⟨e l', hW, hH⟩⟩
  simp only [heq]

/-- Any exact BMF factorization of inner dimension `k` bounds `booleanRank X` above by `k`. -/
theorem booleanRank_le_of_isExactBMFSolution
    {X : Matrix m n ℝ} {k : ℕ} {W : Matrix m (Fin k) ℝ} {H : Matrix (Fin k) n ℝ}
    (h : IsExactBMFSolution X W H) :
    booleanRank X ≤ k :=
  Nat.sInf_le ⟨W, H, h⟩

/-- Any exact BMF factorization indexed by a finite type `κ` bounds `booleanRank X` above by
`Fintype.card κ`. -/
theorem booleanRank_le_card_of_isExactBMFSolution {κ : Type*} [Fintype κ]
    {X : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactBMFSolution X W H) :
    booleanRank X ≤ Fintype.card κ :=
  booleanRank_le_of_isExactBMFSolution
    (isExactBMFSolution_submatrix_equiv (Fintype.equivFin κ).symm h)

private theorem isZeroOne_one_matrix (α : Type*) [DecidableEq α] :
    (1 : Matrix α α ℝ).IsZeroOne := by
  intro i j
  by_cases hij : i = j
  · subst hij
    exact Or.inr (Matrix.one_apply_eq i)
  · exact Or.inl (Matrix.one_apply_ne hij)

/-- Every `{0, 1}`-matrix `X : Matrix m n ℝ` admits an exact BMF factorization of inner dimension
`Fintype.card n` via `W = X` and `H = 1`. -/
private theorem exists_isExactBMFSolution_card_right [Fintype n]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    ∃ (W : Matrix m (Fin (Fintype.card n)) ℝ) (H : Matrix (Fin (Fintype.card n)) n ℝ),
      IsExactBMFSolution X W H := by
  classical
  have h1 : (1 : Matrix n n ℝ).IsZeroOne := isZeroOne_one_matrix n
  have hBMF : IsExactBMFSolution X X (1 : Matrix n n ℝ) := by
    rw [isExactBMFSolution_def, isBMFFeasible_iff]
    exact ⟨⟨hX, h1⟩, (booleanMatrixMul_one hX).symm⟩
  let e := (Fintype.equivFin n).symm
  exact ⟨X.submatrix id e, (1 : Matrix n n ℝ).submatrix e id,
    isExactBMFSolution_submatrix_equiv e hBMF⟩

/-- Every `{0, 1}`-matrix `X : Matrix m n ℝ` with finite column index `n` has Boolean rank at most
`Fintype.card n`. -/
theorem booleanRank_le_card_right [Fintype n]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    booleanRank X ≤ Fintype.card n := by
  obtain ⟨W, H, hBMF⟩ := exists_isExactBMFSolution_card_right hX
  exact booleanRank_le_of_isExactBMFSolution hBMF

/-- Every `{0, 1}`-matrix `X : Matrix m n ℝ` with finite row index `m` has Boolean rank at most
`Fintype.card m`. -/
theorem booleanRank_le_card_left [Fintype m]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    booleanRank X ≤ Fintype.card m := by
  classical
  have h1 : (1 : Matrix m m ℝ).IsZeroOne := isZeroOne_one_matrix m
  have hBMF : IsExactBMFSolution X (1 : Matrix m m ℝ) X := by
    rw [isExactBMFSolution_def, isBMFFeasible_iff]
    exact ⟨⟨h1, hX⟩, (one_booleanMatrixMul hX).symm⟩
  exact booleanRank_le_card_of_isExactBMFSolution hBMF

/-- Every `{0, 1}`-matrix `X : Matrix m n ℝ` with finite column index `n` admits an exact BMF
factorization of inner dimension `booleanRank X`. -/
theorem isExactBMFSolution_booleanRank [Finite n]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    ∃ (W : Matrix m (Fin (booleanRank X)) ℝ) (H : Matrix (Fin (booleanRank X)) n ℝ),
      IsExactBMFSolution X W H := by
  cases nonempty_fintype n
  exact Nat.sInf_mem (s := {k : ℕ | ∃ (W : Matrix m (Fin k) ℝ) (H : Matrix (Fin k) n ℝ),
    IsExactBMFSolution X W H}) ⟨Fintype.card n, exists_isExactBMFSolution_card_right hX⟩

/-- `booleanRank X` is the least inner dimension `k` of an exact BMF factorization of a
finite-column `{0, 1}`-matrix `X`. -/
theorem isLeast_booleanRank [Finite n] {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    IsLeast {k : ℕ | ∃ (W : Matrix m (Fin k) ℝ) (H : Matrix (Fin k) n ℝ),
      IsExactBMFSolution X W H} (booleanRank X) :=
  ⟨isExactBMFSolution_booleanRank hX,
    fun _ ⟨_, _, hBMF⟩ ↦ booleanRank_le_of_isExactBMFSolution hBMF⟩

private theorem map_toReal_map_toNNReal_of_isEntrywiseNonneg
    {X : Matrix m n ℝ} (hX : X.IsEntrywiseNonneg) :
    (X.map Real.toNNReal).map NNReal.toReal = X :=
  Matrix.ext fun i j ↦ Real.coe_toNNReal (X i j) (hX i j)

/-- For every nonnegative real matrix `A : Matrix m n ℝ≥0` whose real embedding is a
`{0, 1}`-matrix, its Boolean rank is at most its canonical nonnegative rank `A.nonnegRank`:
$\mathrm{rank}_{\mathbb{B}}(A) \le \mathrm{rank}_+(A)$. -/
theorem booleanRank_map_toReal_le_nonnegRank [Finite n]
    {A : Matrix m n ℝ≥0} (hA : (A.map NNReal.toReal).IsZeroOne) :
    booleanRank (A.map NNReal.toReal) ≤ A.nonnegRank := by
  obtain ⟨W, H, hW, hH, hWH⟩ :=
    (Matrix.nonnegRank_le_iff_exists_real_mul A A.nonnegRank).mp le_rfl
  refine booleanRank_le_of_isExactBMFSolution
    (W := thresholdMatrix 0 W) (H := thresholdMatrix 0 H) ?_
  rw [isExactBMFSolution_def, isBMFFeasible_iff]
  refine ⟨⟨isZeroOne_thresholdMatrix 0 W, isZeroOne_thresholdMatrix 0 H⟩, ?_⟩
  ext i j
  rw [booleanMatrixMul_thresholdMatrix_zero_apply hW hH i j, hWH]
  rcases hA i j with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- For every `{0, 1}`-matrix `X : Matrix m n ℝ` with finite column index `n`, its Boolean rank is
at most its canonical nonnegative rank `(X.map Real.toNNReal).nonnegRank`:
$\mathrm{rank}_{\mathbb{B}}(X) \le \mathrm{rank}_+(X)$. -/
theorem booleanRank_le_nonnegRank_map_toNNReal [Finite n]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    booleanRank X ≤ (X.map Real.toNNReal).nonnegRank := by
  have hmap := map_toReal_map_toNNReal_of_isEntrywiseNonneg (isEntrywiseNonneg_of_isZeroOne hX)
  have h := booleanRank_map_toReal_le_nonnegRank (hmap.symm ▸ hX)
  rwa [hmap] at h

/-- For every entrywise nonnegative matrix `X : Matrix m n ℝ` with finite column index `n`, its
real linear rank is at most its canonical nonnegative rank `(X.map Real.toNNReal).nonnegRank`:
$\mathrm{rank}(X) \le \mathrm{rank}_+(X)$. -/
theorem rank_le_nonnegRank_map_toNNReal [Fintype n]
    {X : Matrix m n ℝ} (hX : X.IsEntrywiseNonneg) :
    X.rank ≤ (X.map Real.toNNReal).nonnegRank := by
  have hmap := map_toReal_map_toNNReal_of_isEntrywiseNonneg hX
  simpa only [hmap] using Matrix.rank_map_toReal_le_nonnegRank (X.map Real.toNNReal)

/-- Rank-gap lower bound in $\mathbb{Z}$: if $X \in \mathbb{B}^{m \times n}$ ($n$ finite) admits an
exact BMF factorization $X = W \otimes_B H$ of inner dimension $k$, then
$(\mathrm{rank}(X) : \mathbb{Z}) - k \le (\mathrm{rank}_+(X) : \mathbb{Z}) -
\mathrm{rank}_{\mathbb{B}}(X)$. -/
theorem intCast_rank_sub_le_nonnegRank_sub_booleanRank [Fintype n]
    {X : Matrix m n ℝ} {k : ℕ} {W : Matrix m (Fin k) ℝ} {H : Matrix (Fin k) n ℝ}
    (hX : X.IsZeroOne) (hBMF : IsExactBMFSolution X W H) :
    (X.rank : ℤ) - k ≤ ((X.map Real.toNNReal).nonnegRank : ℤ) - booleanRank X := by
  have h1 : (booleanRank X : ℤ) ≤ k := by
    exact_mod_cast booleanRank_le_of_isExactBMFSolution hBMF
  have h2 : (X.rank : ℤ) ≤ (X.map Real.toNNReal).nonnegRank := by
    exact_mod_cast rank_le_nonnegRank_map_toNNReal (isEntrywiseNonneg_of_isZeroOne hX)
  linarith

/-- Rank-gap lower bound: if $X \in \mathbb{B}^{m \times n}$ ($n$ finite) is generated as
$X = W \otimes_B H$ with $W \in \mathbb{B}^{m \times k}$, $H \in \mathbb{B}^{k \times n}$, and
$k \le \mathrm{rank}(X)$, then
$\mathrm{rank}(X) - k \le \mathrm{rank}_+(X) - \mathrm{rank}_{\mathbb{B}}(X)$ (with both
differences nonnegative). -/
theorem rank_sub_le_nonnegRank_sub_booleanRank [Fintype n]
    {X : Matrix m n ℝ} {k : ℕ} {W : Matrix m (Fin k) ℝ} {H : Matrix (Fin k) n ℝ}
    (hX : X.IsZeroOne) (hBMF : IsExactBMFSolution X W H) (hk : k ≤ X.rank) :
    X.rank - k ≤ (X.map Real.toNNReal).nonnegRank - booleanRank X := by
  have h1 : booleanRank X ≤ k := booleanRank_le_of_isExactBMFSolution hBMF
  have h2 : X.rank ≤ (X.map Real.toNNReal).nonnegRank :=
    rank_le_nonnegRank_map_toNNReal (isEntrywiseNonneg_of_isZeroOne hX)
  have h3 : booleanRank X ≤ (X.map Real.toNNReal).nonnegRank := h1.trans (hk.trans h2)
  rw [← Int.ofNat_le, Nat.cast_sub hk, Nat.cast_sub h3]
  exact intCast_rank_sub_le_nonnegRank_sub_booleanRank hX hBMF

/-- Fooling-set (isolation-set) lower bound for Boolean rank: if $S \subseteq m \times n$ is an
isolation set of a `{0, 1}`-matrix $X$ with finite column index $n$, then
$|S| \le \mathrm{rank}_{\mathbb{B}}(X)$. -/
theorem card_le_booleanRank_of_isIsolationSet [Finite n]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) {S : Finset (m × n)} (hS : X.IsIsolationSet S) :
    S.card ≤ booleanRank X := by
  rw [Matrix.isIsolationSet_def] at hS
  obtain ⟨W, H, hBMF⟩ := isExactBMFSolution_booleanRank hX
  rw [isExactBMFSolution_def] at hBMF
  have hex : ∀ p : S, ∃ l : Fin (booleanRank X), W p.1.1 l = 1 ∧ H l p.1.2 = 1 := by
    intro p
    have hp1 : booleanMatrixMul W H p.1.1 p.1.2 = 1 := by
      rw [← hBMF.2]
      exact hS.1 p.1 p.2
    exact (booleanMatrixMul_apply_eq_one_iff W H p.1.1 p.1.2).mp hp1
  choose φ hφ using hex
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    by_contra hne
    have hp₁ := hφ p₁
    have hp₂ := hφ p₂
    rw [heq] at hp₁
    have hX12 : X p₁.1.1 p₂.1.2 = 1 := by
      rw [hBMF.2, booleanMatrixMul_apply_eq_one_iff]
      exact ⟨φ p₂, hp₁.1, hp₂.2⟩
    have hX21 : X p₂.1.1 p₁.1.2 = 1 := by
      rw [hBMF.2, booleanMatrixMul_apply_eq_one_iff]
      exact ⟨φ p₂, hp₂.1, hp₁.2⟩
    rcases hS.2 p₁.1 p₁.2 p₂.1 p₂.2 (Subtype.coe_ne_coe.mpr hne) with h0 | h0
    · linarith
    · linarith
  simpa using Fintype.card_le_of_injective φ hφ_inj

/-- The `n × n` identity matrix over `ℝ` satisfies
$\mathrm{rank}(I_n) = \mathrm{rank}_{\mathbb{B}}(I_n) = \mathrm{rank}_+(I_n) = n$. -/
theorem booleanRank_one_fin (n : ℕ) :
    booleanRank (1 : Matrix (Fin n) (Fin n) ℝ) = n ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ).map Real.toNNReal).nonnegRank = n ∧
      (1 : Matrix (Fin n) (Fin n) ℝ).rank = booleanRank (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h1_zo : (1 : Matrix (Fin n) (Fin n) ℝ).IsZeroOne := isZeroOne_one_matrix (Fin n)
  have hrank : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have hmap_one :
      (1 : Matrix (Fin n) (Fin n) ℝ).map Real.toNNReal = (1 : Matrix (Fin n) (Fin n) ℝ≥0) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  have hnn : ((1 : Matrix (Fin n) (Fin n) ℝ).map Real.toNNReal).nonnegRank = n := by
    rw [hmap_one, Matrix.nonnegRank_one_fin]
  let S : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n ↦ (i, i)
  have hiso : (1 : Matrix (Fin n) (Fin n) ℝ).IsIsolationSet S := by
    rw [Matrix.isIsolationSet_def]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Matrix.one_apply_eq i
    · intro p₁ hp₁ p₂ hp₂ hne
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
      have hij : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext h h)
      exact Or.inl (Matrix.one_apply_ne hij)
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ (Prod.ext_iff.mp h).1), Finset.card_univ,
      Fintype.card_fin]
  have hb_ge : n ≤ booleanRank (1 : Matrix (Fin n) (Fin n) ℝ) :=
    hS_card.symm.trans_le (card_le_booleanRank_of_isIsolationSet h1_zo hiso)
  have hb_le : booleanRank (1 : Matrix (Fin n) (Fin n) ℝ) ≤ n :=
    (booleanRank_le_card_right h1_zo).trans_eq (Fintype.card_fin n)
  have hb : booleanRank (1 : Matrix (Fin n) (Fin n) ℝ) = n := le_antisymm hb_le hb_ge
  exact ⟨hb, hnn, hrank.trans hb.symm⟩

end Ranks

/-! ### Concrete rank-separation and joint non-vacuity witnesses -/

section SeparationWitnesses

/-- Concrete `3 × 3` `{0, 1}`-matrix witnessing a strict gap
$\mathrm{rank}_{\mathbb{B}}(X) = 2 < 3 = \mathrm{rank}(X) = \mathrm{rank}_+(X)$. -/
def rankGapWitness3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 0, 1], ![1, 1, 1]]

theorem rankGapWitness3_def :
    rankGapWitness3 = Matrix.of ![![1, 1, 0], ![1, 0, 1], ![1, 1, 1]] := by
  rfl

/-- Left `3 × 2` Boolean factor for `rankGapWitness3`. -/
def rankGapWitness3W : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 1]]

theorem rankGapWitness3W_def :
    rankGapWitness3W = Matrix.of ![![1, 0], ![0, 1], ![1, 1]] := by
  rfl

/-- Right `2 × 3` Boolean factor for `rankGapWitness3`. -/
def rankGapWitness3H : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 0, 1]]

theorem rankGapWitness3H_def :
    rankGapWitness3H = Matrix.of ![![1, 1, 0], ![1, 0, 1]] := by
  rfl

/-- `rankGapWitness3` is a `{0, 1}`-matrix. -/
theorem rankGapWitness3_isZeroOne : rankGapWitness3.IsZeroOne := by
  intro i j
  rw [rankGapWitness3_def]
  fin_cases i <;> fin_cases j <;> simp

private theorem rankGapWitness3W_isZeroOne : rankGapWitness3W.IsZeroOne := by
  intro i l
  rw [rankGapWitness3W_def]
  fin_cases i <;> fin_cases l <;> simp

private theorem rankGapWitness3H_isZeroOne : rankGapWitness3H.IsZeroOne := by
  intro l j
  rw [rankGapWitness3H_def]
  fin_cases l <;> fin_cases j <;> simp

/-- `(rankGapWitness3W, rankGapWitness3H)` is an exact rank-`2` BMF factorization of
`rankGapWitness3`. -/
theorem isExactBMFSolution_rankGapWitness3 :
    IsExactBMFSolution rankGapWitness3 rankGapWitness3W rankGapWitness3H := by
  rw [isExactBMFSolution_def, isBMFFeasible_iff]
  refine ⟨⟨rankGapWitness3W_isZeroOne, rankGapWitness3H_isZeroOne⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change rankGapWitness3 0 0 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 0 0
    symm
    rw [show rankGapWitness3 0 0 = 1 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_one_iff]
    exact ⟨0, by simp [rankGapWitness3W_def], by simp [rankGapWitness3H_def]⟩
  · change rankGapWitness3 0 1 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 0 1
    symm
    rw [show rankGapWitness3 0 1 = 1 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_one_iff]
    exact ⟨0, by simp [rankGapWitness3W_def], by simp [rankGapWitness3H_def]⟩
  · change rankGapWitness3 0 2 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 0 2
    symm
    rw [show rankGapWitness3 0 2 = 0 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_zero_iff]
    intro l
    fin_cases l <;> simp [rankGapWitness3W_def, rankGapWitness3H_def]
  · change rankGapWitness3 1 0 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 1 0
    symm
    rw [show rankGapWitness3 1 0 = 1 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_one_iff]
    exact ⟨1, by simp [rankGapWitness3W_def], by simp [rankGapWitness3H_def]⟩
  · change rankGapWitness3 1 1 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 1 1
    symm
    rw [show rankGapWitness3 1 1 = 0 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_zero_iff]
    intro l
    fin_cases l <;> simp [rankGapWitness3W_def, rankGapWitness3H_def]
  · change rankGapWitness3 1 2 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 1 2
    symm
    rw [show rankGapWitness3 1 2 = 1 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_one_iff]
    exact ⟨1, by simp [rankGapWitness3W_def], by simp [rankGapWitness3H_def]⟩
  · change rankGapWitness3 2 0 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 2 0
    symm
    rw [show rankGapWitness3 2 0 = 1 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_one_iff]
    exact ⟨0, by simp [rankGapWitness3W_def], by simp [rankGapWitness3H_def]⟩
  · change rankGapWitness3 2 1 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 2 1
    symm
    rw [show rankGapWitness3 2 1 = 1 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_one_iff]
    exact ⟨0, by simp [rankGapWitness3W_def], by simp [rankGapWitness3H_def]⟩
  · change rankGapWitness3 2 2 = booleanMatrixMul rankGapWitness3W rankGapWitness3H 2 2
    symm
    rw [show rankGapWitness3 2 2 = 1 by simp [rankGapWitness3_def],
      booleanMatrixMul_apply_eq_one_iff]
    exact ⟨1, by simp [rankGapWitness3W_def], by simp [rankGapWitness3H_def]⟩

/-- The Boolean rank of `rankGapWitness3` equals `2`. -/
theorem booleanRank_rankGapWitness3 : booleanRank rankGapWitness3 = 2 := by
  have hle : booleanRank rankGapWitness3 ≤ 2 :=
    booleanRank_le_of_isExactBMFSolution isExactBMFSolution_rankGapWitness3
  let S : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}
  have hiso : rankGapWitness3.IsIsolationSet S := by
    rw [Matrix.isIsolationSet_def]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · simp [rankGapWitness3_def]
      · rw [Finset.mem_singleton.mp hp']
        simp [rankGapWitness3_def]
    · intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
        rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
      · exact False.elim (hne rfl)
      · rw [Finset.mem_singleton.mp hp₂']
        exact Or.inl (by simp [rankGapWitness3_def])
      · rw [Finset.mem_singleton.mp hp₁']
        exact Or.inr (by simp [rankGapWitness3_def])
      · rw [Finset.mem_singleton.mp hp₁', Finset.mem_singleton.mp hp₂'] at hne
        exact False.elim (hne rfl)
  have hcard : S.card = 2 := by decide
  have hge : 2 ≤ booleanRank rankGapWitness3 :=
    hcard.symm.trans_le (card_le_booleanRank_of_isIsolationSet rankGapWitness3_isZeroOne hiso)
  exact le_antisymm hle hge

/-- The real linear rank of `rankGapWitness3` equals `3`. -/
theorem rank_rankGapWitness3 : rankGapWitness3.rank = 3 := by
  rw [rankGapWitness3.rank_eq_finrank_span_row]
  have hli : LinearIndependent ℝ rankGapWitness3.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.row_apply, rankGapWitness3_def] at h0 h1 h2
    norm_num at h0 h1 h2
    intro i
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · change c 2 = 0; linarith
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- The canonical nonnegative rank of `rankGapWitness3` equals `3`. -/
theorem nonnegRank_rankGapWitness3 : (rankGapWitness3.map Real.toNNReal).nonnegRank = 3 := by
  have hge : 3 ≤ (rankGapWitness3.map Real.toNNReal).nonnegRank :=
    rank_rankGapWitness3.symm.trans_le
      (rank_le_nonnegRank_map_toNNReal (isEntrywiseNonneg_of_isZeroOne rankGapWitness3_isZeroOne))
  have hle : (rankGapWitness3.map Real.toNNReal).nonnegRank ≤ 3 :=
    (Matrix.nonnegRank_le_card_right _).trans_eq (Fintype.card_fin 3)
  exact le_antisymm hle hge

/-- Concrete separation $\mathrm{rank}_{\mathbb{B}}(X) < \mathrm{rank}(X)$: `rankGapWitness3` has
Boolean rank strictly smaller than its real rank (`2 < 3`). -/
theorem booleanRank_lt_rank_rankGapWitness3 :
    booleanRank rankGapWitness3 < rankGapWitness3.rank := by
  rw [booleanRank_rankGapWitness3, rank_rankGapWitness3]
  omega

/-- Concrete separation $\mathrm{rank}_{\mathbb{B}}(X) < \mathrm{rank}_+(X)$: `rankGapWitness3` has
Boolean rank strictly smaller than its nonnegative rank (`2 < 3`). -/
theorem booleanRank_lt_nonnegRank_rankGapWitness3 :
    booleanRank rankGapWitness3 < (rankGapWitness3.map Real.toNNReal).nonnegRank := by
  rw [booleanRank_rankGapWitness3, nonnegRank_rankGapWitness3]
  omega

/-- The real embedding of the canonical `4 × 4` unit-square slack matrix
`Matrix.squareSlackMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_squareSlackMatrix_map_toReal :
    (Matrix.squareSlackMatrix.map NNReal.toReal).IsZeroOne := by
  intro i j
  rw [Matrix.map_apply, Matrix.squareSlackMatrix_apply]
  split_ifs <;> simp

/-- The Boolean rank of the real `4 × 4` unit-square slack matrix equals `4`. -/
theorem booleanRank_squareSlackMatrix_map_toReal :
    booleanRank (Matrix.squareSlackMatrix.map NNReal.toReal) = 4 := by
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.image fun i : Fin 4 ↦ (i, i)
  have hiso : (Matrix.squareSlackMatrix.map NNReal.toReal).IsIsolationSet S := by
    rw [Matrix.isIsolationSet_def]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      simp [Matrix.squareSlackMatrix_apply]
    · intro p₁ hp₁ p₂ hp₂ hne
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext h h)
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Matrix.squareSlackMatrix_apply]
  have hS_card : S.card = 4 := by decide
  have hge : 4 ≤ booleanRank (Matrix.squareSlackMatrix.map NNReal.toReal) :=
    hS_card.symm.trans_le
      (card_le_booleanRank_of_isIsolationSet isZeroOne_squareSlackMatrix_map_toReal hiso)
  have hle : booleanRank (Matrix.squareSlackMatrix.map NNReal.toReal) ≤ 4 :=
    (booleanRank_le_card_right isZeroOne_squareSlackMatrix_map_toReal).trans_eq (Fintype.card_fin 4)
  exact le_antisymm hle hge

/-- Concrete separation $\mathrm{rank}(X) < \mathrm{rank}_{\mathbb{B}}(X) = \mathrm{rank}_+(X)$:
the canonical `4 × 4` unit-square slack matrix has real rank `3` strictly smaller than its
Boolean rank `4` and nonnegative rank `4`. -/
theorem rank_lt_booleanRank_squareSlackMatrix :
    (Matrix.squareSlackMatrix.map NNReal.toReal).rank <
        booleanRank (Matrix.squareSlackMatrix.map NNReal.toReal) ∧
      booleanRank (Matrix.squareSlackMatrix.map NNReal.toReal) =
        Matrix.squareSlackMatrix.nonnegRank := by
  rw [Matrix.rank_map_toReal_squareSlackMatrix, booleanRank_squareSlackMatrix_map_toReal,
    Matrix.nonnegRank_squareSlackMatrix]
  exact ⟨by omega, rfl⟩

/-- Joint non-vacuity witness on the rank-gap matrix `rankGapWitness3`: simultaneously witnesses
strict rank gap $\mathrm{rank}_{\mathbb{B}}(X) < \mathrm{rank}_+(X)$, an exact rank-`2` BMF
solution $(W_0, H_0)$, the induced exact NAO solution $(W_0 H_0, W_0, H_0)$, grid-search
Booleanization optimality on `booleanizationGrid` recovering an exact BMF solution, and monotonic
convergence of the BANMF objective trajectory from `banmfInit`. -/
theorem joint_nonvacuity_rankGapWitness3 :
    ∃ (W₀ : Matrix (Fin 3) (Fin 2) ℝ) (H₀ : Matrix (Fin 2) (Fin 3) ℝ) (δW δH L : ℝ),
      booleanRank rankGapWitness3 < (rankGapWitness3.map Real.toNNReal).nonnegRank ∧
      IsExactBMFSolution rankGapWitness3 W₀ H₀ ∧
      IsExactNAOSolution rankGapWitness3 (W₀ * H₀) W₀ H₀ ∧
      IsGridBooleanizationOptimal rankGapWitness3 W₀ H₀
        (booleanizationGrid W₀ 2) (booleanizationGrid H₀ 2) δW δH ∧
      IsExactBMFSolution rankGapWitness3 (thresholdMatrix δW W₀) (thresholdMatrix δH H₀) ∧
      Antitone (fun t : ℕ ↦
        naoObjective (banmfIter rankGapWitness3 (banmfInit rankGapWitness3 W₀ H₀) t).1
          (banmfIter rankGapWitness3 (banmfInit rankGapWitness3 W₀ H₀) t).2.1
          (banmfIter rankGapWitness3 (banmfInit rankGapWitness3 W₀ H₀) t).2.2) ∧
      0 ≤ L ∧ Tendsto (fun t : ℕ ↦
        naoObjective (banmfIter rankGapWitness3 (banmfInit rankGapWitness3 W₀ H₀) t).1
          (banmfIter rankGapWitness3 (banmfInit rankGapWitness3 W₀ H₀) t).2.1
          (banmfIter rankGapWitness3 (banmfInit rankGapWitness3 W₀ H₀) t).2.2)
        atTop (𝓝 L) := by
  let W₀ := rankGapWitness3W
  let H₀ := rankGapWitness3H
  have hBMF : IsExactBMFSolution rankGapWitness3 W₀ H₀ := isExactBMFSolution_rankGapWitness3
  have hNAO : IsExactNAOSolution rankGapWitness3 (W₀ * H₀) W₀ H₀ :=
    (isExactNAOSolution_mul_of_isExactBMFSolution hBMF).2
  have hW₀_nn : W₀.IsEntrywiseNonneg := isEntrywiseNonneg_of_isZeroOne rankGapWitness3W_isZeroOne
  have hH₀_nn : H₀.IsEntrywiseNonneg := isEntrywiseNonneg_of_isZeroOne rankGapWitness3H_isZeroOne
  have h12 : 1 ≤ (2 : ℕ) := by decide
  have h0W : (0 : ℝ) ∈ booleanizationGrid W₀ 2 :=
    zero_mem_booleanizationGrid hW₀_nn (i₀ := 0) (j₀ := 1) (by simp [W₀, rankGapWitness3W_def]) h12
  have h0H : (0 : ℝ) ∈ booleanizationGrid H₀ 2 :=
    zero_mem_booleanizationGrid hH₀_nn (i₀ := 0) (j₀ := 2) (by simp [H₀, rankGapWitness3H_def]) h12
  obtain ⟨δW, δH, hopt⟩ :=
    exists_isGridBooleanizationOptimal rankGapWitness3 W₀ H₀
      (booleanizationGrid_nonempty W₀ h12) (booleanizationGrid_nonempty H₀ h12)
  have hBMF_thresh :
      IsExactBMFSolution rankGapWitness3 (thresholdMatrix δW W₀) (thresholdMatrix δH H₀) :=
    isExactBMFSolution_of_isGridBooleanizationOptimal rankGapWitness3_isZeroOne hNAO h0W h0H hopt
  have hinit : IsNAOFeasible rankGapWitness3
      (banmfInit rankGapWitness3 W₀ H₀).1
      (banmfInit rankGapWitness3 W₀ H₀).2.1
      (banmfInit rankGapWitness3 W₀ H₀).2.2 :=
    isNAOFeasible_banmfInit rankGapWitness3 hW₀_nn hH₀_nn
  obtain ⟨L, hL0, hL_tendsto⟩ := tendsto_naoObjective_banmfIter rankGapWitness3_isZeroOne hinit
  exact ⟨W₀, H₀, δW, δH, L, booleanRank_lt_nonnegRank_rankGapWitness3, hBMF, hNAO, hopt,
    hBMF_thresh, antitone_naoObjective_banmfIter rankGapWitness3_isZeroOne hinit, hL0, hL_tendsto⟩

end SeparationWitnesses

/-! ### Synthetic Boolean matrix probability and density inversion -/

section SyntheticData

/-- Entrywise probability $1 - (1 - p_W p_H)^k$ that an entry of a rank-$k$ Boolean matrix product
$W \otimes_B H$ equals $1$ when entries of $W$ and $H$ are independent Bernoulli random variables
with parameters $p_W$ and $p_H$. -/
def probBooleanMulEntryOne (pW pH : ℝ) (k : ℕ) : ℝ :=
  1 - (1 - pW * pH) ^ k

theorem probBooleanMulEntryOne_def (pW pH : ℝ) (k : ℕ) :
    probBooleanMulEntryOne pW pH k = 1 - (1 - pW * pH) ^ k := by
  rfl

/-- When $p_W, p_H \in [0, 1]$, the Boolean product entry probability `probBooleanMulEntryOne`
lies in $[0, 1]$. -/
theorem probBooleanMulEntryOne_mem_Icc {pW pH : ℝ} (hpW0 : 0 ≤ pW) (hpW1 : pW ≤ 1)
    (hpH0 : 0 ≤ pH) (hpH1 : pH ≤ 1) (k : ℕ) :
    0 ≤ probBooleanMulEntryOne pW pH k ∧ probBooleanMulEntryOne pW pH k ≤ 1 := by
  rw [probBooleanMulEntryOne_def]
  have hprod0 : 0 ≤ pW * pH := mul_nonneg hpW0 hpH0
  have hprod1 : pW * pH ≤ 1 := by
    calc
      pW * pH ≤ 1 * 1 := mul_le_mul hpW1 hpH1 hpH0 zero_le_one
      _ = 1 := mul_one 1
  have hpow0 : 0 ≤ (1 - pW * pH) ^ k := pow_nonneg (by linarith) k
  have hpow1 : (1 - pW * pH) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Inverted Bernoulli parameter $p = \sqrt{1 - (1 - d)^{1/k}}$ for generating symmetric-density
factors $W, H \sim \mathrm{Bernoulli}(p)$ whose Boolean product $W \otimes_B H$ has target entry
density $d$. -/
noncomputable def syntheticFactorProb (d : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (1 - (1 - d) ^ ((1 : ℝ) / k))

theorem syntheticFactorProb_def (d : ℝ) (k : ℕ) :
    syntheticFactorProb d k = Real.sqrt (1 - (1 - d) ^ ((1 : ℝ) / k)) := by
  rfl

/-- For any target density $d \in [0, 1]$ and any $k \in \mathbb{N}$, `syntheticFactorProb d k`
lies in $[0, 1]$. -/
theorem syntheticFactorProb_mem_Icc {d : ℝ} {k : ℕ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ syntheticFactorProb d k ∧ syntheticFactorProb d k ≤ 1 := by
  rw [syntheticFactorProb_def]
  have hrpow0 : 0 ≤ (1 - d) ^ ((1 : ℝ) / k) := Real.rpow_nonneg (by linarith) _
  have hrpow1 : (1 - d) ^ ((1 : ℝ) / k) ≤ 1 :=
    (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans_eq (Real.one_rpow _)
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith)⟩

/-- Density inversion identity: for any desired density $d \in [0, 1]$ and latent rank $k \ge 1$,
setting $p_W = p_H = \sqrt{1 - (1 - d)^{1/k}}$ in `probBooleanMulEntryOne` recovers $d$ exactly. -/
theorem probBooleanMulEntryOne_syntheticFactorProb {d : ℝ} {k : ℕ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hk : 1 ≤ k) :
    probBooleanMulEntryOne (syntheticFactorProb d k) (syntheticFactorProb d k) k = d := by
  rw [probBooleanMulEntryOne_def, syntheticFactorProb_def]
  have hrpow1 : (1 - d) ^ ((1 : ℝ) / k) ≤ 1 :=
    (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans_eq (Real.one_rpow _)
  have hsq : Real.sqrt (1 - (1 - d) ^ ((1 : ℝ) / k)) *
      Real.sqrt (1 - (1 - d) ^ ((1 : ℝ) / k)) = 1 - (1 - d) ^ ((1 : ℝ) / k) :=
    Real.mul_self_sqrt (by linarith)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsq, show 1 - (1 - (1 - d) ^ ((1 : ℝ) / k)) = (1 - d) ^ ((1 : ℝ) / k) by ring,
    ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hk_ne, Real.rpow_one]
  ring

private theorem measureReal_bernoulli_preimage_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {p : unitInterval}
    (hZ : HasLaw Z (bernoulliMeasure (1 : ℝ) 0 p) P) :
    P.real (Z ⁻¹' {(1 : ℝ)}) = p := by
  have hm : MeasurableSet ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton (1 : ℝ)
  have hlaw := hZ.measureReal_eq (p := fun x : ℝ ↦ x = 1) hm
  change P.real {ω | Z ω = 1} = p
  rw [hlaw]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p hm (Set.mem_singleton (1 : ℝ)) (by simp)

private theorem measureReal_booleanMatrixMul_unit_eq_zero :
    ∀ {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W H : Fin k → Ω → ℝ} {pW pH : unitInterval},
      iIndepFun (Sum.elim W H) P →
      (∀ l : Fin k, HasLaw (W l) (bernoulliMeasure (1 : ℝ) 0 pW) P) →
      (∀ l : Fin k, HasLaw (H l) (bernoulliMeasure (1 : ℝ) 0 pH) P) →
      P.real {ω | booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W l ω)
        (Matrix.of fun l (_ : Unit) ↦ H l ω) () () = 0} =
        (1 - (pW : ℝ) * (pH : ℝ)) ^ k
  | 0, Ω, _, P, _, W, H, pW, pH, _, _, _ => by
      have heq : {ω : Ω | booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W l ω)
          (Matrix.of fun l (_ : Unit) ↦ H l ω) () () = 0} = Set.univ := by
        ext ω
        simp [booleanMatrixMul_apply_eq_zero_iff]
      rw [heq, pow_zero, probReal_univ]
  | k + 1, Ω, _, P, _, W, H, pW, pH, hindep, hW, hH => by
      let Z : Fin (k + 1) ⊕ Fin (k + 1) → Ω → ℝ := Sum.elim W H
      have hZ_meas : ∀ i, AEMeasurable (Z i) P := by
        rintro (l | l)
        · exact (hW l).aemeasurable
        · exact (hH l).aemeasurable
      let S : Finset (Fin (k + 1) ⊕ Fin (k + 1)) := {Sum.inl 0, Sum.inr 0}
      let T : Finset (Fin (k + 1) ⊕ Fin (k + 1)) :=
        (Finset.univ.image fun l : Fin k ↦ Sum.inl l.succ) ∪
          (Finset.univ.image fun l : Fin k ↦ Sum.inr l.succ)
      have hST : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro x hxS hxT
        rcases Finset.mem_insert.mp hxS with rfl | hxS'
        · simp [T] at hxT
        · rw [Finset.mem_singleton.mp hxS'] at hxT
          simp [T] at hxT
      have hind_ST : IndepFun (fun ω (i : S) ↦ Z i.1 ω) (fun ω (i : T) ↦ Z i.1 ω) P :=
        hindep.indepFun_finset₀ S T hST hZ_meas
      have hw0S : Sum.inl (0 : Fin (k + 1)) ∈ S := by simp [S]
      have hh0S : Sum.inr (0 : Fin (k + 1)) ∈ S := by simp [S]
      have hwT : ∀ l : Fin k, Sum.inl l.succ ∈ T := fun l ↦ by simp [T]
      have hhT : ∀ l : Fin k, Sum.inr l.succ ∈ T := fun l ↦ by simp [T]
      have hm1 : MeasurableSet ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton (1 : ℝ)
      let A_S : Set (S → ℝ) :=
        (((fun u : S → ℝ ↦ u ⟨Sum.inl 0, hw0S⟩) ⁻¹' {(1 : ℝ)}) ∩
          ((fun u : S → ℝ ↦ u ⟨Sum.inr 0, hh0S⟩) ⁻¹' {(1 : ℝ)}))ᶜ
      let A_T : Set (T → ℝ) :=
        ⋂ l : Fin k, (((fun v : T → ℝ ↦ v ⟨Sum.inl l.succ, hwT l⟩) ⁻¹' {(1 : ℝ)}) ∩
          ((fun v : T → ℝ ↦ v ⟨Sum.inr l.succ, hhT l⟩) ⁻¹' {(1 : ℝ)}))ᶜ
      have hAS_meas : MeasurableSet A_S := by
        have h1 : MeasurableSet ((fun u : S → ℝ ↦ u ⟨Sum.inl 0, hw0S⟩) ⁻¹' {(1 : ℝ)}) :=
          (by fun_prop : Measurable fun u : S → ℝ ↦ u ⟨Sum.inl 0, hw0S⟩) hm1
        have h2 : MeasurableSet ((fun u : S → ℝ ↦ u ⟨Sum.inr 0, hh0S⟩) ⁻¹' {(1 : ℝ)}) :=
          (by fun_prop : Measurable fun u : S → ℝ ↦ u ⟨Sum.inr 0, hh0S⟩) hm1
        exact (h1.inter h2).compl
      have hAT_meas : MeasurableSet A_T := by
        refine MeasurableSet.iInter fun l ↦ ?_
        have h1 : MeasurableSet ((fun v : T → ℝ ↦ v ⟨Sum.inl l.succ, hwT l⟩) ⁻¹' {(1 : ℝ)}) :=
          (by fun_prop : Measurable fun v : T → ℝ ↦ v ⟨Sum.inl l.succ, hwT l⟩) hm1
        have h2 : MeasurableSet ((fun v : T → ℝ ↦ v ⟨Sum.inr l.succ, hhT l⟩) ⁻¹' {(1 : ℝ)}) :=
          (by fun_prop : Measurable fun v : T → ℝ ↦ v ⟨Sum.inr l.succ, hhT l⟩) hm1
        exact (h1.inter h2).compl
      let E₀ : Set Ω := (fun ω (i : S) ↦ Z i.1 ω) ⁻¹' A_S
      let E_tail : Set Ω := (fun ω (i : T) ↦ Z i.1 ω) ⁻¹' A_T
      have hsplit : {ω : Ω | booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W l ω)
          (Matrix.of fun l (_ : Unit) ↦ H l ω) () () = 0} = E₀ ∩ E_tail := by
        ext ω
        simp only [Set.mem_ofPred_eq, booleanMatrixMul_apply_eq_zero_iff, Matrix.of_apply,
          Fin.forall_fin_succ, Set.mem_inter_iff, E₀, E_tail, Set.mem_preimage, A_S, A_T,
          Set.mem_compl_iff, Set.mem_iInter, Set.mem_singleton_iff, Z, Sum.elim_inl, Sum.elim_inr]
      have hmul_meas : P (E₀ ∩ E_tail) = P E₀ * P E_tail :=
        hind_ST.measure_inter_preimage_eq_mul A_S A_T hAS_meas hAT_meas
      have hmul_real : P.real (E₀ ∩ E_tail) = P.real E₀ * P.real E_tail := by
        rw [Measure.real_def, Measure.real_def, Measure.real_def, hmul_meas, ENNReal.toReal_mul]
      have hE₀_real : P.real E₀ = 1 - (pW : ℝ) * (pH : ℝ) := by
        let B₀ : Set Ω := (W 0 ⁻¹' {(1 : ℝ)}) ∩ (H 0 ⁻¹' {(1 : ℝ)})
        have hE₀_eq : E₀ = B₀ᶜ := rfl
        have hB₀_null : NullMeasurableSet B₀ P :=
          ((hW 0).aemeasurable.nullMeasurable hm1).inter
            ((hH 0).aemeasurable.nullMeasurable hm1)
        have hind0 : W 0 ⟂ᵢ[P] H 0 :=
          hindep.indepFun (i := Sum.inl 0) (j := Sum.inr 0) Sum.inl_ne_inr
        have hB₀_meas : P B₀ = P (W 0 ⁻¹' {(1 : ℝ)}) * P (H 0 ⁻¹' {(1 : ℝ)}) :=
          hind0.measure_inter_preimage_eq_mul {(1 : ℝ)} {(1 : ℝ)} hm1 hm1
        have hB₀_real : P.real B₀ = (pW : ℝ) * (pH : ℝ) := by
          rw [Measure.real_def, hB₀_meas, ENNReal.toReal_mul, ← Measure.real_def,
            ← Measure.real_def, measureReal_bernoulli_preimage_one (hW 0),
            measureReal_bernoulli_preimage_one (hH 0)]
        rw [hE₀_eq, probReal_compl_eq_one_sub₀ hB₀_null, hB₀_real]
      let g : Fin k ⊕ Fin k → Fin (k + 1) ⊕ Fin (k + 1) := Sum.map Fin.succ Fin.succ
      have hg_inj : Function.Injective g :=
        Sum.map_injective.mpr ⟨Fin.succ_injective _, Fin.succ_injective _⟩
      have hind_tail : iIndepFun (Sum.elim (fun l : Fin k ↦ W l.succ)
          (fun l : Fin k ↦ H l.succ)) P := by
        have hpre := hindep.precomp hg_inj
        convert hpre using 1
        ext x
        rcases x with l | l <;> rfl
      have hE_tail_eq : E_tail = {ω : Ω | booleanMatrixMul
          (Matrix.of fun (_ : Unit) (l : Fin k) ↦ W l.succ ω)
          (Matrix.of fun (l : Fin k) (_ : Unit) ↦ H l.succ ω) () () = 0} := by
        ext ω
        simp only [E_tail, A_T, Z, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_inter_iff, Set.mem_singleton_iff, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq,
          booleanMatrixMul_apply_eq_zero_iff, Matrix.of_apply]
      have hE_tail_real : P.real E_tail = (1 - (pW : ℝ) * (pH : ℝ)) ^ k := by
        rw [hE_tail_eq]
        exact measureReal_booleanMatrixMul_unit_eq_zero hind_tail
          (fun l ↦ hW l.succ) (fun l ↦ hH l.succ)
      rw [hsplit, hmul_real, hE₀_real, hE_tail_real, pow_succ']

/-- Probabilistic derivation of the synthetic Boolean matrix entry density: if
$W_l \sim \mathrm{Bernoulli}(p_W)$ and $H_l \sim \mathrm{Bernoulli}(p_H)$ ($l \in \mathrm{Fin}\ k$)
are mutually independent random variables on $(\Omega, P)$, then the single entry of their Boolean
matrix product $W \otimes_B H$ equals $1$ with probability $1 - (1 - p_W p_H)^k$. -/
theorem measureReal_booleanMatrixMul_unit_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {W H : Fin k → Ω → ℝ} {pW pH : unitInterval}
    (hindep : iIndepFun (Sum.elim W H) P)
    (hW : ∀ l : Fin k, HasLaw (W l) (bernoulliMeasure (1 : ℝ) 0 pW) P)
    (hH : ∀ l : Fin k, HasLaw (H l) (bernoulliMeasure (1 : ℝ) 0 pH) P) :
    P.real {ω | booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W l ω)
      (Matrix.of fun l (_ : Unit) ↦ H l ω) () () = 1} =
      probBooleanMulEntryOne pW pH k := by
  let E₁ : Set Ω := {ω | booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W l ω)
    (Matrix.of fun l (_ : Unit) ↦ H l ω) () () = 1}
  let E₀ : Set Ω := {ω | booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W l ω)
    (Matrix.of fun l (_ : Unit) ↦ H l ω) () () = 0}
  have hE₁_eq_union : E₁ = ⋃ l : Fin k, (W l ⁻¹' {(1 : ℝ)}) ∩ (H l ⁻¹' {(1 : ℝ)}) := by
    ext ω
    simp [E₁, booleanMatrixMul_apply_eq_one_iff]
  have hE₁_null : NullMeasurableSet E₁ P := by
    rw [hE₁_eq_union]
    refine NullMeasurableSet.iUnion fun l ↦ ?_
    exact ((hW l).aemeasurable.nullMeasurable (measurableSet_singleton (1 : ℝ))).inter
      ((hH l).aemeasurable.nullMeasurable (measurableSet_singleton (1 : ℝ)))
  have hcompl : E₁ᶜ = E₀ := by
    ext ω
    simp only [E₁, E₀, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rcases isZeroOne_booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W l ω)
      (Matrix.of fun l (_ : Unit) ↦ H l ω) () () with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum : P.real E₀ = 1 - P.real E₁ := by
    rw [← hcompl]
    exact probReal_compl_eq_one_sub₀ hE₁_null
  have h0 := measureReal_booleanMatrixMul_unit_eq_zero hindep hW hH
  change P.real E₁ = probBooleanMulEntryOne pW pH k
  rw [probBooleanMulEntryOne_def]
  change P.real E₀ = (1 - (pW : ℝ) * (pH : ℝ)) ^ k at h0
  linarith

/-- Matrix-entry corollary for random Boolean matrices $W(\omega) \in \mathbb{R}^{m \times k}$ and
$H(\omega) \in \mathbb{R}^{k \times n}$: for any entry $(i, j)$, if the row entries $W_{il}$ and
column entries $H_{lj}$ are mutually independent $\mathrm{Bernoulli}(p_W)$ and
$\mathrm{Bernoulli}(p_H)$ random variables, then
$P((W \otimes_B H)_{ij} = 1) = 1 - (1 - p_W p_H)^k$. -/
theorem measureReal_booleanMatrixMul_apply_eq_one
    {Ω m n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {W : Ω → Matrix m (Fin k) ℝ} {H : Ω → Matrix (Fin k) n ℝ}
    {i : m} {j : n} {pW pH : unitInterval}
    (hindep : iIndepFun (Sum.elim (fun l ω ↦ W ω i l) (fun l ω ↦ H ω l j)) P)
    (hW : ∀ l : Fin k, HasLaw (fun ω ↦ W ω i l) (bernoulliMeasure (1 : ℝ) 0 pW) P)
    (hH : ∀ l : Fin k, HasLaw (fun ω ↦ H ω l j) (bernoulliMeasure (1 : ℝ) 0 pH) P) :
    P.real {ω | booleanMatrixMul (W ω) (H ω) i j = 1} = probBooleanMulEntryOne pW pH k := by
  have heq : {ω | booleanMatrixMul (W ω) (H ω) i j = 1} =
      {ω | booleanMatrixMul (Matrix.of fun (_ : Unit) l ↦ W ω i l)
        (Matrix.of fun l (_ : Unit) ↦ H ω l j) () () = 1} := by
    ext ω
    simp [booleanMatrixMul_apply_eq_one_iff]
  rw [heq]
  exact measureReal_booleanMatrixMul_unit_eq_one hindep hW hH

/-- End-to-end probabilistic density calibration for synthetic Boolean matrix generation:
for any desired entry density $d \in [0, 1]$ and latent rank $k \ge 1$, setting both factor
Bernoulli parameters to $p = \sqrt{1 - (1 - d)^{1/k}}$ yields
$P((W \otimes_B H)_{ij} = 1) = d$. -/
theorem measureReal_booleanMatrixMul_apply_eq_one_of_syntheticFactorProb
    {Ω m n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {W : Ω → Matrix m (Fin k) ℝ} {H : Ω → Matrix (Fin k) n ℝ}
    {i : m} {j : n} {d : unitInterval} (hk : 1 ≤ k)
    (hindep : iIndepFun (Sum.elim (fun l ω ↦ W ω i l) (fun l ω ↦ H ω l j)) P)
    (hW : ∀ l : Fin k, HasLaw (fun ω ↦ W ω i l)
      (bernoulliMeasure (1 : ℝ) 0
        ⟨syntheticFactorProb d k, syntheticFactorProb_mem_Icc d.2.1 d.2.2⟩) P)
    (hH : ∀ l : Fin k, HasLaw (fun ω ↦ H ω l j)
      (bernoulliMeasure (1 : ℝ) 0
        ⟨syntheticFactorProb d k, syntheticFactorProb_mem_Icc d.2.1 d.2.2⟩) P) :
    P.real {ω | booleanMatrixMul (W ω) (H ω) i j = 1} = d := by
  rw [measureReal_booleanMatrixMul_apply_eq_one hindep hW hH]
  exact probBooleanMulEntryOne_syntheticFactorProb d.2.1 d.2.2 hk

end SyntheticData

/-! ### Bernoulli noise flipping operation `+_f` -/

section BernoulliNoise

variable {m n : Type*}

/-- Entrywise Bernoulli noise-flipping operation $X +_f E$, mapping entry $(i, j)$ to $1 - X_{ij}$
when $E_{ij} = 1$ and leaving $X_{ij}$ unchanged otherwise. -/
noncomputable def flipBooleanMatrix (X E : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if E i j = 1 then 1 - X i j else X i j

theorem flipBooleanMatrix_def (X E : Matrix m n ℝ) :
    flipBooleanMatrix X E = Matrix.of fun i j ↦ if E i j = 1 then 1 - X i j else X i j := by
  rfl

@[simp]
theorem flipBooleanMatrix_apply (X E : Matrix m n ℝ) (i : m) (j : n) :
    flipBooleanMatrix X E i j = if E i j = 1 then 1 - X i j else X i j := by
  rfl

/-- Flipping by the zero noise matrix leaves any matrix unchanged. -/
@[simp]
theorem flipBooleanMatrix_zero_right (X : Matrix m n ℝ) :
    flipBooleanMatrix X 0 = X := by
  ext i j
  simp [flipBooleanMatrix_apply]

/-- Flipping any `{0, 1}`-matrix `X` by a noise matrix `E` produces a `{0, 1}`-matrix. -/
theorem isZeroOne_flipBooleanMatrix {X : Matrix m n ℝ} (hX : X.IsZeroOne) (E : Matrix m n ℝ) :
    (flipBooleanMatrix X E).IsZeroOne := by
  intro i j
  rw [flipBooleanMatrix_apply]
  split_ifs
  · rcases hX i j with h0 | h1 <;> [exact Or.inr (by simp [h0]); exact Or.inl (by simp [h1])]
  · exact hX i j

/-- Applying `flipBooleanMatrix` twice with the same noise mask `E` is an involution:
$(X +_f E) +_f E = X$. -/
@[simp]
theorem flipBooleanMatrix_flipBooleanMatrix (X E : Matrix m n ℝ) :
    flipBooleanMatrix (flipBooleanMatrix X E) E = X := by
  ext i j
  rw [flipBooleanMatrix_apply, flipBooleanMatrix_apply]
  split_ifs <;> ring

/-- On `{0, 1}`-matrices $X, E \in \mathbb{B}^{m \times n}$, `flipBooleanMatrix` is symmetric
(entrywise exclusive-or): $X +_f E = E +_f X$. -/
theorem flipBooleanMatrix_comm {X E : Matrix m n ℝ} (hX : X.IsZeroOne) (hE : E.IsZeroOne) :
    flipBooleanMatrix X E = flipBooleanMatrix E X := by
  ext i j
  rw [flipBooleanMatrix_apply, flipBooleanMatrix_apply]
  rcases hX i j with hX0 | hX1 <;> rcases hE i j with hE0 | hE1
  · simp [hX0, hE0]
  · simp [hX0, hE1]
  · simp [hX1, hE0]
  · simp [hX1, hE1]

/-- For `{0, 1}`-matrices $X$ and $E$, an entry of $X +_f E$ equals $1$ if and only if either
$(X_{ij} = 1 \land E_{ij} = 0)$ or $(X_{ij} = 0 \land E_{ij} = 1)$. -/
theorem flipBooleanMatrix_apply_eq_one_iff {X E : Matrix m n ℝ}
    (hX : X.IsZeroOne) (hE : E.IsZeroOne) (i : m) (j : n) :
    flipBooleanMatrix X E i j = 1 ↔
      (X i j = 1 ∧ E i j = 0) ∨ (X i j = 0 ∧ E i j = 1) := by
  rw [flipBooleanMatrix_apply]
  rcases hX i j with hX0 | hX1 <;> rcases hE i j with hE0 | hE1
  · simp [hX0, hE0]
  · simp [hX0, hE1]
  · simp [hX1, hE0]
  · simp [hX1, hE1]

/-- Probability $d (1 - p_E) + (1 - d) p_E$ that an entry of a density-$d$ Boolean matrix equals
$1$ after independent $\mathrm{Bernoulli}(p_E)$ noise flipping. -/
def flippedEntryProb (d pE : ℝ) : ℝ :=
  d * (1 - pE) + (1 - d) * pE

theorem flippedEntryProb_def (d pE : ℝ) :
    flippedEntryProb d pE = d * (1 - pE) + (1 - d) * pE := by
  rfl

/-- When $d, p_E \in [0, 1]$, `flippedEntryProb d pE` lies in $[0, 1]$. -/
theorem flippedEntryProb_mem_Icc {d pE : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) :
    0 ≤ flippedEntryProb d pE ∧ flippedEntryProb d pE ≤ 1 := by
  rw [flippedEntryProb_def]
  have h1 : 0 ≤ d * (1 - pE) := mul_nonneg hd0 (by linarith)
  have h2 : 0 ≤ (1 - d) * pE := mul_nonneg (by linarith) hp0
  have h3 : 1 - (d * (1 - pE) + (1 - d) * pE) =
      (1 - d) * (1 - pE) + d * pE := by ring
  have h4 : 0 ≤ (1 - d) * (1 - pE) + d * pE :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hd0 hp0)
  exact ⟨by linarith, by linarith⟩

/-- Probabilistic derivation of `flippedEntryProb`: if $X \sim \mathrm{Bernoulli}(d)$ and
$E \sim \mathrm{Bernoulli}(p_E)$ are independent on $(\Omega, P)$, then the flipped entry
$(X +_f E)$ equals $1$ with probability $d (1 - p_E) + (1 - d) p_E$. -/
theorem measureReal_flipBooleanMatrix_unit_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X E : Ω → ℝ} {d pE : unitInterval}
    (hindep : X ⟂ᵢ[P] E)
    (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 d) P)
    (hE : HasLaw E (bernoulliMeasure (1 : ℝ) 0 pE) P) :
    P.real {ω | flipBooleanMatrix (Matrix.of fun (_ _ : Unit) ↦ X ω)
      (Matrix.of fun (_ _ : Unit) ↦ E ω) () () = 1} =
      flippedEntryProb d pE := by
  let A₁ : Set Ω := (X ⁻¹' {(1 : ℝ)}) ∩ (E ⁻¹' ({(1 : ℝ)}ᶜ))
  let A₂ : Set Ω := (X ⁻¹' {(0 : ℝ)}) ∩ (E ⁻¹' {(1 : ℝ)})
  have heq : {ω | flipBooleanMatrix (Matrix.of fun (_ _ : Unit) ↦ X ω)
      (Matrix.of fun (_ _ : Unit) ↦ E ω) () () = 1} = A₁ ∪ A₂ := by
    ext ω
    simp only [Set.mem_ofPred_eq, flipBooleanMatrix_apply, Matrix.of_apply, A₁, A₂, Set.mem_union,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hE1 : E ω = 1
    · simp only [hE1, ↓reduceIte, not_true_eq_false, and_false, and_true, false_or]
      constructor <;> intro h <;> linarith
    · simp [hE1]
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact h1.2 h2.2
  have hm1 : MeasurableSet ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton (1 : ℝ)
  have hm0 : MeasurableSet ({(0 : ℝ)} : Set ℝ) := measurableSet_singleton (0 : ℝ)
  have hA₂_null : NullMeasurableSet A₂ P :=
    (hX.aemeasurable.nullMeasurable hm0).inter (hE.aemeasurable.nullMeasurable hm1)
  have hA₁_meas : P A₁ = P (X ⁻¹' {(1 : ℝ)}) * P (E ⁻¹' ({(1 : ℝ)}ᶜ)) :=
    hindep.measure_inter_preimage_eq_mul {(1 : ℝ)} ({(1 : ℝ)}ᶜ) hm1 hm1.compl
  have hA₂_meas : P A₂ = P (X ⁻¹' {(0 : ℝ)}) * P (E ⁻¹' {(1 : ℝ)}) :=
    hindep.measure_inter_preimage_eq_mul {(0 : ℝ)} {(1 : ℝ)} hm0 hm1
  have hX0_real : P.real (X ⁻¹' {(0 : ℝ)}) = 1 - (d : ℝ) := by
    have hlaw := hX.measureReal_eq (p := fun x : ℝ ↦ x = 0) hm0
    change P.real {ω | X ω = 0} = 1 - (d : ℝ)
    rw [hlaw]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem d hm0 (by simp) (Set.mem_singleton (0 : ℝ))
  have hEc_real : P.real (E ⁻¹' ({(1 : ℝ)}ᶜ)) = 1 - (pE : ℝ) := by
    have hlaw := hE.measureReal_eq (p := fun x : ℝ ↦ x ≠ 1) hm1.compl
    change P.real {ω | E ω ≠ 1} = 1 - (pE : ℝ)
    rw [hlaw]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem pE hm1.compl (by simp) (by simp)
  have hA₁_real : P.real A₁ = (d : ℝ) * (1 - (pE : ℝ)) := by
    rw [Measure.real_def, hA₁_meas, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      measureReal_bernoulli_preimage_one hX, hEc_real]
  have hA₂_real : P.real A₂ = (1 - (d : ℝ)) * (pE : ℝ) := by
    rw [Measure.real_def, hA₂_meas, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      hX0_real, measureReal_bernoulli_preimage_one hE]
  rw [heq, measureReal_union₀ hA₂_null hdisj.aedisjoint, hA₁_real, hA₂_real, flippedEntryProb_def]

/-- Matrix-entry corollary for Bernoulli noise flipping $X +_f E$: for any entry $(i, j)$, if
$X_{ij} \sim \mathrm{Bernoulli}(d)$ and $E_{ij} \sim \mathrm{Bernoulli}(p_E)$ are independent on
$(\Omega, P)$, then $P((X +_f E)_{ij} = 1) = d (1 - p_E) + (1 - d) p_E$. -/
theorem measureReal_flipBooleanMatrix_apply_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X E : Ω → Matrix m n ℝ} {i : m} {j : n} {d pE : unitInterval}
    (hindep : (fun ω ↦ X ω i j) ⟂ᵢ[P] (fun ω ↦ E ω i j))
    (hX : HasLaw (fun ω ↦ X ω i j) (bernoulliMeasure (1 : ℝ) 0 d) P)
    (hE : HasLaw (fun ω ↦ E ω i j) (bernoulliMeasure (1 : ℝ) 0 pE) P) :
    P.real {ω | flipBooleanMatrix (X ω) (E ω) i j = 1} = flippedEntryProb d pE := by
  have heq : {ω | flipBooleanMatrix (X ω) (E ω) i j = 1} =
      {ω | flipBooleanMatrix (Matrix.of fun (_ _ : Unit) ↦ X ω i j)
        (Matrix.of fun (_ _ : Unit) ↦ E ω i j) () () = 1} := by
    ext ω
    rfl
  rw [heq]
  exact measureReal_flipBooleanMatrix_unit_eq_one hindep hX hE

end BernoulliNoise

end Papers.arxiv_2106_04708
