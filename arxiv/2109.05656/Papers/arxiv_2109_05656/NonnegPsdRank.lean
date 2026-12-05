module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Zjawin, Elie Wolfe, Robert W.
   Spekkens, "Restricted Hidden Cardinality Constraints in Causal Models", arXiv:2109.05656,
   https://arxiv.org/abs/2109.05656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Nonnegative Rank, Positive Semidefinite Rank, and Finite Conditional Independence

This module formalizes entrywise nonnegative matrices, nonnegative rank-one sum decompositions,
nonnegative matrix factorizations, nonnegative rank (`nonnegRank`), finite conditional
independence decompositions (`HasCondIndepDecompOn` / `HasCondIndepDecomp`), complex and real
positive semidefinite (PSD) rank (`psdRank` and `realPsdRank`), and the $3 \times 3$ derangement
distribution (`tableOneDist`) separating PSD rank from nonnegative rank, all proved under standard
Lean axioms.

## Main declarations

- `IsNonnegMatrix`: entrywise nonnegativity predicate for real matrices.
- `HasNonnegRankOneSum`, `HasNonnegMatrixFactorization`,
  `hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization`: equivalent formulations of rank-$r$
  nonnegative decompositions and their proven equivalence.
- `nonnegRank`, `IsNonnegMatrix.nonnegRank_le_iff`, `IsNonnegMatrix.rank_le_nonnegRank`:
  nonnegative rank as a well-defined minimum over nonnegative rank-one decompositions, upper
  bounded by matrix dimensions and lower bounded by ordinary linear rank.
- `IsJointProbMatrix`, `HasCondIndepDecompOn`, `HasCondIndepDecomp`: finite joint probability
  matrices and conditional independence decompositions over finite hidden types.
- `IsJointProbMatrix.nonnegRank_le_iff_hasCondIndepDecomp`,
  `IsJointProbMatrix.nonnegRank_le_card_of_hasCondIndepDecompOn`,
  `IsJointProbMatrix.nonnegRank_eq_iff_isLeast_hasCondIndepDecomp`,
  `IsJointProbMatrix.exists_nonnegFactorization_and_nonnegRank_eq_iff_isLeast`: equivalence between
  minimal conditional independence cardinality and nonnegative rank, plus the lower bound for
  arbitrary conditional independence models.
- `exists_hasCondIndepDecomp_and_nonnegRank_ne`: explicit $2 \times 2$ witness showing that an
  unminimized conditional independence decomposition need not have cardinality equal to
  `nonnegRank`.
- `HasPsdFactorization`, `psdRank`, `HasRealPsdFactorization`, `realPsdRank`,
  `IsNonnegMatrix.psdRank_le_realPsdRank`, `IsNonnegMatrix.realPsdRank_le_nonnegRank`,
  `IsNonnegMatrix.psdRank_le_nonnegRank`: complex and real positive semidefinite rank and the
  hierarchy $\mathrm{rank}_{\mathrm{PSD}}[M] \le \mathrm{rank}_{\mathrm{PSD}}^{\mathbb{R}}[M]
  \le \mathrm{rank}_{+}[M]$.
- `tableOneDist`, `nonnegRank_tableOneDist`, `realPsdRank_tableOneDist`,
  `psdRank_tableOneDist`, `psdRank_tableOneDist_lt_nonnegRank`: verification that the $3 \times 3$
  off-diagonal uniform distribution has `nonnegRank = 3` and `realPsdRank = psdRank = 2`.

## Source correspondence

Source file: `example_long.tex` (arXiv:2109.05656):

- Section 2 (`\label{def:nonnegative-rank}`, Eq. `\label{eq:nnr}`, lines 95–118):
  `IsNonnegMatrix`, `HasNonnegRankOneSum`, `HasNonnegMatrixFactorization`,
  `hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization`, `nonnegRank`,
  `IsNonnegMatrix.nonnegRank_le_iff`.
- Section 3 (lines 126–182, Eq. `\label{eq:ci}`, Proposition `\label{prop:nn}`; using the paper's
  standing minimality convention from lines 128 and 181 for the converse of Proposition
  `\label{prop:nn}`):
  `isProbDist_uncurry_vecMulVec`, `nonnegRank_vecMulVec_of_isProbDist`, `IsJointProbMatrix`,
  `HasCondIndepDecompOn`, `HasCondIndepDecomp`,
  `IsJointProbMatrix.nonnegRank_le_iff_hasCondIndepDecomp`,
  `IsJointProbMatrix.nonnegRank_le_card_of_hasCondIndepDecompOn`,
  `IsJointProbMatrix.nonnegRank_eq_iff_isLeast_hasCondIndepDecomp`,
  `IsJointProbMatrix.exists_nonnegFactorization_and_nonnegRank_eq_iff_isLeast`,
  `exists_hasCondIndepDecomp_and_nonnegRank_ne`.
- Section 4 (Table `\label{tab:dist}`, lines 233–250):
  `tableOneDist`, `isJointProbMatrix_tableOneDist`, `rank_tableOneDist`, `nonnegRank_tableOneDist`.
- Section 6 (`\label{def:psd-rank}`, lines 363–388; formalized over general finite outcome
  index types `m, n` corresponding to $|A| \times |B|$ rather than local Hilbert space
  dimensions):
  `HasPsdFactorization`, `psdRank`, `HasRealPsdFactorization`, `realPsdRank`,
  `IsNonnegMatrix.psdRank_le_realPsdRank`, `IsNonnegMatrix.realPsdRank_le_nonnegRank`,
  `IsNonnegMatrix.psdRank_le_nonnegRank`, `realPsdRank_tableOneDist`, `psdRank_tableOneDist`,
  `psdRank_tableOneDist_lt_nonnegRank`, `realPsdRank_tableOneDist_lt_nonnegRank`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2109_05656

private lemma sum_fin_pad_zero {M : Type*} [AddCommMonoid M] {r s : ℕ} (hrs : r ≤ s)
    (f : Fin s → M) (hf : ∀ z : Fin s, r ≤ z.1 → f z = 0) :
    ∑ z : Fin s, f z = ∑ z : Fin r, f (Fin.castLE hrs z) := by
  let e : Fin r ⊕ Fin (s - r) ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrs))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hright : ∑ z : Fin (s - r), f (e (Sum.inr z)) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ hf _ (by simp [e])
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg f (Fin.ext (by simp [e]))

section NonnegativeMatrices

variable {m n : Type*}

/-- A real matrix $M$ is nonnegative if every entry $M_{i,j}$ satisfies $0 \le M_{i,j}$. -/
def IsNonnegMatrix (M : Matrix m n ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- Unfolding formula for `IsNonnegMatrix`. -/
lemma isNonnegMatrix_def (M : Matrix m n ℝ) :
    IsNonnegMatrix M = (∀ i j, 0 ≤ M i j) := rfl

/-- Entrywise characterization of `IsNonnegMatrix`. -/
@[simp, grind =]
lemma isNonnegMatrix_iff {M : Matrix m n ℝ} :
    IsNonnegMatrix M ↔ ∀ i j, 0 ≤ M i j := Iff.rfl

/-- Every entry of a nonnegative matrix is nonnegative. -/
lemma IsNonnegMatrix.nonneg {M : Matrix m n ℝ} (hM : IsNonnegMatrix M) (i : m) (j : n) :
    0 ≤ M i j := hM i j

/-- The zero matrix is nonnegative. -/
lemma isNonnegMatrix_zero : IsNonnegMatrix (0 : Matrix m n ℝ) := fun _ _ ↦ le_rfl

/-- A finite sum of nonnegative matrices is nonnegative. -/
lemma isNonnegMatrix_sum {ι : Type*} {s : Finset ι} {A : ι → Matrix m n ℝ}
    (hA : ∀ z ∈ s, IsNonnegMatrix (A z)) : IsNonnegMatrix (∑ z ∈ s, A z) := fun i j ↦ by
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg fun z hz ↦ hA z hz i j

/-- Transposing a nonnegative matrix preserves nonnegativity. -/
lemma IsNonnegMatrix.transpose {M : Matrix m n ℝ} (hM : IsNonnegMatrix M) :
    IsNonnegMatrix Mᵀ := fun i j ↦ hM j i

/-- A matrix is nonnegative if and only if its transpose is nonnegative. -/
@[grind =]
lemma isNonnegMatrix_transpose_iff {M : Matrix m n ℝ} :
    IsNonnegMatrix Mᵀ ↔ IsNonnegMatrix M :=
  ⟨fun h i j ↦ h j i, fun h ↦ h.transpose⟩

/-- Reindexing rows and columns preserves matrix nonnegativity. -/
lemma IsNonnegMatrix.submatrix {m₀ n₀ : Type*} {M : Matrix m n ℝ} (hM : IsNonnegMatrix M)
    (r : m₀ → m) (c : n₀ → n) : IsNonnegMatrix (M.submatrix r c) := fun i j ↦ hM (r i) (c j)

/-- The matrix product of two nonnegative matrices is nonnegative. -/
lemma IsNonnegMatrix.mul {k : Type*} [Fintype k] {A : Matrix m k ℝ} {B : Matrix k n ℝ}
    (hA : IsNonnegMatrix A) (hB : IsNonnegMatrix B) : IsNonnegMatrix (A * B) := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hA i z) (hB z j)

/-- The outer product `Matrix.vecMulVec u v` of two nonnegative vectors is nonnegative. -/
lemma isNonnegMatrix_vecMulVec {u : m → ℝ} {v : n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) : IsNonnegMatrix (Matrix.vecMulVec u v) :=
  fun i j ↦ by rw [Matrix.vecMulVec_apply]; exact mul_nonneg (hu i) (hv j)

end NonnegativeMatrices

section NonnegativeFactorizationAndRank

variable {m n : Type*}

/-- A real matrix $M$ admits a nonnegative rank-one sum of length $r$ if $M$ is a sum of $r$
outer products $\mathrm{vecMulVec}(u_z, v_z)$ of entrywise nonnegative vectors $u_z, v_z$. -/
def HasNonnegRankOneSum (M : Matrix m n ℝ) (r : ℕ) : Prop :=
  ∃ (u : Fin r → m → ℝ) (v : Fin r → n → ℝ),
    (∀ z i, 0 ≤ u z i) ∧ (∀ z j, 0 ≤ v z j) ∧
      M = ∑ z : Fin r, Matrix.vecMulVec (u z) (v z)

/-- Unfolding formula for `HasNonnegRankOneSum`. -/
lemma hasNonnegRankOneSum_def (M : Matrix m n ℝ) (r : ℕ) :
    HasNonnegRankOneSum M r =
      (∃ (u : Fin r → m → ℝ) (v : Fin r → n → ℝ),
        (∀ z i, 0 ≤ u z i) ∧ (∀ z j, 0 ≤ v z j) ∧
          M = ∑ z : Fin r, Matrix.vecMulVec (u z) (v z)) := rfl

/-- Characterization of `HasNonnegRankOneSum`. -/
@[simp, grind =]
lemma hasNonnegRankOneSum_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasNonnegRankOneSum M r ↔
      ∃ (u : Fin r → m → ℝ) (v : Fin r → n → ℝ),
        (∀ z i, 0 ≤ u z i) ∧ (∀ z j, 0 ≤ v z j) ∧
          M = ∑ z : Fin r, Matrix.vecMulVec (u z) (v z) := Iff.rfl

/-- A real matrix $M$ has a nonnegative matrix factorization of inner size $r$ if $M = U V$ for
nonnegative matrices $U \in \mathbb{R}_+^{m \times r}$ and $V \in \mathbb{R}_+^{r \times n}$. -/
def HasNonnegMatrixFactorization (M : Matrix m n ℝ) (r : ℕ) : Prop :=
  ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix (Fin r) n ℝ),
    IsNonnegMatrix U ∧ IsNonnegMatrix V ∧ M = U * V

/-- Unfolding formula for `HasNonnegMatrixFactorization`. -/
lemma hasNonnegMatrixFactorization_def (M : Matrix m n ℝ) (r : ℕ) :
    HasNonnegMatrixFactorization M r =
      (∃ (U : Matrix m (Fin r) ℝ) (V : Matrix (Fin r) n ℝ),
        IsNonnegMatrix U ∧ IsNonnegMatrix V ∧ M = U * V) := rfl

/-- Characterization of `HasNonnegMatrixFactorization`. -/
@[simp, grind =]
lemma hasNonnegMatrixFactorization_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasNonnegMatrixFactorization M r ↔
      ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix (Fin r) n ℝ),
        IsNonnegMatrix U ∧ IsNonnegMatrix V ∧ M = U * V := Iff.rfl

/-- A real matrix admits a nonnegative sum of $r$ outer products if and only if it factors as a
product $U V$ of two nonnegative matrices with inner dimension $r$. -/
theorem hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization {M : Matrix m n ℝ} {r : ℕ} :
    HasNonnegRankOneSum M r ↔ HasNonnegMatrixFactorization M r := by
  refine ⟨fun ⟨u, v, hu, hv, hM⟩ ↦ ?_, fun ⟨U, V, hU, hV, hM⟩ ↦ ?_⟩
  · refine ⟨Matrix.of fun i z ↦ u z i, Matrix.of fun z j ↦ v z j,
      fun i z ↦ hu z i, fun z j ↦ hv z j, ?_⟩
    rw [hM]; ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  · refine ⟨fun z i ↦ U i z, fun z j ↦ V z j, fun z i ↦ hU i z, fun z j ↦ hV z j, ?_⟩
    rw [hM]; ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every matrix admitting a nonnegative rank-one sum is entrywise nonnegative. -/
lemma HasNonnegRankOneSum.isNonnegMatrix {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegRankOneSum M r) : IsNonnegMatrix M := by
  rcases h with ⟨u, v, hu, hv, rfl⟩
  exact isNonnegMatrix_sum fun z _ ↦ isNonnegMatrix_vecMulVec (hu z) (hv z)

/-- Every matrix admitting a nonnegative matrix factorization is entrywise nonnegative. -/
lemma HasNonnegMatrixFactorization.isNonnegMatrix {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegMatrixFactorization M r) : IsNonnegMatrix M :=
  (hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mpr h).isNonnegMatrix

/-- Transposing a matrix preserves nonnegative rank-one sum decompositions. -/
lemma HasNonnegRankOneSum.transpose {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegRankOneSum M r) : HasNonnegRankOneSum Mᵀ r := by
  rcases h with ⟨u, v, hu, hv, rfl⟩
  exact ⟨v, u, hv, hu, by ext i j; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]⟩

/-- A matrix admits a nonnegative rank-one sum of length $r$ if and only if its transpose does. -/
lemma hasNonnegRankOneSum_transpose_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasNonnegRankOneSum Mᵀ r ↔ HasNonnegRankOneSum M r :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Transposing a matrix preserves nonnegative matrix factorizations. -/
lemma HasNonnegMatrixFactorization.transpose {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegMatrixFactorization M r) : HasNonnegMatrixFactorization Mᵀ r :=
  hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mp
    (hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mpr h).transpose

/-- Reindexing rows and columns preserves nonnegative rank-one sum decompositions. -/
lemma HasNonnegRankOneSum.submatrix {m₀ n₀ : Type*} {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegRankOneSum M r) (f : m₀ → m) (g : n₀ → n) :
    HasNonnegRankOneSum (M.submatrix f g) r := by
  rcases h with ⟨u, v, hu, hv, rfl⟩
  refine ⟨fun z ↦ u z ∘ f, fun z ↦ v z ∘ g, fun z i ↦ hu z (f i), fun z j ↦ hv z (g j), ?_⟩
  ext i j; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Equivalences of row and column index types preserve nonnegative rank-one sum decompositions. -/
lemma hasNonnegRankOneSum_submatrix_equiv_iff {m₀ n₀ : Type*} {M : Matrix m n ℝ} {r : ℕ}
    (em : m₀ ≃ m) (en : n₀ ≃ n) :
    HasNonnegRankOneSum (M.submatrix em en) r ↔ HasNonnegRankOneSum M r :=
  ⟨fun h ↦ by simpa [Matrix.submatrix_submatrix] using h.submatrix em.symm en.symm,
    fun h ↦ h.submatrix em en⟩

/-- Reindexing rows and columns preserves nonnegative matrix factorizations. -/
lemma HasNonnegMatrixFactorization.submatrix {m₀ n₀ : Type*} {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegMatrixFactorization M r) (f : m₀ → m) (g : n₀ → n) :
    HasNonnegMatrixFactorization (M.submatrix f g) r :=
  hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mp
    ((hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mpr h).submatrix f g)

/-- Padding with zero factors lifts a nonnegative rank-one sum of length $r$ to any $s \ge r$. -/
lemma HasNonnegRankOneSum.mono {M : Matrix m n ℝ} {r s : ℕ}
    (h : HasNonnegRankOneSum M r) (hrs : r ≤ s) : HasNonnegRankOneSum M s := by
  rcases h with ⟨u, v, hu, hv, rfl⟩
  refine ⟨fun z i ↦ if hz : z.1 < r then u ⟨z.1, hz⟩ i else 0,
    fun z j ↦ if hz : z.1 < r then v ⟨z.1, hz⟩ j else 0,
    fun z i ↦ by dsimp only; split_ifs; exacts [hu _ i, le_rfl],
    fun z j ↦ by dsimp only; split_ifs; exacts [hv _ j, le_rfl], ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [sum_fin_pad_zero hrs _ fun z hz ↦ by simp [not_lt_of_ge hz]]
  refine Finset.sum_congr rfl fun z _ ↦ by simp [z.isLt]

/-- Padding with zero factors lifts a nonnegative matrix factorization of inner size $r$ to any
$s \ge r$. -/
lemma HasNonnegMatrixFactorization.mono {M : Matrix m n ℝ} {r s : ℕ}
    (h : HasNonnegMatrixFactorization M r) (hrs : r ≤ s) : HasNonnegMatrixFactorization M s :=
  hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mp
    ((hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mpr h).mono hrs)

/-- A matrix has a nonnegative rank-one sum of length $0$ if and only if it is the zero matrix. -/
lemma hasNonnegRankOneSum_zero_iff {M : Matrix m n ℝ} : HasNonnegRankOneSum M 0 ↔ M = 0 := by
  refine ⟨fun ⟨_, _, _, _, hM⟩ ↦ by simpa using hM, fun hM ↦ ?_⟩
  exact ⟨Fin.elim0, Fin.elim0, fun z ↦ z.elim0, fun z ↦ z.elim0, by simp [hM]⟩

/-- The zero matrix admits a nonnegative rank-one sum of length $0$. -/
lemma hasNonnegRankOneSum_zero : HasNonnegRankOneSum (0 : Matrix m n ℝ) 0 :=
  hasNonnegRankOneSum_zero_iff.mpr rfl

/-- Any nonnegative matrix with finitely many rows admits a nonnegative rank-one sum of length
equal to the row cardinality, obtained by splitting along rows. -/
lemma IsNonnegMatrix.hasNonnegRankOneSum_card_left [Fintype m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : HasNonnegRankOneSum M (Fintype.card m) := by
  classical
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  refine ⟨fun z i ↦ if i = e.symm z then 1 else 0, fun z j ↦ M (e.symm z) j,
    fun z i ↦ by dsimp only; split_ifs; exacts [zero_le_one, le_rfl],
    fun z j ↦ hM (e.symm z) j, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro z _ hne
    simp [show i ≠ e.symm z from fun h ↦ hne (by simp [h])]
  · simp

/-- Any nonnegative matrix with finitely many columns admits a nonnegative rank-one sum of
length equal to the column cardinality, obtained by splitting along columns. -/
lemma IsNonnegMatrix.hasNonnegRankOneSum_card_right [Fintype n] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : HasNonnegRankOneSum M (Fintype.card n) :=
  hasNonnegRankOneSum_transpose_iff.mp hM.transpose.hasNonnegRankOneSum_card_left

/-- The nonnegative rank $\mathrm{rank}_+[M]$ of a real matrix $M$, defined as the least
$r \in \mathbb{N}$ such that $M$ is a sum of $r$ nonnegative rank-one matrices. -/
noncomputable def nonnegRank (M : Matrix m n ℝ) : ℕ :=
  sInf {r : ℕ | HasNonnegRankOneSum M r}

/-- Unfolding formula for `nonnegRank`. -/
lemma nonnegRank_def (M : Matrix m n ℝ) :
    nonnegRank M = sInf {r : ℕ | HasNonnegRankOneSum M r} := rfl

/-- Any nonnegative rank-one sum decomposition of length $r$ witnesses `nonnegRank M ≤ r`. -/
lemma nonnegRank_le_of_hasNonnegRankOneSum {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegRankOneSum M r) : nonnegRank M ≤ r := Nat.sInf_le h

/-- Every nonnegative matrix with finitely many rows attains its nonnegative rank as a nonnegative
rank-one sum. -/
lemma IsNonnegMatrix.exists_hasNonnegRankOneSum_nonnegRank [Finite m]
    {M : Matrix m n ℝ} (hM : IsNonnegMatrix M) : HasNonnegRankOneSum M (nonnegRank M) := by
  have := Fintype.ofFinite m
  rw [nonnegRank_def]
  exact Nat.sInf_mem (s := {r : ℕ | HasNonnegRankOneSum M r})
    ⟨Fintype.card m, hM.hasNonnegRankOneSum_card_left⟩

/-- Every nonnegative matrix with finitely many rows factors as $U V$ with inner dimension
`nonnegRank M`. -/
lemma IsNonnegMatrix.exists_hasNonnegMatrixFactorization_nonnegRank [Finite m]
    {M : Matrix m n ℝ} (hM : IsNonnegMatrix M) :
    HasNonnegMatrixFactorization M (nonnegRank M) :=
  hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization.mp
    hM.exists_hasNonnegRankOneSum_nonnegRank

/-- For a nonnegative matrix $M$ with finitely many rows, `nonnegRank M` is the least natural
number $r$ such that `HasNonnegRankOneSum M r`. -/
lemma IsNonnegMatrix.isLeast_nonnegRank [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : IsLeast {r : ℕ | HasNonnegRankOneSum M r} (nonnegRank M) :=
  ⟨hM.exists_hasNonnegRankOneSum_nonnegRank, fun _ hr ↦ Nat.sInf_le hr⟩

/-- For a nonnegative matrix $M$ with finitely many rows, `nonnegRank M ≤ r` if and only if $M$
admits a nonnegative rank-one sum of length $r$. -/
lemma IsNonnegMatrix.nonnegRank_le_iff [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) {r : ℕ} : nonnegRank M ≤ r ↔ HasNonnegRankOneSum M r :=
  ⟨fun hr ↦ hM.exists_hasNonnegRankOneSum_nonnegRank.mono hr, nonnegRank_le_of_hasNonnegRankOneSum⟩

/-- For a nonnegative matrix $M$ with finitely many rows, `nonnegRank M ≤ r` if and only if $M$
admits a nonnegative matrix factorization of inner dimension $r$. -/
lemma IsNonnegMatrix.nonnegRank_le_iff_hasNonnegMatrixFactorization [Finite m]
    {M : Matrix m n ℝ} (hM : IsNonnegMatrix M) {r : ℕ} :
    nonnegRank M ≤ r ↔ HasNonnegMatrixFactorization M r :=
  hM.nonnegRank_le_iff.trans hasNonnegRankOneSum_iff_hasNonnegMatrixFactorization

/-- The nonnegative rank of a nonnegative matrix with finitely many rows is at most the number of
rows. -/
lemma IsNonnegMatrix.nonnegRank_le_card_left [Fintype m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : nonnegRank M ≤ Fintype.card m :=
  nonnegRank_le_of_hasNonnegRankOneSum hM.hasNonnegRankOneSum_card_left

/-- The nonnegative rank of a nonnegative matrix with finitely many columns is at most the number
of columns. -/
lemma IsNonnegMatrix.nonnegRank_le_card_right [Fintype n] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : nonnegRank M ≤ Fintype.card n :=
  nonnegRank_le_of_hasNonnegRankOneSum hM.hasNonnegRankOneSum_card_right

/-- Transposition preserves nonnegative rank. -/
@[simp]
lemma nonnegRank_transpose (M : Matrix m n ℝ) :
    nonnegRank Mᵀ = nonnegRank M := by
  simp only [nonnegRank_def, show {r : ℕ | HasNonnegRankOneSum Mᵀ r} =
    {r : ℕ | HasNonnegRankOneSum M r} from Set.ext fun _ ↦ hasNonnegRankOneSum_transpose_iff]

/-- Permuting or reindexing rows and columns via equivalences preserves nonnegative rank. -/
@[simp]
lemma nonnegRank_submatrix_equiv {m₀ n₀ : Type*}
    (M : Matrix m n ℝ) (em : m₀ ≃ m) (en : n₀ ≃ n) :
    nonnegRank (M.submatrix em en) = nonnegRank M := by
  simp only [nonnegRank_def, show {r : ℕ | HasNonnegRankOneSum (M.submatrix em en) r} =
    {r : ℕ | HasNonnegRankOneSum M r} from
    Set.ext fun _ ↦ hasNonnegRankOneSum_submatrix_equiv_iff em en]

/-- Reindexing rows and columns via `Matrix.reindex` preserves nonnegative rank. -/
lemma nonnegRank_reindex {m₀ n₀ : Type*}
    (M : Matrix m n ℝ) (em : m ≃ m₀) (en : n ≃ n₀) :
    nonnegRank (M.reindex em en) = nonnegRank M :=
  nonnegRank_submatrix_equiv M em.symm en.symm

/-- The zero matrix has nonnegative rank $0$. -/
@[simp]
lemma nonnegRank_zero : nonnegRank (0 : Matrix m n ℝ) = 0 :=
  Nat.eq_zero_of_le_zero (nonnegRank_le_of_hasNonnegRankOneSum hasNonnegRankOneSum_zero)

/-- A nonnegative matrix with finitely many rows has nonnegative rank $0$ if and only if it is the
zero matrix. -/
lemma IsNonnegMatrix.nonnegRank_eq_zero_iff [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : nonnegRank M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := hM.exists_hasNonnegRankOneSum_nonnegRank
  rw [h] at h0
  exact hasNonnegRankOneSum_zero_iff.mp h0

/-- The linear rank of a finite nonnegative matrix is at most its nonnegative rank. -/
theorem IsNonnegMatrix.rank_le_nonnegRank [Finite m] [Fintype n] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : M.rank ≤ nonnegRank M := by
  rcases hM.exists_hasNonnegMatrixFactorization_nonnegRank with ⟨U, V, _, _, hUV⟩
  conv_lhs => rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin _))

/-- In any minimal-length nonnegative rank-one sum decomposition of a nonnegative matrix, every
component row and column vector has strictly positive entry sum. -/
lemma pos_sum_of_hasNonnegRankOneSum_nonnegRank [Fintype m] [Fintype n]
    {M : Matrix m n ℝ}
    {u : Fin (nonnegRank M) → m → ℝ} {v : Fin (nonnegRank M) → n → ℝ}
    (hu : ∀ z i, 0 ≤ u z i) (hv : ∀ z j, 0 ≤ v z j)
    (hsum : M = ∑ z : Fin (nonnegRank M), Matrix.vecMulVec (u z) (v z))
    (z₀ : Fin (nonnegRank M)) :
    0 < (∑ i, u z₀ i) ∧ 0 < (∑ j, v z₀ j) := by
  have hdrop : ∀ z : Fin (nonnegRank M), Matrix.vecMulVec (u z) (v z) = 0 → False := by
    intro z hz
    cases hr : nonnegRank M with
    | zero => exact Fin.elim0 (Fin.cast hr z)
    | succ k =>
      let z' : Fin (k + 1) := Fin.cast hr z
      let f : Fin k → Fin (nonnegRank M) := fun i ↦ Fin.cast hr.symm (z'.succAbove i)
      have hde : HasNonnegRankOneSum M k := by
        refine ⟨fun i ↦ u (f i), fun i ↦ v (f i), fun i ↦ hu (f i), fun i ↦ hv (f i), ?_⟩
        rw [hsum]; ext a b; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
        have hz0 : u z a * v z b = 0 := by
          simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hz a) b
        have hsucc := Fin.sum_univ_succAbove
          (fun w : Fin (k + 1) ↦ u (Fin.cast hr.symm w) a * v (Fin.cast hr.symm w) b) z'
        have hz' : Fin.cast hr.symm z' = z := Fin.ext rfl
        rw [hz', hz0, zero_add] at hsucc
        have hcast := (finCongr hr).symm.sum_comp (fun w ↦ u w a * v w b)
        simpa [f] using hcast.symm.trans hsucc
      have hle := nonnegRank_le_of_hasNonnegRankOneSum hde
      omega
  refine ⟨lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hu z₀ i) fun heq ↦ ?_,
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hv z₀ j) fun heq ↦ ?_⟩
  · have hu0 : ∀ i, u z₀ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hu z₀ x).mp heq.symm i (Finset.mem_univ i)
    exact hdrop z₀ (by ext i j; simp [Matrix.vecMulVec_apply, hu0 i])
  · have hv0 : ∀ j, v z₀ j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hv z₀ y).mp heq.symm j (Finset.mem_univ j)
    exact hdrop z₀ (by ext i j; simp [Matrix.vecMulVec_apply, hv0 j])

/-- The outer product of two probability distributions is a probability distribution on the
product type. -/
lemma isProbDist_uncurry_vecMulVec {X Y : Type*} [Fintype X] [Fintype Y]
    {pX : X → ℝ} {pY : Y → ℝ}
    (hpX : ProbabilityTheory.IsProbDist pX) (hpY : ProbabilityTheory.IsProbDist pY) :
    ProbabilityTheory.IsProbDist (Function.uncurry (Matrix.vecMulVec pX pY)) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (hpX.nonneg p.1) (hpY.nonneg p.2), ?_⟩
  change ∑ p : X × Y, pX p.1 * pY p.2 = 1
  rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hpX.sum_eq_one, hpY.sum_eq_one, mul_one]

/-- An independent product distribution of two finite probability distributions has nonnegative
rank $1$. -/
theorem nonnegRank_vecMulVec_of_isProbDist {X Y : Type*} [Fintype X] [Fintype Y]
    {pX : X → ℝ} {pY : Y → ℝ}
    (hpX : ProbabilityTheory.IsProbDist pX) (hpY : ProbabilityTheory.IsProbDist pY) :
    nonnegRank (Matrix.vecMulVec pX pY) = 1 := by
  have h1 : HasNonnegRankOneSum (Matrix.vecMulVec pX pY) 1 :=
    ⟨fun _ ↦ pX, fun _ ↦ pY, fun _ ↦ hpX.nonneg, fun _ ↦ hpY.nonneg, by simp⟩
  have hle : nonnegRank (Matrix.vecMulVec pX pY) ≤ 1 := nonnegRank_le_of_hasNonnegRankOneSum h1
  obtain ⟨x₀, hx₀⟩ := hpX.exists_pos
  obtain ⟨y₀, hy₀⟩ := hpY.exists_pos
  have hne : Matrix.vecMulVec pX pY ≠ 0 := by
    intro hzero
    have hval := congrFun (congrFun hzero x₀) y₀
    rw [Matrix.vecMulVec_apply, Matrix.zero_apply] at hval
    linarith [mul_pos hx₀ hy₀]
  have hpos : 0 < nonnegRank (Matrix.vecMulVec pX pY) := by
    rw [Nat.pos_iff_ne_zero]
    exact fun hz ↦ hne (h1.isNonnegMatrix.nonnegRank_eq_zero_iff.mp hz)
  omega

end NonnegativeFactorizationAndRank

section JointProbabilitiesAndCondIndep

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A real matrix $P \in \mathbb{R}^{X \times Y}$ is a joint probability matrix if its uncurried
entries form a finite probability distribution on $X \times Y$. -/
def IsJointProbMatrix (P : Matrix X Y ℝ) : Prop :=
  ProbabilityTheory.IsProbDist (Function.uncurry P)

/-- Unfolding formula for `IsJointProbMatrix`. -/
lemma isJointProbMatrix_def (P : Matrix X Y ℝ) :
    IsJointProbMatrix P = ProbabilityTheory.IsProbDist (Function.uncurry P) := rfl

/-- Characterization of `IsJointProbMatrix` by entrywise nonnegativity and unit total sum. -/
@[simp, grind =]
lemma isJointProbMatrix_iff {P : Matrix X Y ℝ} :
    IsJointProbMatrix P ↔ (∀ x y, 0 ≤ P x y) ∧ ∑ x, ∑ y, P x y = 1 := by
  rw [isJointProbMatrix_def, ProbabilityTheory.isProbDist_iff, Prod.forall, Fintype.sum_prod_type]
  rfl

/-- Every joint probability matrix is entrywise nonnegative. -/
lemma IsJointProbMatrix.isNonnegMatrix {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    IsNonnegMatrix P := (isJointProbMatrix_iff.mp hP).1

/-- Every entry of a joint probability matrix is nonnegative. -/
lemma IsJointProbMatrix.nonneg {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) (x : X) (y : Y) :
    0 ≤ P x y := hP.isNonnegMatrix x y

/-- The sum of all entries of a joint probability matrix is $1$. -/
lemma IsJointProbMatrix.sum_eq_one {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    ∑ x, ∑ y, P x y = 1 := (isJointProbMatrix_iff.mp hP).2

/-- A joint probability matrix on $X \times Y$ forces $X$ to be nonempty. -/
lemma IsJointProbMatrix.nonempty_left {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    Nonempty X := let ⟨p⟩ := hP.nonempty; ⟨p.1⟩

/-- A joint probability matrix on $X \times Y$ forces $Y$ to be nonempty. -/
lemma IsJointProbMatrix.nonempty_right {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    Nonempty Y := let ⟨p⟩ := hP.nonempty; ⟨p.2⟩

/-- No joint probability matrix is identically zero. -/
lemma IsJointProbMatrix.ne_zero {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) : P ≠ 0 := by
  intro hz; have hsum := hP.sum_eq_one; simp [hz] at hsum

/-- Every joint probability matrix has nonnegative rank at least $1$. -/
lemma IsJointProbMatrix.pos_nonnegRank {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    1 ≤ nonnegRank P := by
  rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
  exact fun hz ↦ hP.ne_zero (hP.isNonnegMatrix.nonnegRank_eq_zero_iff.mp hz)

/-- The transpose of a joint probability matrix is a joint probability matrix. -/
lemma IsJointProbMatrix.transpose {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) :
    IsJointProbMatrix Pᵀ := by
  rw [isJointProbMatrix_iff]
  exact ⟨fun y x ↦ hP.nonneg x y, by simpa [Finset.sum_comm] using hP.sum_eq_one⟩

/-- Reindexing via equivalences preserves `IsJointProbMatrix`. -/
lemma isJointProbMatrix_submatrix_equiv_iff {X₀ Y₀ : Type*} [Fintype X₀] [Fintype Y₀]
    {P : Matrix X Y ℝ} (eX : X₀ ≃ X) (eY : Y₀ ≃ Y) :
    IsJointProbMatrix (P.submatrix eX eY) ↔ IsJointProbMatrix P := by
  rw [isJointProbMatrix_def, isJointProbMatrix_def]
  have hcomp :
      Function.uncurry (P.submatrix eX eY) = Function.uncurry P ∘ Equiv.prodCongr eX eY := rfl
  rw [hcomp]
  exact ProbabilityTheory.isProbDist_comp_equiv_iff (Equiv.prodCongr eX eY)

/-- The outer product matrix of two probability distributions is a joint probability matrix. -/
lemma isJointProbMatrix_vecMulVec {pX : X → ℝ} {pY : Y → ℝ}
    (hpX : ProbabilityTheory.IsProbDist pX) (hpY : ProbabilityTheory.IsProbDist pY) :
    IsJointProbMatrix (Matrix.vecMulVec pX pY) := isProbDist_uncurry_vecMulVec hpX hpY

/-- A joint probability matrix $P \in \mathbb{R}^{X \times Y}$ admits a conditional independence
decomposition over a finite hidden type $Z$ if there exist a prior distribution $p_Z$ on $Z$ and
conditional distributions $p_{X \mid z}, p_{Y \mid z}$ for each $z \in Z$ such that
$P = \sum_{z \in Z} p_Z(z)\, p_{X \mid z} p_{Y \mid z}^{\top}$. -/
def HasCondIndepDecompOn (P : Matrix X Y ℝ) (Z : Type*) [Fintype Z] : Prop :=
  ∃ (pZ : Z → ℝ) (pX : Z → X → ℝ) (pY : Z → Y → ℝ),
    ProbabilityTheory.IsProbDist pZ ∧
    (∀ z, ProbabilityTheory.IsProbDist (pX z)) ∧
    (∀ z, ProbabilityTheory.IsProbDist (pY z)) ∧
    P = ∑ z : Z, pZ z • Matrix.vecMulVec (pX z) (pY z)

/-- Unfolding formula for `HasCondIndepDecompOn`. -/
lemma hasCondIndepDecompOn_def (P : Matrix X Y ℝ) (Z : Type*) [Fintype Z] :
    HasCondIndepDecompOn P Z =
      (∃ (pZ : Z → ℝ) (pX : Z → X → ℝ) (pY : Z → Y → ℝ),
        ProbabilityTheory.IsProbDist pZ ∧
        (∀ z, ProbabilityTheory.IsProbDist (pX z)) ∧
        (∀ z, ProbabilityTheory.IsProbDist (pY z)) ∧
        P = ∑ z : Z, pZ z • Matrix.vecMulVec (pX z) (pY z)) := rfl

/-- Characterization of `HasCondIndepDecompOn`. -/
@[simp, grind =]
lemma hasCondIndepDecompOn_iff {P : Matrix X Y ℝ} {Z : Type*} [Fintype Z] :
    HasCondIndepDecompOn P Z ↔
      ∃ (pZ : Z → ℝ) (pX : Z → X → ℝ) (pY : Z → Y → ℝ),
        ProbabilityTheory.IsProbDist pZ ∧
        (∀ z, ProbabilityTheory.IsProbDist (pX z)) ∧
        (∀ z, ProbabilityTheory.IsProbDist (pY z)) ∧
        P = ∑ z : Z, pZ z • Matrix.vecMulVec (pX z) (pY z) := Iff.rfl

/-- A joint probability matrix $P$ admits a conditional independence decomposition of hidden
cardinality $r$ if it admits one over $\mathrm{Fin}\,r$. -/
def HasCondIndepDecomp (P : Matrix X Y ℝ) (r : ℕ) : Prop := HasCondIndepDecompOn P (Fin r)

/-- Unfolding formula for `HasCondIndepDecomp`. -/
lemma hasCondIndepDecomp_def (P : Matrix X Y ℝ) (r : ℕ) :
    HasCondIndepDecomp P r = HasCondIndepDecompOn P (Fin r) := rfl

/-- Characterization of `HasCondIndepDecomp`. -/
@[simp, grind =]
lemma hasCondIndepDecomp_iff {P : Matrix X Y ℝ} {r : ℕ} :
    HasCondIndepDecomp P r ↔ HasCondIndepDecompOn P (Fin r) := Iff.rfl

private lemma hasCondIndepDecompOn_of_equiv {A B : Type*} [Fintype A] [Fintype B]
    (f : A ≃ B) {P : Matrix X Y ℝ} (h : HasCondIndepDecompOn P B) :
    HasCondIndepDecompOn P A := by
  rcases h with ⟨pZ, pX, pY, hpZ, hpX, hpY, hP⟩
  refine ⟨pZ ∘ f, pX ∘ f, pY ∘ f, hpZ.comp_equiv f, fun a ↦ hpX (f a), fun a ↦ hpY (f a), ?_⟩
  rw [hP]
  exact (Equiv.sum_comp f (fun z ↦ pZ z • Matrix.vecMulVec (pX z) (pY z))).symm

/-- Conditional independence decomposition is invariant under equivalences of the hidden type. -/
lemma hasCondIndepDecompOn_congr_equiv {Z Z' : Type*} [Fintype Z] [Fintype Z']
    (e : Z ≃ Z') {P : Matrix X Y ℝ} :
    HasCondIndepDecompOn P Z ↔ HasCondIndepDecompOn P Z' :=
  ⟨fun h ↦ hasCondIndepDecompOn_of_equiv e.symm h, fun h ↦ hasCondIndepDecompOn_of_equiv e h⟩

/-- A conditional independence decomposition over any finite hidden type $Z$ is equivalent to one
over $\mathrm{Fin}\,|Z|$. -/
lemma hasCondIndepDecompOn_iff_hasCondIndepDecomp {Z : Type*} [Fintype Z] {P : Matrix X Y ℝ} :
    HasCondIndepDecompOn P Z ↔ HasCondIndepDecomp P (Fintype.card Z) :=
  hasCondIndepDecompOn_congr_equiv (Fintype.equivFin Z)

/-- Every matrix admitting a conditional independence decomposition over a finite hidden type is a
joint probability matrix. -/
lemma HasCondIndepDecompOn.isJointProbMatrix {Z : Type*} [Fintype Z] {P : Matrix X Y ℝ}
    (h : HasCondIndepDecompOn P Z) : IsJointProbMatrix P := by
  rcases h with ⟨pZ, pX, pY, hpZ, hpX, hpY, rfl⟩
  rw [isJointProbMatrix_iff]
  refine ⟨fun x y ↦ ?_, ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hpZ.nonneg z) (mul_nonneg ((hpX z).nonneg x) ((hpY z).nonneg y))
  · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    calc
      (∑ x, ∑ y, ∑ z : Z, pZ z * (pX z x * pY z y))
          = ∑ x, ∑ z : Z, ∑ y, pZ z * (pX z x * pY z y) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ z : Z, ∑ x, ∑ y, pZ z * (pX z x * pY z y) := Finset.sum_comm
      _ = ∑ z : Z, pZ z * ((∑ x, pX z x) * (∑ y, pY z y)) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Fintype.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
      _ = 1 := by simp_rw [(hpX _).sum_eq_one, (hpY _).sum_eq_one, mul_one, hpZ.sum_eq_one]

/-- Every matrix admitting a conditional independence decomposition of hidden cardinality $r$ is a
joint probability matrix. -/
lemma HasCondIndepDecomp.isJointProbMatrix {P : Matrix X Y ℝ} {r : ℕ}
    (h : HasCondIndepDecomp P r) : IsJointProbMatrix P :=
  HasCondIndepDecompOn.isJointProbMatrix h

/-- Transposing preserves conditional independence decompositions. -/
lemma HasCondIndepDecompOn.transpose {Z : Type*} [Fintype Z] {P : Matrix X Y ℝ}
    (h : HasCondIndepDecompOn P Z) : HasCondIndepDecompOn Pᵀ Z := by
  rcases h with ⟨pZ, pX, pY, hpZ, hpX, hpY, rfl⟩
  exact ⟨pZ, pY, pX, hpZ, hpY, hpX, by ext y x; simp [Matrix.sum_apply, Matrix.vecMulVec_apply,
    mul_comm]⟩

/-- A conditional independence decomposition of hidden cardinality $r$ lifts to any $s \ge r$ by
padding the prior with zero weights. -/
lemma HasCondIndepDecomp.mono {P : Matrix X Y ℝ} {r s : ℕ}
    (h : HasCondIndepDecomp P r) (hrs : r ≤ s) : HasCondIndepDecomp P s := by
  classical
  have hP := h.isJointProbMatrix
  obtain ⟨x₀⟩ := hP.nonempty_left
  obtain ⟨y₀⟩ := hP.nonempty_right
  rcases h with ⟨pZ, pX, pY, hpZ, hpX, hpY, rfl⟩
  refine ⟨fun z ↦ if hz : z.1 < r then pZ ⟨z.1, hz⟩ else 0,
    fun z ↦ if hz : z.1 < r then pX ⟨z.1, hz⟩ else fun x ↦ if x = x₀ then 1 else 0,
    fun z ↦ if hz : z.1 < r then pY ⟨z.1, hz⟩ else fun y ↦ if y = y₀ then 1 else 0,
    ?_, fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun z ↦ by split_ifs; exacts [hpZ.nonneg _, le_rfl], ?_⟩
    rw [sum_fin_pad_zero hrs _ fun z hz ↦ by simp [not_lt_of_ge hz]]
    simpa using hpZ.sum_eq_one
  · dsimp only; split_ifs; exacts [hpX _, ProbabilityTheory.isProbDist_ite_eq x₀]
  · dsimp only; split_ifs; exacts [hpY _, ProbabilityTheory.isProbDist_ite_eq y₀]
  · ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [sum_fin_pad_zero hrs _ fun z hz ↦ by simp [not_lt_of_ge hz]]
    refine Finset.sum_congr rfl fun z _ ↦ by simp [z.isLt]

/-- For a joint probability matrix $P$, `nonnegRank P ≤ r` if and only if $P$ admits a
conditional independence decomposition of hidden cardinality $r$. -/
theorem IsJointProbMatrix.nonnegRank_le_iff_hasCondIndepDecomp {P : Matrix X Y ℝ}
    (hP : IsJointProbMatrix P) {r : ℕ} :
    nonnegRank P ≤ r ↔ HasCondIndepDecomp P r := by
  classical
  rw [hP.isNonnegMatrix.nonnegRank_le_iff]
  refine ⟨fun ⟨u, v, hu, hv, hsum⟩ ↦ ?_, fun ⟨pZ, pX, pY, hpZ, hpX, hpY, hsum⟩ ↦ ?_⟩
  · obtain ⟨x₀⟩ := hP.nonempty_left
    obtain ⟨y₀⟩ := hP.nonempty_right
    let qX : Fin r → ℝ := fun z ↦ ∑ x, u z x
    let qY : Fin r → ℝ := fun z ↦ ∑ y, v z y
    have hqX_nonneg : ∀ z, 0 ≤ qX z := fun z ↦ Finset.sum_nonneg fun x _ ↦ hu z x
    have hqY_nonneg : ∀ z, 0 ≤ qY z := fun z ↦ Finset.sum_nonneg fun y _ ↦ hv z y
    let pZ : Fin r → ℝ := fun z ↦ qX z * qY z
    let pX : Fin r → X → ℝ := fun z x ↦
      if qX z = 0 then (if x = x₀ then 1 else 0) else u z x / qX z
    let pY : Fin r → Y → ℝ := fun z y ↦
      if qY z = 0 then (if y = y₀ then 1 else 0) else v z y / qY z
    refine ⟨pZ, pX, pY, ?_, fun z ↦ ?_, fun z ↦ ?_, ?_⟩
    · rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun z ↦ mul_nonneg (hqX_nonneg z) (hqY_nonneg z), ?_⟩
      calc
        ∑ z, pZ z = ∑ z, (∑ x, u z x) * (∑ y, v z y) := rfl
        _ = ∑ z, ∑ x, ∑ y, u z x * v z y :=
          Finset.sum_congr rfl fun z _ ↦ Fintype.sum_mul_sum _ _
        _ = ∑ x, ∑ z, ∑ y, u z x * v z y := Finset.sum_comm
        _ = ∑ x, ∑ y, ∑ z, u z x * v z y := Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ x, ∑ y, P x y := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using (congrFun (congrFun hsum x) y).symm
        _ = 1 := hP.sum_eq_one
    · by_cases hq : qX z = 0
      · simp only [pX, hq, ↓reduceIte]; exact ProbabilityTheory.isProbDist_ite_eq x₀
      · rw [ProbabilityTheory.isProbDist_iff]
        refine ⟨fun x ↦ ?_, ?_⟩
        · simp only [pX, hq, ↓reduceIte]
          exact div_nonneg (hu z x) (hqX_nonneg z)
        · simp only [pX, hq, ↓reduceIte]
          rw [← Finset.sum_div]
          exact div_self hq
    · by_cases hq : qY z = 0
      · simp only [pY, hq, ↓reduceIte]; exact ProbabilityTheory.isProbDist_ite_eq y₀
      · rw [ProbabilityTheory.isProbDist_iff]
        refine ⟨fun y ↦ ?_, ?_⟩
        · simp only [pY, hq, ↓reduceIte]
          exact div_nonneg (hv z y) (hqY_nonneg z)
        · simp only [pY, hq, ↓reduceIte]
          rw [← Finset.sum_div]
          exact div_self hq
    · rw [hsum]; ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzx : qX z = 0
      · have hux : u z x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hu z i).mp hzx x (Finset.mem_univ x)
        simp [pZ, hzx, hux]
      · by_cases hzy : qY z = 0
        · have hvy : v z y = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv z j).mp hzy y (Finset.mem_univ y)
          simp [pZ, hzy, hvy]
        · simp only [pZ, pX, pY, hzx, hzy, ↓reduceIte]; field_simp
  · refine ⟨fun z x ↦ pZ z * pX z x, fun z y ↦ pY z y,
      fun z x ↦ mul_nonneg (hpZ.nonneg z) ((hpX z).nonneg x), fun z y ↦ (hpY z).nonneg y, ?_⟩
    rw [hsum]; ext x y; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Any finite hidden type $Z$ giving a conditional independence decomposition of a joint
probability matrix $P$ has cardinality at least `nonnegRank P`. -/
theorem IsJointProbMatrix.nonnegRank_le_card_of_hasCondIndepDecompOn {Z : Type*} [Fintype Z]
    {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) (h : HasCondIndepDecompOn P Z) :
    nonnegRank P ≤ Fintype.card Z :=
  hP.nonnegRank_le_iff_hasCondIndepDecomp.mpr (hasCondIndepDecompOn_iff_hasCondIndepDecomp.mp h)

/-- For a joint probability matrix $P$, `nonnegRank P = r` if and only if $r$ is the minimum
cardinality of a finite hidden variable admitting a conditional independence decomposition of
$P$. -/
theorem IsJointProbMatrix.nonnegRank_eq_iff_isLeast_hasCondIndepDecomp {P : Matrix X Y ℝ}
    (hP : IsJointProbMatrix P) {r : ℕ} :
    nonnegRank P = r ↔ IsLeast {k : ℕ | HasCondIndepDecomp P k} r := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hmin⟩ ↦ ?_⟩
  · subst h
    exact ⟨hP.nonnegRank_le_iff_hasCondIndepDecomp.mp le_rfl,
      fun k hk ↦ hP.nonnegRank_le_iff_hasCondIndepDecomp.mpr hk⟩
  · exact le_antisymm (hP.nonnegRank_le_iff_hasCondIndepDecomp.mpr hr)
      (hmin (hP.nonnegRank_le_iff_hasCondIndepDecomp.mp le_rfl))

/-- Direct equivalence matching the nonnegative factorization existence formulation: a joint
probability matrix $P$ admits a nonnegative matrix factorization of size `r` with minimum size
`nonnegRank P = r` if and only if `r` is the minimum cardinality of a conditional independence
decomposition of $P$. -/
theorem IsJointProbMatrix.exists_nonnegFactorization_and_nonnegRank_eq_iff_isLeast
    {P : Matrix X Y ℝ} (hP : IsJointProbMatrix P) {r : ℕ} :
    (HasNonnegMatrixFactorization P r ∧ nonnegRank P = r) ↔
      IsLeast {k : ℕ | HasCondIndepDecomp P k} r := by
  rw [← hP.nonnegRank_eq_iff_isLeast_hasCondIndepDecomp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hP.isNonnegMatrix.exists_hasNonnegMatrixFactorization_nonnegRank,
    h⟩⟩

/-- Without the minimality requirement on $|Z|$, a $2 \times 2$ joint probability distribution can
admit a conditional independence decomposition with $|Z| = 2$ while having `nonnegRank = 1`. -/
theorem exists_hasCondIndepDecomp_and_nonnegRank_ne :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      IsJointProbMatrix P ∧ HasCondIndepDecomp P 2 ∧ nonnegRank P ≠ 2 := by
  let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff, Fin.sum_univ_two]
    exact ⟨fun _ ↦ by norm_num, by norm_num [p]⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec p p
  have hP : IsJointProbMatrix P := isJointProbMatrix_vecMulVec hp hp
  have hr : nonnegRank P = 1 := nonnegRank_vecMulVec_of_isProbDist hp hp
  exact ⟨P, hP, hP.nonnegRank_le_iff_hasCondIndepDecomp.mp (by omega), by omega⟩

end JointProbabilitiesAndCondIndep

section PositiveSemidefiniteRank

variable {m n : Type*}

/-- A real matrix $M$ admits a complex positive semidefinite (PSD) factorization of size $r$ if
there exist $r \times r$ complex PSD matrices $E_a, F_b$ such that
$\mathrm{tr}(E_a F_b) = M_{a,b}$ for all $a, b$. -/
def HasPsdFactorization (M : Matrix m n ℝ) (r : ℕ) : Prop :=
  ∃ (E : m → Matrix (Fin r) (Fin r) ℂ) (F : n → Matrix (Fin r) (Fin r) ℂ),
    (∀ a, (E a).PosSemidef) ∧ (∀ b, (F b).PosSemidef) ∧
      ∀ a b, (E a * F b).trace = (M a b : ℂ)

/-- Unfolding formula for `HasPsdFactorization`. -/
lemma hasPsdFactorization_def (M : Matrix m n ℝ) (r : ℕ) :
    HasPsdFactorization M r =
      (∃ (E : m → Matrix (Fin r) (Fin r) ℂ) (F : n → Matrix (Fin r) (Fin r) ℂ),
        (∀ a, (E a).PosSemidef) ∧ (∀ b, (F b).PosSemidef) ∧
          ∀ a b, (E a * F b).trace = (M a b : ℂ)) := rfl

/-- Characterization of `HasPsdFactorization`. -/
@[simp, grind =]
lemma hasPsdFactorization_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasPsdFactorization M r ↔
      ∃ (E : m → Matrix (Fin r) (Fin r) ℂ) (F : n → Matrix (Fin r) (Fin r) ℂ),
        (∀ a, (E a).PosSemidef) ∧ (∀ b, (F b).PosSemidef) ∧
          ∀ a b, (E a * F b).trace = (M a b : ℂ) := Iff.rfl

/-- A real matrix $M$ admits a real positive semidefinite (PSD) factorization of size $r$ if there
exist $r \times r$ real PSD matrices $E_a, F_b$ such that $\mathrm{tr}(E_a F_b) = M_{a,b}$ for all
$a, b$. -/
def HasRealPsdFactorization (M : Matrix m n ℝ) (r : ℕ) : Prop :=
  ∃ (E : m → Matrix (Fin r) (Fin r) ℝ) (F : n → Matrix (Fin r) (Fin r) ℝ),
    (∀ a, (E a).PosSemidef) ∧ (∀ b, (F b).PosSemidef) ∧
      ∀ a b, (E a * F b).trace = M a b

/-- Unfolding formula for `HasRealPsdFactorization`. -/
lemma hasRealPsdFactorization_def (M : Matrix m n ℝ) (r : ℕ) :
    HasRealPsdFactorization M r =
      (∃ (E : m → Matrix (Fin r) (Fin r) ℝ) (F : n → Matrix (Fin r) (Fin r) ℝ),
        (∀ a, (E a).PosSemidef) ∧ (∀ b, (F b).PosSemidef) ∧
          ∀ a b, (E a * F b).trace = M a b) := rfl

/-- Characterization of `HasRealPsdFactorization`. -/
@[simp, grind =]
lemma hasRealPsdFactorization_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasRealPsdFactorization M r ↔
      ∃ (E : m → Matrix (Fin r) (Fin r) ℝ) (F : n → Matrix (Fin r) (Fin r) ℝ),
        (∀ a, (E a).PosSemidef) ∧ (∀ b, (F b).PosSemidef) ∧
          ∀ a b, (E a * F b).trace = M a b := Iff.rfl

private lemma trace_mul_nonneg_of_posSemidef {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {E F : Matrix (Fin r) (Fin r) 𝕜} (hE : E.PosSemidef) (hF : F.PosSemidef) :
    0 ≤ (E * F).trace := by
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hE
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hF
  have htr : (Aᴴ * A * (Bᴴ * B)).trace = ((A * Bᴴ)ᴴ * (A * Bᴴ)).trace := by
    calc
      (Aᴴ * A * (Bᴴ * B)).trace = ((Aᴴ * A * Bᴴ) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (Aᴴ * A * Bᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((A * Bᴴ)ᴴ * (A * Bᴴ)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htr]
  exact (Matrix.posSemidef_conjTranspose_mul_self (A * Bᴴ)).trace_nonneg

private lemma posSemidef_map_ofReal {r : ℕ} {E : Matrix (Fin r) (Fin r) ℝ} (hE : E.PosSemidef) :
    (E.map Complex.ofReal).PosSemidef := by
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hE
  let Ac : Matrix (Fin r) (Fin r) ℂ := A.map Complex.ofReal
  have hmap : (Aᴴ * A).map Complex.ofReal = Acᴴ * Ac := by
    ext i j
    simp only [Ac, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, star_trivial, Complex.star_def, Complex.conj_ofReal]
  rw [hmap]
  exact Matrix.posSemidef_conjTranspose_mul_self Ac

private def padFinMatrix {𝕜 : Type*} [Zero 𝕜] {r s : ℕ}
    (E : Matrix (Fin r) (Fin r) 𝕜) : Matrix (Fin s) (Fin s) 𝕜 :=
  Matrix.of fun i j ↦
    if hi : i.1 < r then if hj : j.1 < r then E ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

private lemma posSemidef_padFinMatrix {𝕜 : Type*} [RCLike 𝕜] {r s : ℕ} (hrs : r ≤ s)
    {E : Matrix (Fin r) (Fin r) 𝕜} (hE : E.PosSemidef) :
    (padFinMatrix (s := s) E).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [padFinMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · simp only [hi, hj, ↓reduceDIte]; exact hE.isHermitian.apply ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · let x' : Fin r → 𝕜 := fun i ↦ x (Fin.castLE hrs i)
    have hq : star x ⬝ᵥ padFinMatrix (s := s) E *ᵥ x = star x' ⬝ᵥ E *ᵥ x' := by
      simp only [dotProduct, Matrix.mulVec, padFinMatrix, Matrix.of_apply, Pi.star_apply]
      rw [sum_fin_pad_zero hrs _ fun i hi ↦ by simp [not_lt_of_ge hi]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_fin_pad_zero hrs _ fun j hj ↦ by simp [not_lt_of_ge hj]]
      simp [x', i.isLt]
    rw [hq]
    exact hE.dotProduct_mulVec_nonneg x'

private lemma trace_mul_padFinMatrix {𝕜 : Type*} [RCLike 𝕜] {r s : ℕ} (hrs : r ≤ s)
    (E F : Matrix (Fin r) (Fin r) 𝕜) :
    (padFinMatrix (s := s) E * padFinMatrix (s := s) F).trace = (E * F).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, padFinMatrix, Matrix.of_apply]
  rw [sum_fin_pad_zero hrs _ fun i hi ↦ by simp [not_lt_of_ge hi]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_fin_pad_zero hrs _ fun k hk ↦ by simp [not_lt_of_ge hk]]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [i.isLt, k.isLt]

/-- Every real PSD factorization of size $r$ induces a complex PSD factorization of size $r$ by
casting matrix entries from $\mathbb{R}$ to $\mathbb{C}$. -/
lemma HasRealPsdFactorization.hasPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (h : HasRealPsdFactorization M r) : HasPsdFactorization M r := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  refine ⟨fun a ↦ (E a).map Complex.ofReal, fun b ↦ (F b).map Complex.ofReal,
    fun a ↦ posSemidef_map_ofReal (hE a), fun b ↦ posSemidef_map_ofReal (hF b), fun a b ↦ ?_⟩
  rw [← htr a b]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Every nonnegative rank-one sum decomposition of length $r$ yields a real PSD factorization of
size $r$ using diagonal PSD matrices. -/
lemma HasNonnegRankOneSum.hasRealPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegRankOneSum M r) : HasRealPsdFactorization M r := by
  rcases h with ⟨u, v, hu, hv, rfl⟩
  refine ⟨fun a ↦ Matrix.diagonal (fun z ↦ u z a), fun b ↦ Matrix.diagonal (fun z ↦ v z b),
    fun a ↦ Matrix.PosSemidef.diagonal (fun z ↦ hu z a),
    fun b ↦ Matrix.PosSemidef.diagonal (fun z ↦ hv z b), fun a b ↦ ?_⟩
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

/-- Every nonnegative rank-one sum decomposition of length $r$ yields a complex PSD factorization of
size $r$. -/
lemma HasNonnegRankOneSum.hasPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (h : HasNonnegRankOneSum M r) : HasPsdFactorization M r :=
  h.hasRealPsdFactorization.hasPsdFactorization

/-- Every matrix admitting a real PSD factorization is entrywise nonnegative. -/
lemma HasRealPsdFactorization.isNonnegMatrix {M : Matrix m n ℝ} {r : ℕ}
    (h : HasRealPsdFactorization M r) : IsNonnegMatrix M := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  exact fun a b ↦ htr a b ▸ trace_mul_nonneg_of_posSemidef (hE a) (hF b)

/-- Every matrix admitting a complex PSD factorization is entrywise nonnegative. -/
lemma HasPsdFactorization.isNonnegMatrix {M : Matrix m n ℝ} {r : ℕ}
    (h : HasPsdFactorization M r) : IsNonnegMatrix M := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  intro a b
  exact Complex.zero_le_real.mp (htr a b ▸ trace_mul_nonneg_of_posSemidef (hE a) (hF b))

/-- Transposing a matrix preserves real PSD factorizations. -/
lemma HasRealPsdFactorization.transpose {M : Matrix m n ℝ} {r : ℕ}
    (h : HasRealPsdFactorization M r) : HasRealPsdFactorization Mᵀ r := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  exact ⟨F, E, hF, hE, fun b a ↦ by rw [Matrix.trace_mul_comm, htr a b]; rfl⟩

/-- A matrix admits a real PSD factorization of size $r$ if and only if its transpose does. -/
lemma hasRealPsdFactorization_transpose_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasRealPsdFactorization Mᵀ r ↔ HasRealPsdFactorization M r :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Transposing a matrix preserves complex PSD factorizations. -/
lemma HasPsdFactorization.transpose {M : Matrix m n ℝ} {r : ℕ}
    (h : HasPsdFactorization M r) : HasPsdFactorization Mᵀ r := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  exact ⟨F, E, hF, hE, fun b a ↦ by rw [Matrix.trace_mul_comm, htr a b]; rfl⟩

/-- A matrix admits a complex PSD factorization of size $r$ if and only if its transpose does. -/
lemma hasPsdFactorization_transpose_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasPsdFactorization Mᵀ r ↔ HasPsdFactorization M r :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Reindexing rows and columns preserves real PSD factorizations. -/
lemma HasRealPsdFactorization.submatrix {m₀ n₀ : Type*} {M : Matrix m n ℝ} {r : ℕ}
    (h : HasRealPsdFactorization M r) (f : m₀ → m) (g : n₀ → n) :
    HasRealPsdFactorization (M.submatrix f g) r := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  exact ⟨fun a ↦ E (f a), fun b ↦ F (g b), fun a ↦ hE (f a), fun b ↦ hF (g b),
    fun a b ↦ htr (f a) (g b)⟩

/-- Reindexing rows and columns preserves complex PSD factorizations. -/
lemma HasPsdFactorization.submatrix {m₀ n₀ : Type*} {M : Matrix m n ℝ} {r : ℕ}
    (h : HasPsdFactorization M r) (f : m₀ → m) (g : n₀ → n) :
    HasPsdFactorization (M.submatrix f g) r := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  exact ⟨fun a ↦ E (f a), fun b ↦ F (g b), fun a ↦ hE (f a), fun b ↦ hF (g b),
    fun a b ↦ htr (f a) (g b)⟩

/-- Equivalences of row and column index types preserve real PSD factorizations. -/
lemma hasRealPsdFactorization_submatrix_equiv_iff {m₀ n₀ : Type*} {M : Matrix m n ℝ} {r : ℕ}
    (em : m₀ ≃ m) (en : n₀ ≃ n) :
    HasRealPsdFactorization (M.submatrix em en) r ↔ HasRealPsdFactorization M r :=
  ⟨fun h ↦ by simpa [Matrix.submatrix_submatrix] using h.submatrix em.symm en.symm,
    fun h ↦ h.submatrix em en⟩

/-- Equivalences of row and column index types preserve complex PSD factorizations. -/
lemma hasPsdFactorization_submatrix_equiv_iff {m₀ n₀ : Type*} {M : Matrix m n ℝ} {r : ℕ}
    (em : m₀ ≃ m) (en : n₀ ≃ n) :
    HasPsdFactorization (M.submatrix em en) r ↔ HasPsdFactorization M r :=
  ⟨fun h ↦ by simpa [Matrix.submatrix_submatrix] using h.submatrix em.symm en.symm,
    fun h ↦ h.submatrix em en⟩

/-- Padding with zero blocks lifts a real PSD factorization of size $r$ to any size $s \ge r$. -/
lemma HasRealPsdFactorization.mono {M : Matrix m n ℝ} {r s : ℕ}
    (h : HasRealPsdFactorization M r) (hrs : r ≤ s) : HasRealPsdFactorization M s := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  exact ⟨fun a ↦ padFinMatrix (s := s) (E a), fun b ↦ padFinMatrix (s := s) (F b),
    fun a ↦ posSemidef_padFinMatrix hrs (hE a), fun b ↦ posSemidef_padFinMatrix hrs (hF b),
    fun a b ↦ by rw [trace_mul_padFinMatrix hrs (E a) (F b), htr a b]⟩

/-- Padding with zero blocks lifts a complex PSD factorization of size $r$ to any size $s \ge r$. -/
lemma HasPsdFactorization.mono {M : Matrix m n ℝ} {r s : ℕ}
    (h : HasPsdFactorization M r) (hrs : r ≤ s) : HasPsdFactorization M s := by
  rcases h with ⟨E, F, hE, hF, htr⟩
  exact ⟨fun a ↦ padFinMatrix (s := s) (E a), fun b ↦ padFinMatrix (s := s) (F b),
    fun a ↦ posSemidef_padFinMatrix hrs (hE a), fun b ↦ posSemidef_padFinMatrix hrs (hF b),
    fun a b ↦ by rw [trace_mul_padFinMatrix hrs (E a) (F b), htr a b]⟩

/-- A real matrix has a real PSD factorization of size $0$ if and only if it is the zero
matrix. -/
lemma hasRealPsdFactorization_zero_iff {M : Matrix m n ℝ} :
    HasRealPsdFactorization M 0 ↔ M = 0 := by
  refine ⟨fun ⟨_, _, _, _, htr⟩ ↦ ?_, fun hM ↦ ?_⟩
  · ext a b; have h := htr a b; simp at h; exact h.symm
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Matrix.PosSemidef.zero,
      fun _ ↦ Matrix.PosSemidef.zero, fun a b ↦ by simp [hM]⟩

/-- A real matrix has a complex PSD factorization of size $0$ if and only if it is the zero
matrix. -/
lemma hasPsdFactorization_zero_iff {M : Matrix m n ℝ} :
    HasPsdFactorization M 0 ↔ M = 0 := by
  refine ⟨fun ⟨_, _, _, _, htr⟩ ↦ ?_, fun hM ↦ ?_⟩
  · ext a b
    have h := htr a b
    simp only [Matrix.trace_fin_zero] at h
    exact Complex.ofReal_eq_zero.mp h.symm
  · exact (hasRealPsdFactorization_zero_iff.mpr hM).hasPsdFactorization

/-- The complex positive semidefinite rank $\mathrm{rank}_{\mathrm{PSD}}[M]$ of a real matrix
$M$. -/
noncomputable def psdRank (M : Matrix m n ℝ) : ℕ :=
  sInf {r : ℕ | HasPsdFactorization M r}

/-- Unfolding formula for `psdRank`. -/
lemma psdRank_def (M : Matrix m n ℝ) :
    psdRank M = sInf {r : ℕ | HasPsdFactorization M r} := rfl

/-- The real positive semidefinite rank $\mathrm{rank}_{\mathrm{PSD}}^{\mathbb{R}}[M]$ of a
real matrix $M$. -/
noncomputable def realPsdRank (M : Matrix m n ℝ) : ℕ :=
  sInf {r : ℕ | HasRealPsdFactorization M r}

/-- Unfolding formula for `realPsdRank`. -/
lemma realPsdRank_def (M : Matrix m n ℝ) :
    realPsdRank M = sInf {r : ℕ | HasRealPsdFactorization M r} := rfl

/-- Any real PSD factorization of size $r$ witnesses `realPsdRank M ≤ r`. -/
lemma realPsdRank_le_of_hasRealPsdFactorization {M : Matrix m n ℝ}
    {r : ℕ} (h : HasRealPsdFactorization M r) : realPsdRank M ≤ r := Nat.sInf_le h

/-- Any complex PSD factorization of size $r$ witnesses `psdRank M ≤ r`. -/
lemma psdRank_le_of_hasPsdFactorization {M : Matrix m n ℝ}
    {r : ℕ} (h : HasPsdFactorization M r) : psdRank M ≤ r := Nat.sInf_le h

/-- Every nonnegative matrix with finitely many rows attains its real PSD rank. -/
lemma IsNonnegMatrix.exists_hasRealPsdFactorization_realPsdRank [Finite m]
    {M : Matrix m n ℝ} (hM : IsNonnegMatrix M) :
    HasRealPsdFactorization M (realPsdRank M) := by
  have := Fintype.ofFinite m
  rw [realPsdRank_def]
  exact Nat.sInf_mem (s := {r : ℕ | HasRealPsdFactorization M r})
    ⟨Fintype.card m, hM.hasNonnegRankOneSum_card_left.hasRealPsdFactorization⟩

/-- Every nonnegative matrix with finitely many rows attains its complex PSD rank. -/
lemma IsNonnegMatrix.exists_hasPsdFactorization_psdRank [Finite m]
    {M : Matrix m n ℝ} (hM : IsNonnegMatrix M) : HasPsdFactorization M (psdRank M) := by
  have := Fintype.ofFinite m
  rw [psdRank_def]
  exact Nat.sInf_mem (s := {r : ℕ | HasPsdFactorization M r})
    ⟨Fintype.card m, hM.hasNonnegRankOneSum_card_left.hasPsdFactorization⟩

/-- For a nonnegative matrix $M$ with finitely many rows, `realPsdRank M` is the least natural
number $r$ such that `HasRealPsdFactorization M r`. -/
lemma IsNonnegMatrix.isLeast_realPsdRank [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : IsLeast {r : ℕ | HasRealPsdFactorization M r} (realPsdRank M) :=
  ⟨hM.exists_hasRealPsdFactorization_realPsdRank, fun _ hr ↦ Nat.sInf_le hr⟩

/-- For a nonnegative matrix $M$ with finitely many rows, `psdRank M` is the least natural
number $r$ such that `HasPsdFactorization M r`. -/
lemma IsNonnegMatrix.isLeast_psdRank [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : IsLeast {r : ℕ | HasPsdFactorization M r} (psdRank M) :=
  ⟨hM.exists_hasPsdFactorization_psdRank, fun _ hr ↦ Nat.sInf_le hr⟩

/-- For a nonnegative matrix $M$ with finitely many rows, `realPsdRank M ≤ r` if and only if $M$
admits a real PSD factorization of size $r$. -/
lemma IsNonnegMatrix.realPsdRank_le_iff [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) {r : ℕ} : realPsdRank M ≤ r ↔ HasRealPsdFactorization M r :=
  ⟨fun hr ↦ hM.exists_hasRealPsdFactorization_realPsdRank.mono hr,
    realPsdRank_le_of_hasRealPsdFactorization⟩

/-- For a nonnegative matrix $M$ with finitely many rows, `psdRank M ≤ r` if and only if $M$
admits a complex PSD factorization of size $r$. -/
lemma IsNonnegMatrix.psdRank_le_iff [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) {r : ℕ} : psdRank M ≤ r ↔ HasPsdFactorization M r :=
  ⟨fun hr ↦ hM.exists_hasPsdFactorization_psdRank.mono hr, psdRank_le_of_hasPsdFactorization⟩

/-- For every nonnegative matrix $M$ with finitely many rows, the complex PSD rank is at most the
real PSD rank. -/
theorem IsNonnegMatrix.psdRank_le_realPsdRank [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : psdRank M ≤ realPsdRank M :=
  psdRank_le_of_hasPsdFactorization
    hM.exists_hasRealPsdFactorization_realPsdRank.hasPsdFactorization

/-- For every nonnegative matrix $M$ with finitely many rows, the real PSD rank is at most the
nonnegative rank. -/
theorem IsNonnegMatrix.realPsdRank_le_nonnegRank [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : realPsdRank M ≤ nonnegRank M :=
  realPsdRank_le_of_hasRealPsdFactorization
    hM.exists_hasNonnegRankOneSum_nonnegRank.hasRealPsdFactorization

/-- For every nonnegative matrix $M$ with finitely many rows, the complex PSD rank is at most the
nonnegative rank: $\mathrm{rank}_{\mathrm{PSD}}[M] \le \mathrm{rank}_+[M]$. -/
theorem IsNonnegMatrix.psdRank_le_nonnegRank [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : psdRank M ≤ nonnegRank M :=
  hM.psdRank_le_realPsdRank.trans hM.realPsdRank_le_nonnegRank

/-- Transposition preserves real PSD rank. -/
@[simp]
lemma realPsdRank_transpose (M : Matrix m n ℝ) :
    realPsdRank Mᵀ = realPsdRank M := by
  simp only [realPsdRank_def, show {r : ℕ | HasRealPsdFactorization Mᵀ r} =
    {r : ℕ | HasRealPsdFactorization M r} from
    Set.ext fun _ ↦ hasRealPsdFactorization_transpose_iff]

/-- Transposition preserves complex PSD rank. -/
@[simp]
lemma psdRank_transpose (M : Matrix m n ℝ) :
    psdRank Mᵀ = psdRank M := by
  simp only [psdRank_def, show {r : ℕ | HasPsdFactorization Mᵀ r} =
    {r : ℕ | HasPsdFactorization M r} from Set.ext fun _ ↦ hasPsdFactorization_transpose_iff]

/-- Equivalences of row and column index types preserve real PSD rank. -/
@[simp]
lemma realPsdRank_submatrix_equiv {m₀ n₀ : Type*}
    (M : Matrix m n ℝ) (em : m₀ ≃ m) (en : n₀ ≃ n) :
    realPsdRank (M.submatrix em en) = realPsdRank M := by
  simp only [realPsdRank_def, show {r : ℕ | HasRealPsdFactorization (M.submatrix em en) r} =
    {r : ℕ | HasRealPsdFactorization M r} from
    Set.ext fun _ ↦ hasRealPsdFactorization_submatrix_equiv_iff em en]

/-- Equivalences of row and column index types preserve complex PSD rank. -/
@[simp]
lemma psdRank_submatrix_equiv {m₀ n₀ : Type*}
    (M : Matrix m n ℝ) (em : m₀ ≃ m) (en : n₀ ≃ n) :
    psdRank (M.submatrix em en) = psdRank M := by
  simp only [psdRank_def, show {r : ℕ | HasPsdFactorization (M.submatrix em en) r} =
    {r : ℕ | HasPsdFactorization M r} from
    Set.ext fun _ ↦ hasPsdFactorization_submatrix_equiv_iff em en]

/-- The zero matrix has real PSD rank $0$. -/
@[simp]
lemma realPsdRank_zero : realPsdRank (0 : Matrix m n ℝ) = 0 :=
  Nat.eq_zero_of_le_zero
    (realPsdRank_le_of_hasRealPsdFactorization (hasRealPsdFactorization_zero_iff.mpr rfl))

/-- The zero matrix has complex PSD rank $0$. -/
@[simp]
lemma psdRank_zero : psdRank (0 : Matrix m n ℝ) = 0 :=
  Nat.eq_zero_of_le_zero
    (psdRank_le_of_hasPsdFactorization (hasPsdFactorization_zero_iff.mpr rfl))

/-- A nonnegative matrix with finitely many rows has real PSD rank $0$ if and only if it is the
zero matrix. -/
lemma IsNonnegMatrix.realPsdRank_eq_zero_iff [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : realPsdRank M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := hM.exists_hasRealPsdFactorization_realPsdRank
  rw [h] at h0
  exact hasRealPsdFactorization_zero_iff.mp h0

/-- A nonnegative matrix with finitely many rows has complex PSD rank $0$ if and only if it is the
zero matrix. -/
lemma IsNonnegMatrix.psdRank_eq_zero_iff [Finite m] {M : Matrix m n ℝ}
    (hM : IsNonnegMatrix M) : psdRank M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := hM.exists_hasPsdFactorization_psdRank
  rw [h] at h0
  exact hasPsdFactorization_zero_iff.mp h0

/-- Every joint probability matrix has real PSD rank at least $1$. -/
lemma IsJointProbMatrix.pos_realPsdRank [Fintype m] [Fintype n] {P : Matrix m n ℝ}
    (hP : IsJointProbMatrix P) : 1 ≤ realPsdRank P := by
  rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
  exact fun hz ↦ hP.ne_zero (hP.isNonnegMatrix.realPsdRank_eq_zero_iff.mp hz)

/-- Every joint probability matrix has complex PSD rank at least $1$. -/
lemma IsJointProbMatrix.pos_psdRank [Fintype m] [Fintype n] {P : Matrix m n ℝ}
    (hP : IsJointProbMatrix P) : 1 ≤ psdRank P := by
  rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
  exact fun hz ↦ hP.ne_zero (hP.isNonnegMatrix.psdRank_eq_zero_iff.mp hz)

end PositiveSemidefiniteRank

section TableOneExample

/-- The $3 \times 3$ off-diagonal uniform joint probability distribution with diagonal entries $0$
and off-diagonal entries $1/6$. -/
noncomputable def tableOneDist : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x = y then 0 else (1 / 6 : ℝ)

/-- Unfolding formula for `tableOneDist`. -/
lemma tableOneDist_def :
    tableOneDist = Matrix.of fun x y ↦ if x = y then 0 else (1 / 6 : ℝ) := rfl

/-- Pointwise evaluation of `tableOneDist`. -/
@[simp, grind =]
lemma tableOneDist_apply (x y : Fin 3) :
    tableOneDist x y = if x = y then 0 else (1 / 6 : ℝ) := rfl

/-- `tableOneDist` is a joint probability matrix on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$. -/
lemma isJointProbMatrix_tableOneDist : IsJointProbMatrix tableOneDist := by
  rw [isJointProbMatrix_iff]
  refine ⟨fun x y ↦ by simp only [tableOneDist_apply]; split_ifs <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_three, tableOneDist_apply]
  norm_num

/-- `tableOneDist` is entrywise nonnegative. -/
lemma isNonnegMatrix_tableOneDist : IsNonnegMatrix tableOneDist :=
  isJointProbMatrix_tableOneDist.isNonnegMatrix

/-- The determinant of `tableOneDist` equals $1/108$. -/
lemma det_tableOneDist : tableOneDist.det = (1 / 108 : ℝ) := by
  rw [Matrix.det_fin_three]
  norm_num

/-- The linear rank of `tableOneDist` equals $3$. -/
theorem rank_tableOneDist : tableOneDist.rank = 3 := by
  have hdet : tableOneDist.det ≠ 0 := by rw [det_tableOneDist]; norm_num
  simpa using Matrix.rank_of_det_ne_zero hdet

/-- The nonnegative rank of `tableOneDist` equals $3$. -/
theorem nonnegRank_tableOneDist : nonnegRank tableOneDist = 3 := by
  have hle : nonnegRank tableOneDist ≤ 3 := by
    simpa using isNonnegMatrix_tableOneDist.nonnegRank_le_card_left
  have hge : 3 ≤ nonnegRank tableOneDist := by
    simpa [rank_tableOneDist] using isNonnegMatrix_tableOneDist.rank_le_nonnegRank
  omega

private noncomputable def tableOneU (a : Fin 3) : Fin 2 → ℝ :=
  match a with
  | 0 => fun i ↦ if i = 0 then 2 else 0
  | 1 => fun i ↦ if i = 0 then -1 else Real.sqrt 3
  | 2 => fun i ↦ if i = 0 then -1 else -Real.sqrt 3

private noncomputable def tableOneV (b : Fin 3) : Fin 2 → ℝ :=
  match b with
  | 0 => fun i ↦ if i = 0 then 0 else 2
  | 1 => fun i ↦ if i = 0 then -Real.sqrt 3 else -1
  | 2 => fun i ↦ if i = 0 then Real.sqrt 3 else -1

private noncomputable def tableOneE (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 72 : ℝ) • Matrix.vecMulVec (tableOneU a) (tableOneU a)

private noncomputable def tableOneF (b : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (tableOneV b) (tableOneV b)

private lemma tableOne_trace_eq (a b : Fin 3) :
    (tableOneE a * tableOneF b).trace = tableOneDist a b := by
  have htrace :
      (tableOneE a * tableOneF b).trace =
        (1 / 72 : ℝ) * (∑ i : Fin 2, tableOneU a i * tableOneV b i) ^ 2 := by
    simp only [tableOneE, tableOneF, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_two]
    ring
  rw [htrace, Fin.sum_univ_two]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp [tableOneU, tableOneV, tableOneDist_apply] <;> ring_nf <;> norm_num [hsq]

/-- `tableOneDist` admits a real PSD factorization of size $2$. -/
lemma hasRealPsdFactorization_tableOneDist_two : HasRealPsdFactorization tableOneDist 2 := by
  refine ⟨tableOneE, tableOneF, fun a ↦ ?_, fun b ↦ ?_, tableOne_trace_eq⟩
  · refine Matrix.PosSemidef.smul ?_ (by norm_num)
    simpa using Matrix.posSemidef_vecMulVec_self_star (tableOneU a)
  · dsimp only [tableOneF]
    simpa using Matrix.posSemidef_vecMulVec_self_star (tableOneV b)

/-- `tableOneDist` admits a complex PSD factorization of size $2$. -/
lemma hasPsdFactorization_tableOneDist_two : HasPsdFactorization tableOneDist 2 :=
  hasRealPsdFactorization_tableOneDist_two.hasPsdFactorization

/-- `tableOneDist` does not admit a complex PSD factorization of size $1$. -/
lemma not_hasPsdFactorization_tableOneDist_one : ¬ HasPsdFactorization tableOneDist 1 := by
  rintro ⟨E, F, _, _, htr⟩
  have h01 : E 0 0 0 * F 1 0 0 = (1 / 6 : ℂ) := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, tableOneDist_apply] using htr 0 1
  have h10 : E 1 0 0 * F 0 0 0 = (1 / 6 : ℂ) := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, tableOneDist_apply] using htr 1 0
  have h00 : E 0 0 0 * F 0 0 0 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, tableOneDist_apply] using htr 0 0
  have hE0 : E 0 0 0 ≠ 0 := left_ne_zero_of_mul (by rw [h01]; norm_num)
  have hF0 : F 0 0 0 ≠ 0 := right_ne_zero_of_mul (by rw [h10]; norm_num)
  exact mul_ne_zero hE0 hF0 h00

/-- `tableOneDist` does not admit a real PSD factorization of size $1$. -/
lemma not_hasRealPsdFactorization_tableOneDist_one :
    ¬ HasRealPsdFactorization tableOneDist 1 :=
  fun h ↦ not_hasPsdFactorization_tableOneDist_one h.hasPsdFactorization

/-- The complex PSD rank of `tableOneDist` equals $2$. -/
theorem psdRank_tableOneDist : psdRank tableOneDist = 2 := by
  have hle : psdRank tableOneDist ≤ 2 :=
    psdRank_le_of_hasPsdFactorization hasPsdFactorization_tableOneDist_two
  have hgt : ¬ psdRank tableOneDist ≤ 1 := by
    rw [isNonnegMatrix_tableOneDist.psdRank_le_iff]
    exact not_hasPsdFactorization_tableOneDist_one
  omega

/-- The real PSD rank of `tableOneDist` equals $2$. -/
theorem realPsdRank_tableOneDist : realPsdRank tableOneDist = 2 := by
  have hle : realPsdRank tableOneDist ≤ 2 :=
    realPsdRank_le_of_hasRealPsdFactorization hasRealPsdFactorization_tableOneDist_two
  have hge : 2 ≤ realPsdRank tableOneDist :=
    psdRank_tableOneDist ▸ isNonnegMatrix_tableOneDist.psdRank_le_realPsdRank
  omega

/-- For `tableOneDist`, the complex PSD rank is strictly less than the nonnegative rank
($2 < 3$). -/
theorem psdRank_tableOneDist_lt_nonnegRank :
    psdRank tableOneDist < nonnegRank tableOneDist := by
  rw [psdRank_tableOneDist, nonnegRank_tableOneDist]
  norm_num

/-- For `tableOneDist`, the real PSD rank is strictly less than the nonnegative rank
($2 < 3$). -/
theorem realPsdRank_tableOneDist_lt_nonnegRank :
    realPsdRank tableOneDist < nonnegRank tableOneDist := by
  rw [realPsdRank_tableOneDist, nonnegRank_tableOneDist]
  norm_num

end TableOneExample

end Papers.arxiv_2109_05656
