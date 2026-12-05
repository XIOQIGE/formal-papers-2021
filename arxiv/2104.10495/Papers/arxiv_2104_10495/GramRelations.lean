module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Frolkina, "Most Cantor sets in
   $\mathbb R^N$ are in general position with respect to all projections", arXiv:2104.10495,
   https://arxiv.org/abs/2104.10495, DOI: https://doi.org/10.4064/ba221106-7-11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Admissible Arrays, Difference-Vector Systems, and Gram-Determinant Relations

Formalizes admissible integer arrays $(k; s; i_1, \dots, i_s)$, difference-vector systems
$\mathcal{V}(A_1, \dots, A_q)$, and the closed nowhere-dense sets $R_{k; s; i_1, \dots, i_s}$
from Olga Frolkina, *Most Cantor sets in $\mathbb{R}^N$ are in general position with respect to
all projections* (`arXiv:2104.10495v2`, Section 3.3).

## Main declarations (all in `namespace Papers.arxiv_2104_10495`)

* `IsAdmissibleArray`, `AdmissibleArray`, `isAdmissibleArray_of_card_blocks`,
  `isAdmissibleArray_singleton`, `isAdmissibleArray_sub_one_singleton`,
  `nonempty_admissibleArray_of_two_le_rank`.
* `pointDiffSet`, `span_pointDiffSet_eq_vectorSpan`, `sub_mem_span_pointDiffSet`,
  `BlockTupleIdx`, `BlockDiffIdx`, `blockDiffVec`, `continuous_blockDiffVec`,
  `range_blockDiffVec_eq_iUnion_pointDiffSet`, `finiteDimensional_span_blockDiffVec`,
  `block_sub_mem_span_blockDiffVec`, `blockTupleHomeomorphFin`.
* `gramRelationSet`, `mem_gramRelationSet_of_range_subset_submodule`,
  `mem_compl_gramRelationSet_iff_exists_det_gram_ne_zero`, `isOpen_compl_gramRelationSet`,
  `isClosed_gramRelationSet`, `dense_compl_gramRelationSet`, `isNowhereDense_gramRelationSet`.
* `AdmissibleArray.relationSet`, `AdmissibleArray.isClosed_relationSet`,
  `AdmissibleArray.isNowhereDense_relationSet`, `AdmissibleArray.isOpen_compl_relationSet`,
  `AdmissibleArray.dense_compl_relationSet`.

## Source correspondence

`main.tex` (Section 3.3, lines 483–568):
- Admissible arrays (`main.tex:483–502`): `IsAdmissibleArray`, `AdmissibleArray`.
- Difference-vector systems (`main.tex:503–536`): `pointDiffSet`, `span_pointDiffSet_eq_vectorSpan`,
  `BlockTupleIdx`, `BlockDiffIdx`, `blockDiffVec`, `range_blockDiffVec_eq_iUnion_pointDiffSet`,
  `gramRelationSet`.
- Closedness and nowhere-density (`main.tex:538–568`):
  `mem_compl_gramRelationSet_iff_exists_det_gram_ne_zero`, `isOpen_compl_gramRelationSet`,
  `isClosed_gramRelationSet`, `dense_compl_gramRelationSet`, `isNowhereDense_gramRelationSet`.
- Helper admissible arrays: `isAdmissibleArray_of_card_blocks`, `isAdmissibleArray_singleton`,
  `isAdmissibleArray_sub_one_singleton`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_10495

open scoped RealInnerProductSpace

/-! ### 1. Admissible Arrays -/

section AdmissibleArrays

/-- An integer array `(k; s; i₁, ..., iₛ)` is admissible for a real vector space `E` when
`0 < k`, `(k : Cardinal) < Module.rank ℝ E`, `1 ≤ s`, every block length satisfies `2 ≤ i j`,
and the total difference-vector count satisfies `k + 1 ≤ ∑ j : Fin s, (i j - 1)`. -/
@[expose] def IsAdmissibleArray (E : Type*) [AddCommGroup E] [Module ℝ E]
    (k s : ℕ) (i : Fin s → ℕ) : Prop :=
  0 < k ∧ (k : Cardinal) < Module.rank ℝ E ∧ 1 ≤ s ∧ (∀ j, 2 ≤ i j) ∧
    k + 1 ≤ ∑ j : Fin s, (i j - 1)

/-- Bundled admissible integer array `(k; s; i₁, ..., iₛ)` for a real vector space `E`. -/
@[ext]
structure AdmissibleArray (E : Type*) [AddCommGroup E] [Module ℝ E] : Type where
  /-- The subspace dimension bound `k`. -/
  k : ℕ
  /-- The number of blocks `s`. -/
  s : ℕ
  /-- The block sizes `i₁, ..., iₛ`. -/
  i : Fin s → ℕ
  /-- Proof that `(k; s; i)` satisfies `IsAdmissibleArray`. -/
  admissible : IsAdmissibleArray E k s i

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Definitional unfolding of `IsAdmissibleArray`. -/
lemma isAdmissibleArray_def {k s : ℕ} {i : Fin s → ℕ} :
    IsAdmissibleArray E k s i ↔
      0 < k ∧ (k : Cardinal) < Module.rank ℝ E ∧ 1 ≤ s ∧ (∀ j, 2 ≤ i j) ∧
        k + 1 ≤ ∑ j : Fin s, (i j - 1) :=
  Iff.rfl

/-- Characterization of `IsAdmissibleArray`. -/
@[simp, grind =]
lemma isAdmissibleArray_iff {k s : ℕ} {i : Fin s → ℕ} :
    IsAdmissibleArray E k s i ↔
      0 < k ∧ (k : Cardinal) < Module.rank ℝ E ∧ 1 ≤ s ∧ (∀ j, 2 ≤ i j) ∧
        k + 1 ≤ ∑ j : Fin s, (i j - 1) :=
  Iff.rfl

namespace AdmissibleArray

/-- The underlying admissibility property of an `AdmissibleArray`. -/
lemma isAdmissible (arr : AdmissibleArray E) : IsAdmissibleArray E arr.k arr.s arr.i :=
  arr.admissible

/-- Positivity of `arr.k`. -/
lemma k_pos (arr : AdmissibleArray E) : 0 < arr.k := arr.admissible.1

/-- Strict rank upper bound `(arr.k : Cardinal) < Module.rank ℝ E`. -/
lemma k_lt_rank (arr : AdmissibleArray E) : (arr.k : Cardinal) < Module.rank ℝ E :=
  arr.admissible.2.1

/-- Lower bound `1 ≤ arr.s` on the number of blocks. -/
lemma one_le_s (arr : AdmissibleArray E) : 1 ≤ arr.s := arr.admissible.2.2.1

/-- Lower bound `2 ≤ arr.i j` on every block size. -/
lemma two_le_i (arr : AdmissibleArray E) (j : Fin arr.s) : 2 ≤ arr.i j :=
  arr.admissible.2.2.2.1 j

/-- Total difference-vector count lower bound `arr.k + 1 ≤ ∑ j, (arr.i j - 1)`. -/
lemma k_add_one_le_sum (arr : AdmissibleArray E) :
    arr.k + 1 ≤ ∑ j : Fin arr.s, (arr.i j - 1) :=
  arr.admissible.2.2.2.2

instance instCountable : Countable (AdmissibleArray E) :=
  Function.Injective.countable
    (f := fun a : AdmissibleArray E ↦ (a.k, (⟨a.s, a.i⟩ : Σ s : ℕ, Fin s → ℕ)))
    fun a b h ↦ by
      rcases a with ⟨k₁, s₁, i₁, _⟩
      rcases b with ⟨k₂, s₂, i₂, _⟩
      simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, rfl, hi⟩
      rw [heq_iff_eq] at hi
      subst hi
      rfl

end AdmissibleArray

/-- Admissibility of `(k; k + 1; φ)` whenever `0 < k`, `(k : Cardinal) < Module.rank ℝ E`, and
each block size satisfies `2 ≤ φ j`. -/
theorem isAdmissibleArray_of_card_blocks {k : ℕ} (hk : 0 < k)
    (hrank : (k : Cardinal) < Module.rank ℝ E) {φ : Fin (k + 1) → ℕ}
    (hφ : ∀ j, 2 ≤ φ j) :
    IsAdmissibleArray E k (k + 1) φ := by
  refine ⟨hk, hrank, by omega, hφ, ?_⟩
  calc
    k + 1 = ∑ _j : Fin (k + 1), 1 := by simp
    _ ≤ ∑ j : Fin (k + 1), (φ j - 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := hφ j
      omega

/-- Admissibility of the single-block array `(k; 1; k + 2)` whenever `0 < k` and
`(k : Cardinal) < Module.rank ℝ E`. -/
theorem isAdmissibleArray_singleton {k : ℕ} (hk : 0 < k)
    (hrank : (k : Cardinal) < Module.rank ℝ E) :
    IsAdmissibleArray E k 1 ![k + 2] := by
  refine ⟨hk, hrank, le_rfl, ?_, by simp⟩
  intro j
  fin_cases j
  simp

/-- Admissibility of `(d - 1; 1; d + 1)` whenever `2 ≤ d` and
`(d : Cardinal) ≤ Module.rank ℝ E`. -/
theorem isAdmissibleArray_sub_one_singleton {d : ℕ} (hd : 2 ≤ d)
    (hrank : (d : Cardinal) ≤ Module.rank ℝ E) :
    IsAdmissibleArray E (d - 1) 1 ![d + 1] := by
  have hk : 0 < d - 1 := by omega
  have hlt : ((d - 1 : ℕ) : Cardinal) < Module.rank ℝ E :=
    (Nat.cast_lt.mpr (by omega)).trans_le hrank
  refine ⟨hk, hlt, le_rfl, ?_, by simp; omega⟩
  intro j
  fin_cases j
  simp
  omega

/-- Any real vector space of rank at least `2` admits an admissible array (`k = 1`, `s = 1`,
block size `3`). -/
theorem nonempty_admissibleArray_of_two_le_rank (hrank : (2 : Cardinal) ≤ Module.rank ℝ E) :
    Nonempty (AdmissibleArray E) :=
  ⟨⟨1, 1, ![3], isAdmissibleArray_sub_one_singleton (E := E) le_rfl (by simpa using hrank)⟩⟩

end AdmissibleArrays

/-! ### 2. Difference-Vector Systems `𝒱` and Block Indices -/

section DifferenceVectors

variable {E : Type*}

/-- The difference-vector set `𝒱(A₀, ..., A_{q-1}) = {A_r - A₀ | 0 < r < q}` of a `q`-tuple
in `E`. -/
@[expose] def pointDiffSet [AddCommGroup E] {q : ℕ} (A : Fin q → E) : Set E :=
  {v : E | ∃ (hq : 0 < q) (r : Fin q), r.val ≠ 0 ∧ v = A r - A ⟨0, hq⟩}

/-- Definitional unfolding of `pointDiffSet`. -/
lemma pointDiffSet_def [AddCommGroup E] {q : ℕ} (A : Fin q → E) :
    pointDiffSet A =
      {v : E | ∃ (hq : 0 < q) (r : Fin q), r.val ≠ 0 ∧ v = A r - A ⟨0, hq⟩} :=
  rfl

/-- Membership characterization for `pointDiffSet`. -/
@[simp, grind =]
lemma mem_pointDiffSet_iff [AddCommGroup E] {q : ℕ} {A : Fin q → E} {v : E} :
    v ∈ pointDiffSet A ↔
      ∃ (hq : 0 < q) (r : Fin q), r.val ≠ 0 ∧ v = A r - A ⟨0, hq⟩ :=
  Iff.rfl

/-- The difference-vector set of an empty tuple is empty. -/
@[simp]
lemma pointDiffSet_zero [AddCommGroup E] (A : Fin 0 → E) : pointDiffSet A = ∅ := by
  ext v; simp

/-- For `0 < q`, the linear span of `pointDiffSet A` equals `vectorSpan ℝ (Set.range A)`. -/
theorem span_pointDiffSet_eq_vectorSpan [AddCommGroup E] [Module ℝ E] {q : ℕ} (hq : 0 < q)
    (A : Fin q → E) :
    Submodule.span ℝ (pointDiffSet A) = vectorSpan ℝ (Set.range A) := by
  rw [vectorSpan_range_eq_span_range_vsub_right_ne ℝ A ⟨0, hq⟩]
  congr 1
  ext v
  simp only [mem_pointDiffSet_iff, Set.mem_range, Subtype.exists, ne_eq, Fin.ext_iff, vsub_eq_sub]
  exact ⟨fun ⟨_, r, hr, h⟩ ↦ ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ ↦ ⟨hq, r, hr, h.symm⟩⟩

/-- Every pairwise difference `A r₁ - A r₂` lies in `Submodule.span ℝ (pointDiffSet A)`. -/
theorem sub_mem_span_pointDiffSet [AddCommGroup E] [Module ℝ E] {q : ℕ} (A : Fin q → E)
    (r₁ r₂ : Fin q) :
    A r₁ - A r₂ ∈ Submodule.span ℝ (pointDiffSet A) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) r₁.isLt
  rw [span_pointDiffSet_eq_vectorSpan hq]
  exact vsub_mem_vectorSpan ℝ (Set.mem_range_self r₁) (Set.mem_range_self r₂)

/-- Dependent block-point index `Σ j : Fin s, Fin (i j)`. -/
abbrev BlockTupleIdx {s : ℕ} (i : Fin s → ℕ) : Type := Σ j : Fin s, Fin (i j)

/-- Dependent block-difference index `Σ j : Fin s, Fin (i j - 1)`. -/
abbrev BlockDiffIdx {s : ℕ} (i : Fin s → ℕ) : Type := Σ j : Fin s, Fin (i j - 1)

/-- Cardinality of `BlockTupleIdx i`. -/
lemma card_blockTupleIdx {s : ℕ} (i : Fin s → ℕ) :
    Fintype.card (BlockTupleIdx i) = ∑ j : Fin s, i j := by
  simp [Fintype.card_sigma]

/-- Cardinality of `BlockDiffIdx i`. -/
lemma card_blockDiffIdx {s : ℕ} (i : Fin s → ℕ) :
    Fintype.card (BlockDiffIdx i) = ∑ j : Fin s, (i j - 1) := by
  simp [Fintype.card_sigma]

/-- The indexed family of difference vectors `A^j_{r+1} - A^j_0` associated to a tuple
`A : BlockTupleIdx i → E`. -/
@[expose] def blockDiffVec [AddCommGroup E] {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (A : BlockTupleIdx i → E) (d : BlockDiffIdx i) : E :=
  A ⟨d.1, ⟨d.2.val + 1, by have hj := hi d.1; omega⟩⟩ -
    A ⟨d.1, ⟨0, by have hj := hi d.1; omega⟩⟩

/-- Definitional unfolding of `blockDiffVec`. -/
lemma blockDiffVec_def [AddCommGroup E] {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (A : BlockTupleIdx i → E) :
    blockDiffVec hi A = fun d ↦
      A ⟨d.1, ⟨d.2.val + 1, by have hj := hi d.1; omega⟩⟩ -
        A ⟨d.1, ⟨0, by have hj := hi d.1; omega⟩⟩ :=
  rfl

/-- Pointwise evaluation of `blockDiffVec`. -/
@[simp, grind =]
lemma blockDiffVec_apply [AddCommGroup E] {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (A : BlockTupleIdx i → E) (d : BlockDiffIdx i) :
    blockDiffVec hi A d =
      A ⟨d.1, ⟨d.2.val + 1, by have hj := hi d.1; omega⟩⟩ -
        A ⟨d.1, ⟨0, by have hj := hi d.1; omega⟩⟩ :=
  rfl

/-- Continuity of `A ↦ blockDiffVec hi A` from `(BlockTupleIdx i → E)` to `(BlockDiffIdx i → E)`. -/
@[continuity, fun_prop]
theorem continuous_blockDiffVec [AddCommGroup E] [TopologicalSpace E] [ContinuousSub E]
    {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) :
    Continuous (blockDiffVec (E := E) hi) :=
  continuous_pi fun d ↦
    (continuous_apply (⟨d.1, ⟨d.2.val + 1, by have hj := hi d.1; omega⟩⟩ :
        BlockTupleIdx i)).sub
      (continuous_apply (⟨d.1, ⟨0, by have hj := hi d.1; omega⟩⟩ : BlockTupleIdx i))

/-- The range of `blockDiffVec hi A` equals the union over blocks `j` of `pointDiffSet`. -/
theorem range_blockDiffVec_eq_iUnion_pointDiffSet [AddCommGroup E] {s : ℕ} {i : Fin s → ℕ}
    (hi : ∀ j, 2 ≤ i j) (A : BlockTupleIdx i → E) :
    Set.range (blockDiffVec hi A) =
      ⋃ j : Fin s, pointDiffSet (fun r : Fin (i j) ↦ A ⟨j, r⟩) := by
  ext v
  simp only [Set.mem_range, Set.mem_iUnion, mem_pointDiffSet_iff]
  constructor
  · rintro ⟨⟨j, r⟩, rfl⟩
    have hj : 0 < i j := by have := hi j; omega
    exact ⟨j, hj, ⟨r.val + 1, by have := hi j; omega⟩, Nat.succ_ne_zero _, by simp⟩
  · rintro ⟨j, hq, r, hr, rfl⟩
    have hj := hi j
    refine ⟨⟨j, ⟨r.val - 1, by omega⟩⟩, ?_⟩
    have hr_eq : (⟨(r.val - 1) + 1, by omega⟩ : Fin (i j)) = r := Fin.ext (by dsimp; omega)
    simp [hr_eq]

/-- The linear span of `Set.range (blockDiffVec hi A)` is finite-dimensional. -/
theorem finiteDimensional_span_blockDiffVec [AddCommGroup E] [Module ℝ E] {s : ℕ}
    {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) (A : BlockTupleIdx i → E) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A))) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range _)

/-- For each block `j` and index `r`, `A ⟨j, r⟩ - A ⟨j, 0⟩` belongs to the linear span of
`Set.range (blockDiffVec hi A)`. -/
theorem block_sub_mem_span_blockDiffVec [AddCommGroup E] [Module ℝ E] {s : ℕ} {i : Fin s → ℕ}
    (hi : ∀ j, 2 ≤ i j) (A : BlockTupleIdx i → E) (j : Fin s) (r : Fin (i j)) :
    A ⟨j, r⟩ - A ⟨j, ⟨0, by have := hi j; omega⟩⟩ ∈
      Submodule.span ℝ (Set.range (blockDiffVec hi A)) := by
  have hj := hi j
  by_cases hr : r.val = 0
  · have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr
    simp [hr0]
  · refine Submodule.subset_span ⟨⟨j, ⟨r.val - 1, by omega⟩⟩, ?_⟩
    have hr_eq : (⟨(r.val - 1) + 1, by omega⟩ : Fin (i j)) = r := Fin.ext (by dsimp; omega)
    simp [hr_eq]

/-- Canonical coordinate homeomorphism `(BlockTupleIdx i → E) ≃ₜ (Fin (∑ j, i j) → E)`. -/
def blockTupleHomeomorphFin [TopologicalSpace E] {s : ℕ} (i : Fin s → ℕ) :
    (BlockTupleIdx i → E) ≃ₜ (Fin (∑ j, i j) → E) :=
  Homeomorph.piCongrLeft (Y := fun _ ↦ E) finSigmaFinEquiv

/-- Forward coordinate evaluation for `blockTupleHomeomorphFin`. -/
@[simp, grind =]
theorem blockTupleHomeomorphFin_apply [TopologicalSpace E] {s : ℕ} (i : Fin s → ℕ)
    (A : BlockTupleIdx i → E) (j : Fin (∑ m, i m)) :
    blockTupleHomeomorphFin i A j = A (finSigmaFinEquiv.symm j) := by
  simpa [blockTupleHomeomorphFin] using
    Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ E) finSigmaFinEquiv A
      (finSigmaFinEquiv.symm j)

/-- Inverse coordinate evaluation for `blockTupleHomeomorphFin`. -/
@[simp, grind =]
theorem blockTupleHomeomorphFin_symm_apply [TopologicalSpace E] {s : ℕ} (i : Fin s → ℕ)
    (B : Fin (∑ m, i m) → E) (idx : BlockTupleIdx i) :
    (blockTupleHomeomorphFin i).symm B idx = B (finSigmaFinEquiv idx) := by
  simp [blockTupleHomeomorphFin]

/-- `blockTupleHomeomorphFin` preserves injectivity of point tuples. -/
@[simp]
theorem injective_blockTupleHomeomorphFin_iff [TopologicalSpace E] {s : ℕ} {i : Fin s → ℕ}
    {A : BlockTupleIdx i → E} :
    Function.Injective (blockTupleHomeomorphFin i A) ↔ Function.Injective A := by
  have hfun : blockTupleHomeomorphFin i A = A ∘ finSigmaFinEquiv.symm := by ext j; simp
  rw [hfun]
  exact finSigmaFinEquiv.symm.injective_comp A

/-- `(blockTupleHomeomorphFin i).symm` preserves injectivity of point tuples. -/
@[simp]
theorem injective_blockTupleHomeomorphFin_symm_iff [TopologicalSpace E] {s : ℕ} {i : Fin s → ℕ}
    {B : Fin (∑ m, i m) → E} :
    Function.Injective ((blockTupleHomeomorphFin i).symm B) ↔ Function.Injective B := by
  have hfun : (blockTupleHomeomorphFin i).symm B = B ∘ finSigmaFinEquiv := by ext idx; simp
  rw [hfun]
  exact finSigmaFinEquiv.injective_comp B

end DifferenceVectors

/-! ### 3. Gram-Determinant Relations, Closedness, and Nowhere-Density -/

section GramRelations

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The relation set `R_{k; s; i₁, ..., iₛ}` of block-indexed tuples `A : BlockTupleIdx i → E`
whose difference-vector system spans a subspace of dimension at most `k`. -/
@[expose] def gramRelationSet (k : ℕ) {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) :
    Set (BlockTupleIdx i → E) :=
  {A : BlockTupleIdx i → E |
    Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A))) ≤ k}

/-- Definitional unfolding of `gramRelationSet`. -/
lemma gramRelationSet_def (k : ℕ) {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) :
    gramRelationSet (E := E) k hi =
      {A : BlockTupleIdx i → E |
        Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A))) ≤ k} :=
  rfl

/-- Membership characterization for `gramRelationSet`. -/
@[simp, grind =]
lemma mem_gramRelationSet_iff {k s : ℕ} {i : Fin s → ℕ} {hi : ∀ j, 2 ≤ i j}
    {A : BlockTupleIdx i → E} :
    A ∈ gramRelationSet (E := E) k hi ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A))) ≤ k :=
  Iff.rfl

/-- Membership characterization for the complement `(gramRelationSet k hi)ᶜ`. -/
@[grind =]
lemma mem_compl_gramRelationSet_iff {k s : ℕ} {i : Fin s → ℕ} {hi : ∀ j, 2 ≤ i j}
    {A : BlockTupleIdx i → E} :
    A ∈ (gramRelationSet (E := E) k hi)ᶜ ↔
      k + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A))) := by
  simp [gramRelationSet, not_le]

/-- The all-zero tuple belongs to `gramRelationSet k hi`. -/
lemma zero_mem_gramRelationSet (k : ℕ) {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) :
    (0 : BlockTupleIdx i → E) ∈ gramRelationSet (E := E) k hi := by
  have hrange : Set.range (blockDiffVec hi (0 : BlockTupleIdx i → E)) ⊆ {(0 : E)} := by
    rintro _ ⟨d, rfl⟩; simp
  have hspan : Submodule.span ℝ (Set.range (blockDiffVec hi (0 : BlockTupleIdx i → E))) = ⊥ :=
    eq_bot_iff.mpr (Submodule.span_le.mpr (hrange.trans (by simp)))
  rw [mem_gramRelationSet_iff, hspan, finrank_bot]
  exact Nat.zero_le _

/-- If all difference vectors `blockDiffVec hi A d` lie in a finite-dimensional subspace `H` of
dimension at most `k`, then `A ∈ gramRelationSet k hi`. -/
theorem mem_gramRelationSet_of_range_subset_submodule {k s : ℕ} {i : Fin s → ℕ}
    {hi : ∀ j, 2 ≤ i j} {A : BlockTupleIdx i → E} (H : Submodule ℝ E) [Module.Finite ℝ H]
    (hH : Module.finrank ℝ H ≤ k) (hsub : ∀ d : BlockDiffIdx i, blockDiffVec hi A d ∈ H) :
    A ∈ gramRelationSet (E := E) k hi := by
  rw [mem_gramRelationSet_iff]
  have hle : Submodule.span ℝ (Set.range (blockDiffVec hi A)) ≤ H :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
  exact (Submodule.finrank_mono hle).trans hH

end VectorSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram-determinant criterion: `A ∉ R_{k; s; i}` if and only if some `(k + 1)`-tuple of
difference vectors from `blockDiffVec hi A` has nonzero Gram determinant. -/
theorem mem_compl_gramRelationSet_iff_exists_det_gram_ne_zero {k s : ℕ} {i : Fin s → ℕ}
    {hi : ∀ j, 2 ≤ i j} {A : BlockTupleIdx i → E} :
    A ∈ (gramRelationSet (E := E) k hi)ᶜ ↔
      ∃ e : Fin (k + 1) → BlockDiffIdx i,
        (Matrix.gram ℝ (blockDiffVec hi A ∘ e)).det ≠ 0 := by
  rw [mem_compl_gramRelationSet_iff]
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A))) :=
    finiteDimensional_span_blockDiffVec hi A
  constructor
  · intro hk
    obtain ⟨f, hf_mem, -, hf_li⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range (blockDiffVec hi A))
    let ι : Fin (k + 1) →
        Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A)))) :=
      Fin.castLE hk
    choose e he using fun r : Fin (k + 1) ↦ hf_mem (ι r)
    refine ⟨e, ?_⟩
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
    have hcomp : blockDiffVec hi A ∘ e = f ∘ ι := funext he
    rw [hcomp]
    exact hf_li.comp ι (Fin.castLE_injective hk)
  · rintro ⟨e, hdet⟩
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent] at hdet
    have hcard :
        Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A ∘ e))) = k + 1 :=
      (finrank_span_eq_card hdet).trans (Fintype.card_fin (k + 1))
    rw [← hcard]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private lemma continuous_det_gram_blockDiffVec {k s : ℕ} {i : Fin s → ℕ}
    (hi : ∀ j, 2 ≤ i j) (e : Fin (k + 1) → BlockDiffIdx i) :
    Continuous (fun A : BlockTupleIdx i → E ↦
      (Matrix.gram ℝ (blockDiffVec hi A ∘ e)).det) :=
  (continuous_matrix fun a b ↦
    ((continuous_apply (e a)).comp (continuous_blockDiffVec hi)).inner
      ((continuous_apply (e b)).comp (continuous_blockDiffVec hi))).matrix_det

/-- The complement `(gramRelationSet k hi)ᶜ` is open in `(BlockTupleIdx i → E)`. -/
theorem isOpen_compl_gramRelationSet (k : ℕ) {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) :
    IsOpen (gramRelationSet (E := E) k hi)ᶜ := by
  have hEq :
      (gramRelationSet (E := E) k hi)ᶜ =
        ⋃ e : Fin (k + 1) → BlockDiffIdx i,
          {A : BlockTupleIdx i → E | (Matrix.gram ℝ (blockDiffVec hi A ∘ e)).det ≠ 0} := by
    ext A
    rw [mem_compl_gramRelationSet_iff_exists_det_gram_ne_zero]
    simp
  rw [hEq]
  exact isOpen_iUnion fun e ↦
    isOpen_compl_singleton.preimage (continuous_det_gram_blockDiffVec hi e)

/-- The relation set `gramRelationSet k hi` is closed in `(BlockTupleIdx i → E)`. -/
theorem isClosed_gramRelationSet (k : ℕ) {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) :
    IsClosed (gramRelationSet (E := E) k hi) :=
  isOpen_compl_iff.mp (isOpen_compl_gramRelationSet k hi)

end InnerProduct

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def toTupleIdx {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (d : BlockDiffIdx i) : BlockTupleIdx i :=
  ⟨d.1, ⟨d.2.val + 1, by have hj := hi d.1; omega⟩⟩

private lemma injective_toTupleIdx {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j) :
    Function.Injective (toTupleIdx hi) := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
  have hj : j₁ = j₂ := congrArg Sigma.fst h
  subst hj
  have hval : r₁.val + 1 = r₂.val + 1 := by
    simpa [toTupleIdx] using congrArg (fun x ↦ x.2.val) h
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj hval)))

private lemma toTupleIdx_ne_zero_base {s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (d : BlockDiffIdx i) (j : Fin s) (hj : 0 < i j) :
    toTupleIdx hi d ≠ ⟨j, ⟨0, hj⟩⟩ := by
  intro h
  have hval : (toTupleIdx hi d).2.val = (⟨j, ⟨0, hj⟩⟩ : BlockTupleIdx i).2.val :=
    congrArg (fun x ↦ x.2.val) h
  simp [toTupleIdx] at hval

private lemma perturb_blockDiffVec_prefix {k s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (hrank : (k : Cardinal) < Module.rank ℝ E) (e : Fin (k + 1) → BlockDiffIdx i)
    (he : Function.Injective e) (A₀ : BlockTupleIdx i → E)
    (ε : BlockTupleIdx i → ℝ) (hε : ∀ c, 0 < ε c) :
    ∀ (n : ℕ) (hn : n ≤ k + 1), ∃ A : BlockTupleIdx i → E,
      (∀ c, dist (A c) (A₀ c) < ε c) ∧
      LinearIndependent ℝ
        (fun m : Fin n ↦ blockDiffVec hi A (e ⟨m.val, lt_of_lt_of_le m.isLt hn⟩)) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨A₀, fun c ↦ by simpa using hε c, linearIndependent_empty_type⟩
  | succ n ih =>
    intro hn
    obtain ⟨A, hdist, hli⟩ := ih (by omega)
    let v : Fin n → E :=
      fun m ↦ blockDiffVec hi A (e ⟨m.val, lt_of_lt_of_le m.isLt (by omega)⟩)
    let d₀ : BlockDiffIdx i := e ⟨n, by omega⟩
    let c₀ : BlockTupleIdx i := toTupleIdx hi d₀
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    let w₀ : E := blockDiffVec hi A d₀
    have hW_fin : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    have hW_finrank : Module.finrank ℝ W ≤ n :=
      (finrank_range_le_card v).trans_eq (Fintype.card_fin n)
    have hW_rank : Module.rank ℝ W < Module.rank ℝ E := by
      rw [← Module.finrank_eq_rank]
      calc
        (Module.finrank ℝ W : Cardinal) ≤ (n : Cardinal) := Nat.cast_le.mpr hW_finrank
        _ ≤ (k : Cardinal) := Nat.cast_le.mpr (by omega)
        _ < Module.rank ℝ E := hrank
    by_cases hw₀ : w₀ ∈ W
    · obtain ⟨z, hz⟩ := Submodule.exists_smul_notMem_of_rank_lt hW_rank
      have hz_ne : z ≠ 0 := fun hz0 ↦ hz 1 one_ne_zero (by simp [hz0])
      have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      let r : ℝ := ε c₀ - dist (A c₀) (A₀ c₀)
      have hr : 0 < r := sub_pos.mpr (hdist c₀)
      let δ : ℝ := r / (2 * ‖z‖)
      have hδ_pos : 0 < δ := div_pos hr (by positivity)
      have hδz_norm : ‖δ • z‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
        dsimp [δ]
        have hmul : r / (2 * ‖z‖) * ‖z‖ = r / 2 := by field_simp
        rw [hmul]
        linarith
      let A' : BlockTupleIdx i → E := Function.update A c₀ (A c₀ + δ • z)
      refine ⟨A', ?_, ?_⟩
      · intro c
        by_cases hc : c = c₀
        · rw [hc]
          have htri : dist (A' c₀) (A₀ c₀) ≤ dist (A' c₀) (A c₀) + dist (A c₀) (A₀ c₀) :=
            dist_triangle _ _ _
          have hstep : dist (A' c₀) (A c₀) = ‖δ • z‖ := by simp [A', dist_eq_norm]
          have hdist_c := hdist c₀
          linarith
        · simp [A', hc, hdist c]
      · have hsnoc :
            (fun m : Fin (n + 1) ↦
                blockDiffVec hi A' (e ⟨m.val, lt_of_lt_of_le m.isLt hn⟩)) =
              Fin.snoc v (w₀ + δ • z) := by
          ext m
          refine Fin.lastCases ?_ ?_ m
          · have he_last :
                e ⟨(Fin.last n).val, lt_of_lt_of_le (Fin.last n).isLt hn⟩ = d₀ :=
              congrArg e (Fin.ext (by simp))
            have hbase : ⟨d₀.1, ⟨0, by have := hi d₀.1; omega⟩⟩ ≠ c₀ :=
              (toTupleIdx_ne_zero_base hi d₀ d₀.1 _).symm
            have htop : ⟨d₀.1, ⟨d₀.2.val + 1, by have := hi d₀.1; omega⟩⟩ = c₀ := rfl
            simp only [Fin.snoc_last]
            rw [he_last, blockDiffVec_apply, htop]
            change A' c₀ - A' ⟨d₀.1, ⟨0, _⟩⟩ = w₀ + δ • z
            simp only [A', Function.update_self, Function.update_of_ne hbase]
            dsimp [w₀]
            rw [htop]
            abel
          · intro j
            have hd_ne : e ⟨j.val, by omega⟩ ≠ d₀ := fun hEq ↦ by
              have hval : j.val = n := congrArg Fin.val (he hEq)
              omega
            have he_cast :
                e ⟨(j.castSucc : Fin (n + 1)).val,
                    lt_of_lt_of_le (j.castSucc : Fin (n + 1)).isLt hn⟩ =
                  e ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ :=
              congrArg e (Fin.ext (Fin.val_castSucc j))
            have htop :
                ⟨(e ⟨j.val, by omega⟩).1,
                    ⟨(e ⟨j.val, by omega⟩).2.val + 1,
                      by have := hi (e ⟨j.val, by omega⟩).1; omega⟩⟩ ≠ c₀ := by
              change toTupleIdx hi (e ⟨j.val, by omega⟩) ≠ toTupleIdx hi d₀
              exact (injective_toTupleIdx hi).ne hd_ne
            have hbase :
                ⟨(e ⟨j.val, by omega⟩).1,
                    ⟨0, by have := hi (e ⟨j.val, by omega⟩).1; omega⟩⟩ ≠ c₀ :=
              (toTupleIdx_ne_zero_base hi d₀ _ _).symm
            simp only [Fin.snoc_castSucc]
            rw [he_cast, blockDiffVec_apply]
            change A' _ - A' _ = v j
            simp [A', htop, hbase, v]
        rw [hsnoc]
        refine hli.finSnoc fun hmem ↦ hz δ hδ_pos.ne' ?_
        simpa using W.sub_mem hmem hw₀
    · refine ⟨A, hdist, ?_⟩
      have hsnoc :
          (fun m : Fin (n + 1) ↦
              blockDiffVec hi A (e ⟨m.val, lt_of_lt_of_le m.isLt hn⟩)) =
            Fin.snoc v w₀ := by
        ext m
        refine Fin.lastCases ?_ ?_ m
        · have he_last :
              e ⟨(Fin.last n).val, lt_of_lt_of_le (Fin.last n).isLt hn⟩ = d₀ :=
            congrArg e (Fin.ext (by simp))
          simp only [Fin.snoc_last]
          rw [he_last]
        · intro j
          have he_cast :
              e ⟨(j.castSucc : Fin (n + 1)).val,
                  lt_of_lt_of_le (j.castSucc : Fin (n + 1)).isLt hn⟩ =
                e ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ :=
            congrArg e (Fin.ext (Fin.val_castSucc j))
          simp only [Fin.snoc_castSucc]
          rw [he_cast]
      rw [hsnoc]
      exact hli.finSnoc hw₀

/-- The complement `(gramRelationSet k hi)ᶜ` is dense in `(BlockTupleIdx i → E)` whenever
`(k : Cardinal) < Module.rank ℝ E` and `k + 1 ≤ ∑ j : Fin s, (i j - 1)`. -/
theorem dense_compl_gramRelationSet {k s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (hrank : (k : Cardinal) < Module.rank ℝ E) (hsum : k + 1 ≤ ∑ j : Fin s, (i j - 1)) :
    Dense (gramRelationSet (E := E) k hi)ᶜ := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨A₀, hA₀⟩
  obtain ⟨u, hu, huU⟩ := isOpen_pi_iff'.mp hU A₀ hA₀
  have hball : ∀ c : BlockTupleIdx i, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (A₀ c) ε ⊆ u c :=
    fun c ↦ Metric.isOpen_iff.mp (hu c).1 (A₀ c) (hu c).2
  choose ε hε_pos hε_ball using hball
  let σ : Fin (Fintype.card (BlockDiffIdx i)) ≃ BlockDiffIdx i :=
    (Fintype.equivFin (BlockDiffIdx i)).symm
  have hcard : k + 1 ≤ Fintype.card (BlockDiffIdx i) := by
    simpa [card_blockDiffIdx] using hsum
  let e : Fin (k + 1) → BlockDiffIdx i := fun m ↦ σ ⟨m.val, lt_of_lt_of_le m.isLt hcard⟩
  have he : Function.Injective e := fun m₁ m₂ h ↦
    Fin.ext (congrArg (fun x : Fin (Fintype.card (BlockDiffIdx i)) ↦ x.val) (σ.injective h))
  obtain ⟨A, hdist, hli⟩ :=
    perturb_blockDiffVec_prefix hi hrank e he A₀ ε hε_pos (k + 1) le_rfl
  refine ⟨A, huU fun c _ ↦ hε_ball c (hdist c), ?_⟩
  rw [mem_compl_gramRelationSet_iff]
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A))) :=
    finiteDimensional_span_blockDiffVec hi A
  have hli' : LinearIndependent ℝ (blockDiffVec hi A ∘ e) := hli
  have hcard_span :
      Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec hi A ∘ e))) = k + 1 :=
    (finrank_span_eq_card hli').trans (Fintype.card_fin (k + 1))
  rw [← hcard_span]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

end NormedSpace

section NowhereDense

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The relation set `gramRelationSet k hi` is nowhere dense in `(BlockTupleIdx i → E)`
whenever `(k : Cardinal) < Module.rank ℝ E` and `k + 1 ≤ ∑ j : Fin s, (i j - 1)`. -/
theorem isNowhereDense_gramRelationSet {k s : ℕ} {i : Fin s → ℕ} (hi : ∀ j, 2 ≤ i j)
    (hrank : (k : Cardinal) < Module.rank ℝ E) (hsum : k + 1 ≤ ∑ j : Fin s, (i j - 1)) :
    IsNowhereDense (gramRelationSet (E := E) k hi) :=
  (isClosed_isNowhereDense_iff_compl.mpr
    ⟨isOpen_compl_gramRelationSet k hi, dense_compl_gramRelationSet hi hrank hsum⟩).2

end NowhereDense

end GramRelations

/-! ### 4. Bundled `AdmissibleArray` Relation Sets -/

namespace AdmissibleArray

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The relation set `R_{k; s; i₁, ..., iₛ}` attached to a bundled admissible array `arr`. -/
@[expose] def relationSet (arr : AdmissibleArray E) : Set (BlockTupleIdx arr.i → E) :=
  gramRelationSet arr.k arr.two_le_i

/-- Definitional unfolding of `AdmissibleArray.relationSet`. -/
lemma relationSet_def (arr : AdmissibleArray E) :
    arr.relationSet = gramRelationSet arr.k arr.two_le_i := rfl

/-- Membership characterization for `AdmissibleArray.relationSet`. -/
@[simp, grind =]
lemma mem_relationSet_iff {arr : AdmissibleArray E} {A : BlockTupleIdx arr.i → E} :
    A ∈ arr.relationSet ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec arr.two_le_i A))) ≤ arr.k :=
  Iff.rfl

/-- Membership characterization for `(arr.relationSet)ᶜ`. -/
@[grind =]
lemma mem_compl_relationSet_iff {arr : AdmissibleArray E} {A : BlockTupleIdx arr.i → E} :
    A ∈ arr.relationSetᶜ ↔
      arr.k + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (blockDiffVec arr.two_le_i A))) :=
  mem_compl_gramRelationSet_iff

end VectorSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `arr.relationSet` is closed in `(BlockTupleIdx arr.i → E)`. -/
theorem isClosed_relationSet (arr : AdmissibleArray E) : IsClosed arr.relationSet :=
  isClosed_gramRelationSet arr.k arr.two_le_i

/-- `(arr.relationSet)ᶜ` is open in `(BlockTupleIdx arr.i → E)`. -/
theorem isOpen_compl_relationSet (arr : AdmissibleArray E) : IsOpen arr.relationSetᶜ :=
  isOpen_compl_gramRelationSet arr.k arr.two_le_i

/-- `(arr.relationSet)ᶜ` is dense in `(BlockTupleIdx arr.i → E)`. -/
theorem dense_compl_relationSet (arr : AdmissibleArray E) : Dense arr.relationSetᶜ :=
  dense_compl_gramRelationSet arr.two_le_i arr.k_lt_rank arr.k_add_one_le_sum

/-- `arr.relationSet` is nowhere dense in `(BlockTupleIdx arr.i → E)`. -/
theorem isNowhereDense_relationSet (arr : AdmissibleArray E) : IsNowhereDense arr.relationSet :=
  isNowhereDense_gramRelationSet arr.two_le_i arr.k_lt_rank arr.k_add_one_le_sum

end InnerProduct

end AdmissibleArray

end Papers.arxiv_2104_10495
