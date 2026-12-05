module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van The, Le Anh Vinh, "A point-plane
   incidence theorem in matrix rings", arXiv:2106.03319, https://arxiv.org/abs/2106.03319.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RankEnumeration
public import Papers.arxiv_2106_03319.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Rank Bounds, Kronecker-Capelli, and Solution Space Cardinality

This module formalizes the linear-algebraic foundations of Section 3 of `arXiv:2106.03319`
("A point-plane incidence theorem in matrix rings" by Nguyen Van The and Le Anh Vinh) under
standard Lean axioms:

- **Kronecker-Capelli Theorem & Solution Counting**: solvability of `M * Z = C` characterized by
  column range inclusion and augmented-matrix rank `(Matrix.fromCols M C).rank = M.rank`,
  together with uniqueness/existence in the full-rank case, non-existence when `M.rank < C.rank`,
  exact kernel and solution-space cardinalities `q ^ (r * (t - M.rank))`, and specialization to
  the difference block matrix `rowBlockMatrix (A - A')`.
- **Rank-`k` Matrix Counting Bound (``)**: upper bound via column-selection
  covering for all `k ≤ n` over any finite field `F`, strict inequality for `1 ≤ k`,
  `k ≤ n`, `n < t`, and exact equality counterexamples at `k = 0` over `ZMod 3`.
- **Solvable Matrix Rank-Pair Bound (``)**: upper bound on
  `solvableMatrixRankPairCount F n t m k` for all `k ≤ m ≤ n` via exact-rank column-space
  factorization.

## Main declarations

- `Papers.arxiv_2106_03319.exists_mul_eq_iff_forall_col_mem_range`
- `Papers.arxiv_2106_03319.exists_mul_eq_iff_rank_fromCols_eq`
- `Papers.arxiv_2106_03319.exists_mul_eq_of_rank_eq`
- `Papers.arxiv_2106_03319.existsUnique_mul_eq_of_rank_eq`
- `Papers.arxiv_2106_03319.not_exists_mul_eq_of_rank_lt`
- `Papers.arxiv_2106_03319.natCard_mul_eq_zero_of_rank`
- `Papers.arxiv_2106_03319.natCard_mul_eq_of_exists`
- `Papers.arxiv_2106_03319.natCard_rowBlockMatrix_mul_eq_of_exists`
- `Papers.arxiv_2106_03319.natCard_sum_mul_sub_eq_of_exists`
- `Papers.arxiv_2106_03319.card_rankFinset_le_choose_mul`
- `Papers.arxiv_2106_03319.card_rankFinset_le_choose_mul_pow`
- `Papers.arxiv_2106_03319.card_rankFinset_lt_choose_mul_of_pos`
- `Papers.arxiv_2106_03319.rank_k_lemma_zero_counterexample`
- `Papers.arxiv_2106_03319.rank_k_lemma_zero_counterexample_fin_two`
- `Papers.arxiv_2106_03319.solvableMatrixRankPairCount_le`
- `Papers.arxiv_2106_03319.exists_pos_const_solvableMatrixRankPairCount_le`

## Source correspondence

- `main.tex` (`arXiv:2106.03319`):
  - Section 3 (``): `card_rankFinset_le_choose_mul`,
    `card_rankFinset_le_choose_mul_pow`, `exists_pos_const_card_rankFinset_le`,
    `card_rankFinset_lt_choose_mul_of_pos`, `card_rankFinset_lt_choose_mul_pow_of_pos`,
    `rank_k_lemma_zero_counterexample`, `rank_k_lemma_zero_counterexample_fin_two`.
  - Section 3 (``): `exists_mul_eq_iff_rank_fromCols_eq`,
    `solvableMatrixRankPairCount_le`, `exists_pos_const_solvableMatrixRankPairCount_le`.
  - Section 3 (`` linear-algebraic cases):
    `exists_mul_eq_of_rank_eq`, `existsUnique_mul_eq_of_rank_eq`, `not_exists_mul_eq_of_rank_lt`,
    `natCard_mul_eq_zero_of_rank`, `natCard_mul_eq_of_exists`,
    `natCard_rowBlockMatrix_mul_eq_of_exists`, `natCard_sum_mul_sub_eq_of_exists`,
    `eq_of_rank_rowBlockMatrix_sub_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes` for details on the boundary equality at `k = 0` in
``.
-/

public section

namespace Papers.arxiv_2106_03319

open Finset

/-! ### Kronecker-Capelli Theorem and Solution-Space Cardinality -/

section KroneckerCapelli

private lemma mul_col_eq_mulVec {F m t r : Type*} [Semiring F] [Fintype t]
    (M : Matrix m t F) (Z : Matrix t r F) (j : r) :
    (M * Z).col j = M.mulVec (Z.col j) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]

private lemma range_fromCols_mulVecLin {F m t r : Type*} [CommSemiring F] [Fintype t] [Fintype r]
    (M : Matrix m t F) (C : Matrix m r F) :
    LinearMap.range (Matrix.fromCols M C).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ LinearMap.range C.mulVecLin := by
  classical
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self M.mulVecLin _)
      (LinearMap.mem_range_self C.mulVecLin _)
  · rintro _ ⟨v, rfl⟩
    refine ⟨Sum.elim v 0, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim]
    simp
  · rintro _ ⟨v, rfl⟩
    refine ⟨Sum.elim 0 v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim]
    simp

/-- A matrix system `M * Z = C` admits a solution if and only if every column of `C` lies in
the column space `LinearMap.range M.mulVecLin`. -/
theorem exists_mul_eq_iff_forall_col_mem_range {F m t r : Type*} [CommSemiring F] [Fintype t]
    (M : Matrix m t F) (C : Matrix m r F) :
    (∃ Z : Matrix t r F, M * Z = C) ↔ ∀ j : r, C.col j ∈ LinearMap.range M.mulVecLin := by
  refine ⟨?_, Matrix.exists_mul_eq_of_range_le⟩
  rintro ⟨Z, rfl⟩ j
  refine ⟨Z.col j, ?_⟩
  rw [Matrix.mulVecLin_apply, ← mul_col_eq_mulVec]

/-- **Kronecker-Capelli Theorem**: over a field, `M * Z = C` is solvable if and only if the
augmented matrix `(M | C)` has the same rank as `M`. -/
theorem exists_mul_eq_iff_rank_fromCols_eq {F m t r : Type*} [Field F] [Fintype t] [Fintype r]
    (M : Matrix m t F) (C : Matrix m r F) :
    (∃ Z : Matrix t r F, M * Z = C) ↔ (Matrix.fromCols M C).rank = M.rank := by
  rw [exists_mul_eq_iff_forall_col_mem_range]
  have hrange :
      LinearMap.range M.mulVecLin ≤ LinearMap.range (Matrix.fromCols M C).mulVecLin := by
    rw [range_fromCols_mulVecLin]
    exact le_sup_left
  have hcol_iff :
      (∀ j : r, C.col j ∈ LinearMap.range M.mulVecLin) ↔
        LinearMap.range (Matrix.fromCols M C).mulVecLin = LinearMap.range M.mulVecLin := by
    rw [range_fromCols_mulVecLin, sup_eq_left, Matrix.range_mulVecLin C, Submodule.span_le,
      Set.range_subset_iff]
    rfl
  rw [hcol_iff]
  constructor
  · intro heq
    rw [Matrix.rank, Matrix.rank, heq]
  · intro hrank
    have hfin : Module.Finite F (LinearMap.range (Matrix.fromCols M C).mulVecLin) :=
      Module.Finite.range _
    exact (Submodule.eq_of_le_of_finrank_eq hrange hrank.symm).symm

/-- Full row rank existence: if `M : Matrix m t F` has `M.rank = Fintype.card m`, then `M * Z = C`
admits a solution for every `C : Matrix m r F`. -/
theorem exists_mul_eq_of_rank_eq {F m t r : Type*} [Field F] [Fintype m] [Fintype t]
    {M : Matrix m t F} (hM : M.rank = Fintype.card m) (C : Matrix m r F) :
    ∃ Z : Matrix t r F, M * Z = C := by
  rw [exists_mul_eq_iff_forall_col_mem_range]
  intro j
  exact (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM) (C.col j)

/-- Square full-rank uniqueness: if `M : Matrix m t F` has `M.rank = Fintype.card m` and
`Fintype.card t = Fintype.card m`, then `M * Z = C` has a unique solution `Z`. -/
theorem existsUnique_mul_eq_of_rank_eq_of_card_eq {F m t r : Type*} [Field F] [Fintype m]
    [Fintype t] {M : Matrix m t F} (hM : M.rank = Fintype.card m)
    (htm : Fintype.card t = Fintype.card m) (C : Matrix m r F) :
    ∃! Z : Matrix t r F, M * Z = C := by
  obtain ⟨Z₀, hZ₀⟩ := exists_mul_eq_of_rank_eq hM C
  refine ⟨Z₀, hZ₀, fun Z hZ ↦ ?_⟩
  have hinj : Function.Injective M.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective M).mp (hM.trans htm.symm)
  exact Matrix.mul_left_cancel_of_mulVec_injective hinj (hZ.trans hZ₀.symm)

/-- A full-rank `n × n` matrix `M : Matrix (Fin n) (Fin n) F` has a unique right solution
`M * Z = C` for any `C : Matrix (Fin n) r F`. -/
theorem existsUnique_mul_eq_of_rank_eq {F r : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : M.rank = n) (C : Matrix (Fin n) r F) :
    ∃! Z : Matrix (Fin n) r F, M * Z = C :=
  existsUnique_mul_eq_of_rank_eq_of_card_eq (by simpa using hM) rfl C

/-- Rank deficiency obstruction: if `M.rank < C.rank`, then `M * Z = C` has no solution. -/
theorem not_exists_mul_eq_of_rank_lt {F m t r : Type*} [Field F] [Fintype t] [Fintype r]
    {M : Matrix m t F} {C : Matrix m r F} (hlt : M.rank < C.rank) :
    ¬ ∃ Z : Matrix t r F, M * Z = C := by
  rintro ⟨Z, rfl⟩
  exact absurd (Matrix.rank_mul_le_left M Z) (not_le_of_gt hlt)

/-- Homogeneous solution-space cardinality over general finite column types:
`Nat.card {Z : Matrix t r F // M * Z = 0} = |F| ^ (|r| * (|t| - M.rank))`. -/
theorem natCard_mul_eq_zero_of_rank_type {F m t r : Type*} [Field F] [Fintype F]
    [Fintype t] [Fintype r] (M : Matrix m t F) :
    Nat.card {Z : Matrix t r F // M * Z = 0} =
      Fintype.card F ^ (Fintype.card r * (Fintype.card t - M.rank)) := by
  have heq : {Z : Matrix t r F // M * Z = 0} ≃ (r → LinearMap.ker M.mulVecLin) :=
    { toFun := fun Z j ↦ ⟨Z.1.col j, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← mul_col_eq_mulVec, Z.2]
        rfl⟩
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f j).1 i, by
        ext i j
        have hmem := (f j).2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
        have hi := congrFun hmem i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi⟩
      left_inv := fun Z ↦ by ext i j; rfl
      right_inv := fun f ↦ by ext j i; rfl }
  have hfin : Module.Finite F (LinearMap.ker M.mulVecLin) :=
    Module.Finite.of_injective (LinearMap.ker M.mulVecLin).subtype Subtype.val_injective
  have hker : Module.finrank F (LinearMap.ker M.mulVecLin) = Fintype.card t - M.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hrn
    omega
  rw [Nat.card_congr heq, Nat.card_fun, @Module.natCard_eq_pow_finrank F _ _ _ _ hfin, hker,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← pow_mul, mul_comm]

/-- Inhomogeneous solution-space cardinality over general finite column types: whenever
`M * Z = C` is solvable, the solution set has cardinality `|F| ^ (|r| * (|t| - M.rank))`. -/
theorem natCard_mul_eq_of_exists_type {F m t r : Type*} [Field F] [Fintype F]
    [Fintype t] [Fintype r] {M : Matrix m t F} {C : Matrix m r F}
    (hsol : ∃ Z₀ : Matrix t r F, M * Z₀ = C) :
    Nat.card {Z : Matrix t r F // M * Z = C} =
      Fintype.card F ^ (Fintype.card r * (Fintype.card t - M.rank)) := by
  obtain ⟨Z₀, hZ₀⟩ := hsol
  have heq : {Z : Matrix t r F // M * Z = C} ≃ {W : Matrix t r F // M * W = 0} :=
    { toFun := fun Z ↦ ⟨Z.1 - Z₀, by rw [Matrix.mul_sub, Z.2, hZ₀, sub_self]⟩
      invFun := fun W ↦ ⟨W.1 + Z₀, by rw [Matrix.mul_add, W.2, hZ₀, zero_add]⟩
      left_inv := fun Z ↦ Subtype.ext (sub_add_cancel Z.1 Z₀)
      right_inv := fun W ↦ Subtype.ext (add_sub_cancel_right W.1 Z₀) }
  rw [Nat.card_congr heq, natCard_mul_eq_zero_of_rank_type]

/-- Homogeneous solution-space count for `M : Matrix (Fin n) (Fin t) F`:
`Nat.card {Z : Matrix (Fin t) (Fin r) F // M * Z = 0} = |F| ^ (r * (t - M.rank))`. -/
theorem natCard_mul_eq_zero_of_rank {F : Type*} [Field F] [Fintype F] {n t r : ℕ}
    (M : Matrix (Fin n) (Fin t) F) :
    Nat.card {Z : Matrix (Fin t) (Fin r) F // M * Z = 0} =
      Fintype.card F ^ (r * (t - M.rank)) := by
  simpa only [Fintype.card_fin] using natCard_mul_eq_zero_of_rank_type (r := Fin r) M

/-- Inhomogeneous solution-space count: whenever `M : Matrix (Fin n) (Fin t) F` and `M * Z = C` is
solvable, `Nat.card {Z : Matrix (Fin t) (Fin r) F // M * Z = C} = |F| ^ (r * (t - M.rank))`. -/
theorem natCard_mul_eq_of_exists {F : Type*} [Field F] [Fintype F] {n t r : ℕ}
    {M : Matrix (Fin n) (Fin t) F} {C : Matrix (Fin n) (Fin r) F}
    (hsol : ∃ Z₀ : Matrix (Fin t) (Fin r) F, M * Z₀ = C) :
    Nat.card {Z : Matrix (Fin t) (Fin r) F // M * Z = C} =
      Fintype.card F ^ (r * (t - M.rank)) := by
  simpa only [Fintype.card_fin] using natCard_mul_eq_of_exists_type hsol

/-- Specialization of solution-space cardinality to the difference block matrix
`rowBlockMatrix (A - A')` (`t = d * n`, `r = n`). -/
theorem natCard_rowBlockMatrix_mul_eq_of_exists {F : Type*} [Field F] [Fintype F] {d n m : ℕ}
    {A A' : Fin d → Matrix (Fin n) (Fin n) F} {E E' : Matrix (Fin n) (Fin n) F}
    (hrank : (rowBlockMatrix (A - A')).rank = m)
    (hsol : ∃ Z₀ : Matrix (Fin d × Fin n) (Fin n) F, rowBlockMatrix (A - A') * Z₀ = E - E') :
    Nat.card {Z : Matrix (Fin d × Fin n) (Fin n) F // rowBlockMatrix (A - A') * Z = E - E'} =
      Fintype.card F ^ (n * (d * n - m)) := by
  rw [natCard_mul_eq_of_exists_type hsol, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    hrank]

/-- Exact count of tuples `B : Fin d → Matrix (Fin n) (Fin n) F` solving
`∑ i, (A i - A' i) * B i = E - E'` when solvable and `rank (rowBlockMatrix (A - A')) = m`. -/
theorem natCard_sum_mul_sub_eq_of_exists {F : Type*} [Field F] [Fintype F] {d n m : ℕ}
    {A A' : Fin d → Matrix (Fin n) (Fin n) F} {E E' : Matrix (Fin n) (Fin n) F}
    (hrank : (rowBlockMatrix (A - A')).rank = m)
    (hsol : ∃ B₀ : Fin d → Matrix (Fin n) (Fin n) F, ∑ i : Fin d, (A i - A' i) * B₀ i = E - E') :
    Nat.card {B : Fin d → Matrix (Fin n) (Fin n) F //
        ∑ i : Fin d, (A i - A' i) * B i = E - E'} =
      Fintype.card F ^ (n * (d * n - m)) := by
  let e : {B : Fin d → Matrix (Fin n) (Fin n) F //
        ∑ i : Fin d, (A i - A' i) * B i = E - E'} ≃
      {Z : Matrix (Fin d × Fin n) (Fin n) F // rowBlockMatrix (A - A') * Z = E - E'} :=
    { toFun := fun B ↦ ⟨colBlockEquiv d n F B.1, by
        rw [colBlockEquiv_apply, rowBlockMatrix_mul_colBlockMatrix]
        exact B.2⟩
      invFun := fun Z ↦ ⟨(colBlockEquiv d n F).symm Z.1, by
        have hz : rowBlockMatrix (A - A') * colBlockMatrix ((colBlockEquiv d n F).symm Z.1) =
            E - E' := by
          rw [← colBlockEquiv_apply, (colBlockEquiv d n F).apply_symm_apply Z.1]
          exact Z.2
        rw [← rowBlockMatrix_mul_colBlockMatrix]
        exact hz⟩
      left_inv := fun B ↦ Subtype.ext ((colBlockEquiv d n F).symm_apply_apply B.1)
      right_inv := fun Z ↦ Subtype.ext ((colBlockEquiv d n F).apply_symm_apply Z.1) }
  obtain ⟨B₀, hB₀⟩ := hsol
  have hsolZ : ∃ Z₀ : Matrix (Fin d × Fin n) (Fin n) F, rowBlockMatrix (A - A') * Z₀ = E - E' :=
    ⟨colBlockMatrix B₀, by rw [rowBlockMatrix_mul_colBlockMatrix]; exact hB₀⟩
  rw [Nat.card_congr e, natCard_rowBlockMatrix_mul_eq_of_exists hrank hsolZ]

/-- Zero-rank equality criterion: if `rowBlockMatrix (A - A')` and `E - E'` both have rank `0`,
then `(A, E) = (A', E')`. -/
theorem eq_of_rank_rowBlockMatrix_sub_eq_zero {F : Type*} [Field F] {d n : ℕ}
    {A A' : Fin d → Matrix (Fin n) (Fin n) F} {E E' : Matrix (Fin n) (Fin n) F}
    (hM : (rowBlockMatrix (A - A')).rank = 0) (hE : (E - E').rank = 0) :
    (A, E) = (A', E') := by
  have hAE_zero : E - E' = 0 := by
    ext i j
    have hcol : (E - E').col j ∈ LinearMap.range (E - E').mulVecLin :=
      Matrix.col_mem_range_mulVecLin (E - E') j
    have hbot : LinearMap.range (E - E').mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hE
    rw [hbot, Submodule.mem_bot] at hcol
    exact congrFun hcol i
  have hM_zero : rowBlockMatrix (A - A') = 0 := by
    ext i p
    have hcol : (rowBlockMatrix (A - A')).col p ∈
        LinearMap.range (rowBlockMatrix (A - A')).mulVecLin :=
      Matrix.col_mem_range_mulVecLin (rowBlockMatrix (A - A')) p
    have hbot : LinearMap.range (rowBlockMatrix (A - A')).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hM
    rw [hbot, Submodule.mem_bot] at hcol
    exact congrFun hcol i
  have hA : A = A' := sub_eq_zero.mp <| rowBlockMatrix_injective (by
    rw [hM_zero, show (0 : Fin d → Matrix (Fin n) (Fin n) F) = fun _ ↦ 0 from rfl]
    ext r p; simp)
  exact Prod.ext hA (sub_eq_zero.mp hAE_zero)

end KroneckerCapelli

/-! ### Lemma 3.2: Upper Bound on Matrices of Rank `k` -/

section RankKBound

private noncomputable def colBasisMatrices (F : Type*) [Field F] [Fintype F]
    (n t : ℕ) (S : Finset (Fin t)) : Finset (Matrix (Fin n) (Fin t) F) := by
  classical
  exact Finset.univ.filter fun A : Matrix (Fin n) (Fin t) F ↦
    LinearIndependent F (fun s : S ↦ A.col s.1) ∧
      ∀ j : Fin t, A.col j ∈ Submodule.span F (Set.range (fun s : S ↦ A.col s.1))

private lemma mem_colBasisMatrices {F : Type*} [Field F] [Fintype F]
    {n t : ℕ} {S : Finset (Fin t)} {A : Matrix (Fin n) (Fin t) F} :
    A ∈ colBasisMatrices F n t S ↔
      LinearIndependent F (fun s : S ↦ A.col s.1) ∧
        ∀ j : Fin t, A.col j ∈ Submodule.span F (Set.range (fun s : S ↦ A.col s.1)) := by
  classical
  simp [colBasisMatrices]

private lemma exists_subset_mem_colBasisMatrices {F : Type*} [Field F] [Fintype F]
    {n t k : ℕ} {A : Matrix (Fin n) (Fin t) F} (hA : A ∈ Matrix.rankFinset (Fin n) (Fin t) F k) :
    ∃ S ∈ (Finset.univ : Finset (Fin t)).powersetCard k, A ∈ colBasisMatrices F n t S := by
  classical
  rw [Matrix.mem_rankFinset] at hA
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent F (Set.range A.col)
  have hb_fin : b.Finite := (Set.finite_range A.col).subset hb_sub
  let : Fintype b := hb_fin.fintype
  have hchoose : ∀ x : b, ∃ j : Fin t, A.col j = x.1 := fun x ↦ hb_sub x.2
  let f : b → Fin t := fun x ↦ Classical.choose (hchoose x)
  have hf_spec : ∀ x : b, A.col (f x) = x.1 := fun x ↦ Classical.choose_spec (hchoose x)
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (by rw [← hf_spec x, ← hf_spec y, hxy])
  let S : Finset (Fin t) := Finset.univ.image f
  have hS_card : S.card = k := by
    have hcard_b : Fintype.card b = k := by
      have hdim := finrank_span_eq_card hb_li
      rw [Subtype.range_coe, hb_span, ← Matrix.range_mulVecLin, ← Matrix.rank, hA] at hdim
      exact hdim.symm
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard_b]
  let hf_eq : b ≃ S :=
    Equiv.ofBijective (fun x ↦ ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      ⟨fun x y h ↦ hf_inj (congrArg Subtype.val h), fun ⟨j, hj⟩ ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
        exact ⟨x, rfl⟩⟩
  have hf_eq_apply : ∀ x : b, (hf_eq x).1 = f x := fun _ ↦ rfl
  have hS_li : LinearIndependent F (fun s : S ↦ A.col s.1) := by
    have hcomp : (fun s : S ↦ A.col s.1) ∘ hf_eq = ((↑) : b → Fin n → F) := by
      ext x i
      simp only [Function.comp_apply, hf_eq_apply]
      exact congrFun (hf_spec x) i
    exact (linearIndependent_equiv' hf_eq hcomp).mp hb_li
  have hrange_eq : Set.range (fun s : S ↦ A.col s.1) = b := by
    ext v
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨x, hx⟩ := hf_eq.surjective s
      rw [← hx]
      dsimp only
      rw [hf_eq_apply, hf_spec x]
      exact x.2
    · intro hv
      refine ⟨hf_eq ⟨v, hv⟩, ?_⟩
      dsimp only
      rw [hf_eq_apply, hf_spec ⟨v, hv⟩]
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
  rw [mem_colBasisMatrices]
  refine ⟨hS_li, fun j ↦ ?_⟩
  rw [hrange_eq, hb_span]
  exact Submodule.subset_span ⟨j, rfl⟩

private lemma card_colBasisMatrices {F : Type*} [Field F] [Fintype F]
    {n t k : ℕ} (hk : k ≤ n) {S : Finset (Fin t)} (hS : S.card = k) :
    (colBasisMatrices F n t S).card =
      (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
        Fintype.card F ^ ((t - k) * k) := by
  classical
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  let P := { v : Fin k → (Fin n → F) // LinearIndependent F v } ×
    ({ j : Fin t // j ∉ S } → (Fin k → F))
  let toMat : P → { A : Matrix (Fin n) (Fin t) F // A ∈ colBasisMatrices F n t S } := fun p ↦
    let colFun : Fin t → (Fin n → F) := fun j ↦
      if hj : j ∈ S then p.1.1 (eS.symm ⟨j, hj⟩) else ∑ i : Fin k, p.2 ⟨j, hj⟩ i • p.1.1 i
    let A : Matrix (Fin n) (Fin t) F := Matrix.of fun r c ↦ colFun c r
    ⟨A, mem_colBasisMatrices.mpr ⟨by
      have hcomp : (fun s : S ↦ A.col s.1) = p.1.1 ∘ eS.symm := by
        ext s r
        simp [A, Matrix.col_apply, colFun, s.2]
      rw [hcomp]
      exact (linearIndependent_equiv eS.symm).mpr p.1.2,
      fun j ↦ by
        have hrange : Set.range (fun s : S ↦ A.col s.1) = Set.range p.1.1 := by
          ext w
          constructor
          · rintro ⟨s, rfl⟩
            refine ⟨eS.symm s, ?_⟩
            ext r
            simp [A, Matrix.col_apply, colFun, s.2]
          · rintro ⟨i, rfl⟩
            refine ⟨eS i, ?_⟩
            ext r
            simp [A, Matrix.col_apply, colFun, (eS i).2]
        rw [hrange]
        by_cases hj : j ∈ S
        · have hjcol : A.col j = p.1.1 (eS.symm ⟨j, hj⟩) := by
            ext r; simp [A, Matrix.col_apply, colFun, hj]
          rw [hjcol]
          exact Submodule.subset_span ⟨_, rfl⟩
        · have hjcol : A.col j = ∑ i : Fin k, p.2 ⟨j, hj⟩ i • p.1.1 i := by
            ext r; simp [A, Matrix.col_apply, colFun, hj]
          rw [hjcol]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩⟩
  have hbij : Function.Bijective toMat := by
    constructor
    · rintro ⟨⟨v₁, hv₁⟩, α₁⟩ ⟨⟨v₂, hv₂⟩, α₂⟩ h
      have hmat : (toMat (⟨v₁, hv₁⟩, α₁)).1 = (toMat (⟨v₂, hv₂⟩, α₂)).1 :=
        congrArg Subtype.val h
      have hv : v₁ = v₂ := by
        ext i r
        have hcol := congrArg (fun M : Matrix (Fin n) (Fin t) F ↦ M r (eS i).1) hmat
        simpa [toMat, (eS i).2] using hcol
      have hα : α₁ = α₂ := by
        ext j i
        have hcol : (toMat (⟨v₁, hv₁⟩, α₁)).1.col j.1 = (toMat (⟨v₂, hv₂⟩, α₂)).1.col j.1 :=
          congrArg (fun M : Matrix (Fin n) (Fin t) F ↦ M.col j.1) hmat
        have hsum : ∑ l : Fin k, α₁ j l • v₁ l = ∑ l : Fin k, α₂ j l • v₂ l := by
          ext r
          have hr := congrFun hcol r
          simpa [toMat, Matrix.col_apply, j.2] using hr
        rw [← hv] at hsum
        exact Fintype.linearIndependent_iffₛ.mp hv₁ (α₁ j) (α₂ j) hsum i
      exact Prod.ext (Subtype.ext hv) hα
    · rintro ⟨A, hA⟩
      rw [mem_colBasisMatrices] at hA
      let v : Fin k → (Fin n → F) := fun i ↦ A.col (eS i).1
      have hv : LinearIndependent F v := (linearIndependent_equiv eS).mpr hA.1
      have hrange : Set.range v = Set.range (fun s : S ↦ A.col s.1) := by
        ext w
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨eS i, rfl⟩
        · rintro ⟨s, rfl⟩; exact ⟨eS.symm s, by simp [v]⟩
      have hex : ∀ j : { j : Fin t // j ∉ S },
          ∃ c : Fin k → F, ∑ i : Fin k, c i • v i = A.col j.1 := by
        intro j
        have hjmem := hA.2 j.1
        rw [← hrange, Submodule.mem_span_range_iff_exists_fun] at hjmem
        exact hjmem
      let α : { j : Fin t // j ∉ S } → (Fin k → F) := fun j ↦ Classical.choose (hex j)
      have hα_spec : ∀ j : { j : Fin t // j ∉ S },
          ∑ i : Fin k, α j i • v i = A.col j.1 := fun j ↦ Classical.choose_spec (hex j)
      refine ⟨(⟨v, hv⟩, α), Subtype.ext ?_⟩
      ext r c
      by_cases hc : c ∈ S
      · simp [toMat, v, hc]
      · have := congrFun (hα_spec ⟨c, hc⟩) r
        simpa [toMat, hc] using this
  have hcard_S_compl : Fintype.card { j : Fin t // j ∉ S } = t - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hcard_P :
      Nat.card P =
        (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ ((t - k) * k) := by
    rw [Nat.card_prod]
    have hli :
        Nat.card { v : Fin k → (Fin n → F) // LinearIndependent F v } =
          ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
      have hfinrank : Module.finrank F (Fin n → F) = n := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      rw [card_linearIndependent (by rw [hfinrank]; exact hk), hfinrank,
        Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card F ^ n - Fintype.card F ^ i)]
    have hα :
        Nat.card ({ j : Fin t // j ∉ S } → (Fin k → F)) = Fintype.card F ^ ((t - k) * k) := by
      rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, hcard_S_compl, ← pow_mul, mul_comm k (t - k)]
    rw [hli, hα]
  have hcard_lhs :
      (colBasisMatrices F n t S).card =
        Nat.card { A : Matrix (Fin n) (Fin t) F // A ∈ colBasisMatrices F n t S } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_lhs, ← Nat.card_congr (Equiv.ofBijective toMat hbij), hcard_P]

/-- Non-strict column-selection upper bound on rank-`k` matrices: for any finite field `F` with
`q = Fintype.card F` and any `n t k : ℕ` with `k ≤ n`,
`#(Matrix.rankFinset (Fin n) (Fin t) F k) ≤ t.choose k * (∏ i ∈ range k, (q ^ n - q ^ i)) *
q ^ ((t - k) * k)`. Holds for all `k ≤ n` without requiring `n < t`. -/
theorem card_rankFinset_le_choose_mul (F : Type*) [Field F] [Fintype F]
    {n t k : ℕ} (hk : k ≤ n) :
    (Matrix.rankFinset (Fin n) (Fin t) F k).card ≤
      t.choose k * (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
        Fintype.card F ^ ((t - k) * k) := by
  classical
  let P := (Finset.univ : Finset (Fin t)).powersetCard k
  have hsub : Matrix.rankFinset (Fin n) (Fin t) F k ⊆ P.biUnion (colBasisMatrices F n t) := by
    intro A hA
    obtain ⟨S, hSP, hAS⟩ := exists_subset_mem_colBasisMatrices hA
    exact Finset.mem_biUnion.mpr ⟨S, hSP, hAS⟩
  have hsum :
      ∑ S ∈ P, (colBasisMatrices F n t S).card =
        t.choose k * (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ ((t - k) * k) := by
    have hconst : ∀ S ∈ P,
        (colBasisMatrices F n t S).card =
          (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
            Fintype.card F ^ ((t - k) * k) := fun S hS ↦
      card_colBasisMatrices hk (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
  exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans hsum.le)

/-- Power-form upper bound on rank-`k` matrices: for any finite field `F` with
`q = Fintype.card F` and any `n t k : ℕ` with `k ≤ n`,
`#(Matrix.rankFinset (Fin n) (Fin t) F k) ≤ t.choose k * q ^ (n * k + k * (t - k))`. -/
theorem card_rankFinset_le_choose_mul_pow (F : Type*) [Field F] [Fintype F]
    {n t k : ℕ} (hk : k ≤ n) :
    (Matrix.rankFinset (Fin n) (Fin t) F k).card ≤
      t.choose k * Fintype.card F ^ (n * k + k * (t - k)) := by
  have hprod :
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) ≤
        Fintype.card F ^ (n * k) := by
    calc ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)
        ≤ ∏ _i ∈ Finset.range k, Fintype.card F ^ n :=
          Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
      _ = (Fintype.card F ^ n) ^ k := by
          rw [Finset.prod_const, Finset.card_range]
      _ = Fintype.card F ^ (n * k) := by rw [← pow_mul]
  calc (Matrix.rankFinset (Fin n) (Fin t) F k).card
      ≤ t.choose k * (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ ((t - k) * k) := card_rankFinset_le_choose_mul F hk
    _ = t.choose k * ((∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ (k * (t - k))) := by rw [mul_assoc, mul_comm (t - k) k]
    _ ≤ t.choose k * (Fintype.card F ^ (n * k) * Fintype.card F ^ (k * (t - k))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hprod)
    _ = t.choose k * Fintype.card F ^ (n * k + k * (t - k)) := by rw [pow_add]

/-- Field-uniform positive-constant version of `card_rankFinset_le_choose_mul_pow`: for all
`n t k : ℕ` with `k ≤ n`, there exists `C : ℕ` (`C = max (t.choose k) 1 > 0`) depending only on
`t` and `k` such that `#(Matrix.rankFinset (Fin n) (Fin t) F k) ≤ C * |F| ^ (n * k + k * (t - k))`
for every finite field `F`. -/
theorem exists_pos_const_card_rankFinset_le {n t k : ℕ} (hk : k ≤ n) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F],
      (Matrix.rankFinset (Fin n) (Fin t) F k).card ≤
        C * Fintype.card F ^ (n * k + k * (t - k)) :=
  ⟨max (t.choose k) 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    fun F _ _ ↦ (card_rankFinset_le_choose_mul_pow F hk).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))⟩

/-- When `1 ≤ k`, `k ≤ n`, and `n < t`, the column-selection bound on rank-`k` matrices is strict
(`<`), because any rank-`k` matrix with two equal basis columns belongs to at least two `k`-element
column-selection fibers. -/
theorem card_rankFinset_lt_choose_mul_of_pos (F : Type*) [Field F] [Fintype F]
    {n t k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnt : n < t) :
    (Matrix.rankFinset (Fin n) (Fin t) F k).card <
      t.choose k * (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
        Fintype.card F ^ ((t - k) * k) := by
  classical
  let P := (Finset.univ : Finset (Fin t)).powersetCard k
  have hsub : Matrix.rankFinset (Fin n) (Fin t) F k ⊆ P.biUnion (colBasisMatrices F n t) := by
    intro A hA
    obtain ⟨S, hSP, hAS⟩ := exists_subset_mem_colBasisMatrices hA
    exact Finset.mem_biUnion.mpr ⟨S, hSP, hAS⟩
  let A₀ : Matrix (Fin n) (Fin t) F := Matrix.of fun r c ↦
    if c.1 < k then (if r.1 = c.1 then 1 else 0)
    else if c.1 = k ∧ r.1 = 0 then 1 else 0
  let f₁ : Fin k ↪ Fin t :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f₂ : Fin k ↪ Fin t :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hval := congrArg Fin.val h
      dsimp at hval
      omega)⟩
  have hf₁_apply : ∀ i : Fin k, (f₁ i).1 = i.1 := fun _ ↦ rfl
  have hf₂_apply : ∀ i : Fin k, (f₂ i).1 = i.1 + 1 := fun _ ↦ rfl
  let S₁ : Finset (Fin t) := Finset.univ.map f₁
  let S₂ : Finset (Fin t) := Finset.univ.map f₂
  have hS₁P : S₁ ∈ P :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [S₁]⟩
  have hS₂P : S₂ ∈ P :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [S₂]⟩
  have hS₁₂ : S₁ ≠ S₂ := by
    intro heq
    have h0 : (⟨0, by omega⟩ : Fin t) ∈ S₁ :=
      Finset.mem_map.mpr ⟨⟨0, hk1⟩, Finset.mem_univ _, rfl⟩
    rw [heq, Finset.mem_map] at h0
    obtain ⟨i, _, hi⟩ := h0
    have hval := congrArg Fin.val hi
    rw [hf₂_apply] at hval
    simp at hval
  have hA₀_col1 : ∀ (c : Fin t) (hc : c.1 < k),
      A₀.col c = Pi.single (⟨c.1, lt_of_lt_of_le hc hkn⟩ : Fin n) (1 : F) := by
    intro c hc
    ext r
    simp [A₀, Matrix.col_apply, hc, Pi.single_apply, Fin.ext_iff]
  have hA₀_colk : ∀ (c : Fin t), c.1 = k →
      A₀.col c = Pi.single (⟨0, by omega⟩ : Fin n) (1 : F) := by
    intro c hc
    ext r
    simp [A₀, Matrix.col_apply, hc, Pi.single_apply, Fin.ext_iff]
  have hA₀_colgt : ∀ c : Fin t, k < c.1 → A₀.col c = 0 := by
    intro c hc
    ext r
    have hnlt : ¬ c.1 < k := by omega
    have hne : c.1 ≠ k := by omega
    simp [A₀, Matrix.col_apply, hnlt, hne]
  have hA₀_S₁ : A₀ ∈ colBasisMatrices F n t S₁ := by
    rw [mem_colBasisMatrices]
    have hmem₁ : ∀ s : S₁, s.1.1 < k := by
      rintro ⟨c, hc⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hc
      have hval : (f₁ i).1 = c.1 := congrArg Fin.val hi
      rw [hf₁_apply] at hval
      dsimp
      omega
    let g₁ : S₁ → Fin n := fun s ↦ ⟨s.1.1, lt_of_lt_of_le (hmem₁ s) hkn⟩
    have hg₁_inj : Function.Injective g₁ := fun a b h ↦
      Subtype.ext (Fin.ext (by simpa [g₁] using congrArg Fin.val h))
    have hcols₁ : (fun s : S₁ ↦ A₀.col s.1) = fun s : S₁ ↦ Pi.single (g₁ s) (1 : F) := by
      ext s r
      exact congrFun (hA₀_col1 s.1 (hmem₁ s)) r
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hcols₁]
      exact (Pi.linearIndependent_single_one (Fin n) F).comp g₁ hg₁_inj
    · rcases lt_trichotomy j.1 k with hj | hj | hj
      · have hjS : j ∈ S₁ := Finset.mem_map.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
        exact Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩
      · have h0S : (⟨0, by omega⟩ : Fin t) ∈ S₁ :=
          Finset.mem_map.mpr ⟨⟨0, hk1⟩, Finset.mem_univ _, rfl⟩
        have hcol_eq : A₀.col j = A₀.col ⟨0, by omega⟩ := by
          rw [hA₀_colk j hj, hA₀_col1 ⟨0, by omega⟩ hk1]
        rw [hcol_eq]
        exact Submodule.subset_span ⟨⟨⟨0, by omega⟩, h0S⟩, rfl⟩
      · rw [hA₀_colgt j hj]
        exact Submodule.zero_mem _
  have hA₀_S₂ : A₀ ∈ colBasisMatrices F n t S₂ := by
    rw [mem_colBasisMatrices]
    have hmem₂ : ∀ s : S₂, 1 ≤ s.1.1 ∧ s.1.1 ≤ k := by
      rintro ⟨c, hc⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hc
      have hval : (f₂ i).1 = c.1 := congrArg Fin.val hi
      rw [hf₂_apply] at hval
      dsimp
      omega
    let g₂ : S₂ → Fin n := fun s ↦
      if hsk : s.1.1 = k then ⟨0, by omega⟩
      else ⟨s.1.1, lt_of_lt_of_le (Nat.lt_of_le_of_ne (hmem₂ s).2 hsk) hkn⟩
    have hg₂_inj : Function.Injective g₂ := by
      intro a b hab
      have ha := hmem₂ a
      have hb := hmem₂ b
      by_cases hka : a.1.1 = k <;> by_cases hkb : b.1.1 = k
      · exact Subtype.ext (Fin.ext (hka.trans hkb.symm))
      · have h0 : (0 : ℕ) = b.1.1 := by simpa [g₂, hka, hkb] using congrArg Fin.val hab
        omega
      · have h0 : a.1.1 = (0 : ℕ) := by simpa [g₂, hka, hkb] using congrArg Fin.val hab
        omega
      · have hval : a.1.1 = b.1.1 := by simpa [g₂, hka, hkb] using congrArg Fin.val hab
        exact Subtype.ext (Fin.ext hval)
    have hcols₂ : (fun s : S₂ ↦ A₀.col s.1) = fun s : S₂ ↦ Pi.single (g₂ s) (1 : F) := by
      ext s r
      by_cases hsk : s.1.1 = k
      · have h1 := congrFun (hA₀_colk s.1 hsk) r
        simpa [g₂, hsk] using h1
      · have hslt : s.1.1 < k := Nat.lt_of_le_of_ne (hmem₂ s).2 hsk
        have h1 := congrFun (hA₀_col1 s.1 hslt) r
        simpa [g₂, hsk] using h1
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hcols₂]
      exact (Pi.linearIndependent_single_one (Fin n) F).comp g₂ hg₂_inj
    · by_cases hj0 : j.1 = 0
      · have hkS : (⟨k, by omega⟩ : Fin t) ∈ S₂ :=
          Finset.mem_map.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by
            apply Fin.ext; rw [hf₂_apply]; simp; omega⟩
        have hcol_eq : A₀.col j = A₀.col ⟨k, by omega⟩ := by
          rw [hA₀_col1 j (by omega), hA₀_colk ⟨k, by omega⟩ rfl]
          simp [hj0]
        rw [hcol_eq]
        exact Submodule.subset_span ⟨⟨⟨k, by omega⟩, hkS⟩, rfl⟩
      · rcases le_or_gt j.1 k with hj | hj
        · have hjS : j ∈ S₂ :=
            Finset.mem_map.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, by
              apply Fin.ext; rw [hf₂_apply]; simp; omega⟩
          exact Submodule.subset_span ⟨⟨j, hjS⟩, rfl⟩
        · rw [hA₀_colgt j hj]
          exact Submodule.zero_mem _
  let B := (P.erase S₁).biUnion (colBasisMatrices F n t)
  have hP_union : P.biUnion (colBasisMatrices F n t) = colBasisMatrices F n t S₁ ∪ B := by
    have hP_ins : insert S₁ (P.erase S₁) = P := Finset.insert_erase hS₁P
    calc P.biUnion (colBasisMatrices F n t)
        = (insert S₁ (P.erase S₁)).biUnion (colBasisMatrices F n t) := by rw [hP_ins]
      _ = colBasisMatrices F n t S₁ ∪ B := by rw [Finset.biUnion_insert]
  have hA₀_B : A₀ ∈ B :=
    Finset.mem_biUnion.mpr ⟨S₂, Finset.mem_erase.mpr ⟨hS₁₂.symm, hS₂P⟩, hA₀_S₂⟩
  have hpos_inter : 0 < (colBasisMatrices F n t S₁ ∩ B).card :=
    Finset.card_pos.mpr ⟨A₀, Finset.mem_inter.mpr ⟨hA₀_S₁, hA₀_B⟩⟩
  have hcard_union :
      (P.biUnion (colBasisMatrices F n t)).card <
        (colBasisMatrices F n t S₁).card + B.card := by
    rw [hP_union]
    have hadd := Finset.card_union_add_card_inter (colBasisMatrices F n t S₁) B
    omega
  have hB_le : B.card ≤ ∑ S ∈ P.erase S₁, (colBasisMatrices F n t S).card :=
    Finset.card_biUnion_le
  have hsum_eq :
      (colBasisMatrices F n t S₁).card + ∑ S ∈ P.erase S₁, (colBasisMatrices F n t S).card =
        ∑ S ∈ P, (colBasisMatrices F n t S).card :=
    Finset.add_sum_erase P (fun S ↦ (colBasisMatrices F n t S).card) hS₁P
  have hsum :
      ∑ S ∈ P, (colBasisMatrices F n t S).card =
        t.choose k * (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ ((t - k) * k) := by
    have hconst : ∀ S ∈ P,
        (colBasisMatrices F n t S).card =
          (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
            Fintype.card F ^ ((t - k) * k) := fun S hS ↦
      card_colBasisMatrices hkn (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
  calc (Matrix.rankFinset (Fin n) (Fin t) F k).card
      ≤ (P.biUnion (colBasisMatrices F n t)).card := Finset.card_le_card hsub
    _ < (colBasisMatrices F n t S₁).card + B.card := hcard_union
    _ ≤ (colBasisMatrices F n t S₁).card + ∑ S ∈ P.erase S₁, (colBasisMatrices F n t S).card :=
        Nat.add_le_add_left hB_le _
    _ = ∑ S ∈ P, (colBasisMatrices F n t S).card := hsum_eq
    _ = t.choose k * (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ ((t - k) * k) := hsum

/-- Strict power-form bound when `1 ≤ k`, `k ≤ n`, and `n < t`. -/
theorem card_rankFinset_lt_choose_mul_pow_of_pos (F : Type*) [Field F] [Fintype F]
    {n t k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnt : n < t) :
    (Matrix.rankFinset (Fin n) (Fin t) F k).card <
      t.choose k * Fintype.card F ^ (n * k + k * (t - k)) := by
  have hprod :
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) ≤
        Fintype.card F ^ (n * k) := by
    calc ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)
        ≤ ∏ _i ∈ Finset.range k, Fintype.card F ^ n :=
          Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
      _ = (Fintype.card F ^ n) ^ k := by
          rw [Finset.prod_const, Finset.card_range]
      _ = Fintype.card F ^ (n * k) := by rw [← pow_mul]
  calc (Matrix.rankFinset (Fin n) (Fin t) F k).card
      < t.choose k * (∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ ((t - k) * k) :=
        card_rankFinset_lt_choose_mul_of_pos F hk1 hkn hnt
    _ = t.choose k * ((∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)) *
          Fintype.card F ^ (k * (t - k))) := by rw [mul_assoc, mul_comm (t - k) k]
    _ ≤ t.choose k * (Fintype.card F ^ (n * k) * Fintype.card F ^ (k * (t - k))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hprod)
    _ = t.choose k * Fintype.card F ^ (n * k + k * (t - k)) := by rw [pow_add]

/-- Boundary counterexample to strict inequality at `k = 0` in the column-selection rank bound:
over `ZMod 3` with `n = 1 < 2 = t` and `k = 0 ≤ 1`, there is `1` matrix of rank `0`, matching the
bound `2.choose 0 * (∏ i ∈ range 0, ...) * 3 ^ 0 = 1`. -/
theorem rank_k_lemma_zero_counterexample :
    (Matrix.rankFinset (Fin 1) (Fin 2) (ZMod 3) 0).card = 1 ∧
      Nat.choose 2 0 * (∏ i ∈ Finset.range 0,
        (Fintype.card (ZMod 3) ^ 1 - Fintype.card (ZMod 3) ^ i)) *
          Fintype.card (ZMod 3) ^ ((2 - 0) * 0) = 1 ∧
      ¬ ((Matrix.rankFinset (Fin 1) (Fin 2) (ZMod 3) 0).card <
        Nat.choose 2 0 * (∏ i ∈ Finset.range 0,
          (Fintype.card (ZMod 3) ^ 1 - Fintype.card (ZMod 3) ^ i)) *
            Fintype.card (ZMod 3) ^ ((2 - 0) * 0)) := by
  have hcard : (Matrix.rankFinset (Fin 1) (Fin 2) (ZMod 3) 0).card = 1 :=
    Matrix.card_rankFinset_zero
  have hrhs :
      Nat.choose 2 0 * (∏ i ∈ Finset.range 0,
        (Fintype.card (ZMod 3) ^ 1 - Fintype.card (ZMod 3) ^ i)) *
          Fintype.card (ZMod 3) ^ ((2 - 0) * 0) = 1 := by
    simp
  refine ⟨hcard, hrhs, ?_⟩
  omega

/-- Boundary counterexample to strict inequality at `k = 0` with `2 ≤ n` (`n = 2 < 4 = t`,
`d = 2`, odd prime field `ZMod 3`): both the count of rank-`0` `2 × 4` matrices and the
column-selection upper bound equal `1`. -/
theorem rank_k_lemma_zero_counterexample_fin_two :
    (Matrix.rankFinset (Fin 2) (Fin 4) (ZMod 3) 0).card = 1 ∧
      Nat.choose 4 0 * (∏ i ∈ Finset.range 0,
        (Fintype.card (ZMod 3) ^ 2 - Fintype.card (ZMod 3) ^ i)) *
          Fintype.card (ZMod 3) ^ ((4 - 0) * 0) = 1 ∧
      ¬ ((Matrix.rankFinset (Fin 2) (Fin 4) (ZMod 3) 0).card <
        Nat.choose 4 0 * (∏ i ∈ Finset.range 0,
          (Fintype.card (ZMod 3) ^ 2 - Fintype.card (ZMod 3) ^ i)) *
            Fintype.card (ZMod 3) ^ ((4 - 0) * 0)) := by
  have hcard : (Matrix.rankFinset (Fin 2) (Fin 4) (ZMod 3) 0).card = 1 :=
    Matrix.card_rankFinset_zero
  have hrhs :
      Nat.choose 4 0 * (∏ i ∈ Finset.range 0,
        (Fintype.card (ZMod 3) ^ 2 - Fintype.card (ZMod 3) ^ i)) *
          Fintype.card (ZMod 3) ^ ((4 - 0) * 0) = 1 := by
    simp
  refine ⟨hcard, hrhs, ?_⟩
  omega

end RankKBound

/-! ### Counting Solvable Rank-Restricted Matrix Pairs -/

section SolvableMatrixPairs

/-- Upper bound on solvable rank-restricted matrix pairs: for every finite field `F` with
`q = Fintype.card F` and all `n t m k : ℕ` with `k ≤ m` and `m ≤ n`,
`solvableMatrixRankPairCount F n t m k ≤ (t.choose m * n.choose k) *
q ^ (n * m + m * (t - m) + m * k + k * (n - k))`. -/
theorem solvableMatrixRankPairCount_le (F : Type*) [Field F] [Fintype F]
    {n t m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    solvableMatrixRankPairCount F n t m k ≤
      (t.choose m * n.choose k) *
        Fintype.card F ^ (n * m + m * (t - m) + m * k + k * (n - k)) := by
  classical
  let solC : Matrix (Fin n) (Fin t) F → Finset (Matrix (Fin n) (Fin n) F) := fun M ↦
    Finset.univ.filter fun C : Matrix (Fin n) (Fin n) F ↦
      C.rank = k ∧ ∃ Z : Matrix (Fin t) (Fin n) F, M * Z = C
  let pairs := (Finset.univ : Finset (Matrix (Fin n) (Fin t) F × Matrix (Fin n) (Fin n) F)).filter
    fun p ↦ p.1.rank = m ∧ p.2.rank = k ∧
      ∃ Z : Matrix (Fin t) (Fin n) F, (p.1 * Z : Matrix (Fin n) (Fin n) F) = p.2
  have hcov : pairs ⊆
      (Matrix.rankFinset (Fin n) (Fin t) F m).biUnion fun M ↦
        (solC M).image fun C ↦ (M, C) := by
    rintro ⟨M, C⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨hM, hC, hsol⟩
    refine Finset.mem_biUnion.mpr ⟨M, (Matrix.mem_rankFinset m M).mpr hM, ?_⟩
    exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hsol⟩, rfl⟩
  have hfiber : ∀ M ∈ Matrix.rankFinset (Fin n) (Fin t) F m,
      (solC M).card ≤ n.choose k * Fintype.card F ^ (m * k + k * (n - k)) := by
    intro M hM
    rw [Matrix.mem_rankFinset] at hM
    obtain ⟨L₀, R₀, hMR⟩ := M.exists_eq_mul_fin_rank
    let L : Matrix (Fin n) (Fin m) F := L₀.submatrix id (finCongr hM).symm
    let R : Matrix (Fin m) (Fin t) F := R₀.submatrix (finCongr hM).symm id
    have hMLR : M = L * R := by
      simpa [L, R, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] using hMR
    have hMcard : M.rank = Fintype.card (Fin m) := hM.trans (Fintype.card_fin m).symm
    have hLrank : L.rank = Fintype.card (Fin m) := Matrix.rank_left_factor_eq hMcard hMLR
    have hLrange : LinearMap.range L.mulVecLin = LinearMap.range M.mulVecLin :=
      Matrix.range_left_factor_eq hMcard hMLR
    have hCsub : solC M ⊆ (Matrix.rankFinset (Fin m) (Fin n) F k).image (fun Y ↦ L * Y) := by
      intro C hC
      rw [Finset.mem_filter] at hC
      rcases hC.2 with ⟨hCrank, hCsol⟩
      have hCcols : ∀ j : Fin n, C.col j ∈ LinearMap.range L.mulVecLin := by
        rw [hLrange]
        exact (exists_mul_eq_iff_forall_col_mem_range M C).mp hCsol
      obtain ⟨Y, hLY⟩ := Matrix.exists_mul_eq_of_range_le hCcols
      have hYrank : Y.rank = k := by
        rw [← Matrix.rank_mul_eq_right_of_rank_eq_card L Y hLrank, hLY, hCrank]
      exact Finset.mem_image.mpr ⟨Y, (Matrix.mem_rankFinset k Y).mpr hYrank, hLY⟩
    calc (solC M).card
        ≤ ((Matrix.rankFinset (Fin m) (Fin n) F k).image (fun Y ↦ L * Y)).card :=
          Finset.card_le_card hCsub
      _ ≤ (Matrix.rankFinset (Fin m) (Fin n) F k).card := Finset.card_image_le
      _ ≤ n.choose k * Fintype.card F ^ (m * k + k * (n - k)) :=
          card_rankFinset_le_choose_mul_pow F hkm
  have hcount : solvableMatrixRankPairCount F n t m k ≤
      (Matrix.rankFinset (Fin n) (Fin t) F m).card *
        (n.choose k * Fintype.card F ^ (m * k + k * (n - k))) := by
    rw [solvableMatrixRankPairCount_def]
    calc pairs.card
        ≤ ((Matrix.rankFinset (Fin n) (Fin t) F m).biUnion fun M ↦
            (solC M).image fun C ↦ (M, C)).card := Finset.card_le_card hcov
      _ ≤ ∑ M ∈ Matrix.rankFinset (Fin n) (Fin t) F m,
            ((solC M).image fun C ↦ (M, C)).card := Finset.card_biUnion_le
      _ ≤ ∑ M ∈ Matrix.rankFinset (Fin n) (Fin t) F m, (solC M).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _M ∈ Matrix.rankFinset (Fin n) (Fin t) F m,
            n.choose k * Fintype.card F ^ (m * k + k * (n - k)) :=
          Finset.sum_le_sum hfiber
      _ = (Matrix.rankFinset (Fin n) (Fin t) F m).card *
            (n.choose k * Fintype.card F ^ (m * k + k * (n - k))) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hMbound :
      (Matrix.rankFinset (Fin n) (Fin t) F m).card ≤
        t.choose m * Fintype.card F ^ (n * m + m * (t - m)) :=
    card_rankFinset_le_choose_mul_pow F hmn
  calc solvableMatrixRankPairCount F n t m k
      ≤ (t.choose m * Fintype.card F ^ (n * m + m * (t - m))) *
          (n.choose k * Fintype.card F ^ (m * k + k * (n - k))) :=
        hcount.trans (Nat.mul_le_mul_right _ hMbound)
    _ = (t.choose m * n.choose k) *
          Fintype.card F ^ (n * m + m * (t - m) + m * k + k * (n - k)) := by
        have hexp :
            n * m + m * (t - m) + m * k + k * (n - k) =
              (n * m + m * (t - m)) + (m * k + k * (n - k)) := by
          ring
        rw [hexp, pow_add]
        ring

/-- Positive-constant formulation of `solvableMatrixRankPairCount_le`: for all `n t m k : ℕ` with
`k ≤ m` and `m ≤ n`, there exists `C : ℕ` (`C = max (t.choose m * n.choose k) 1 > 0`) depending
only on `n, t, m, k` such that `solvableMatrixRankPairCount F n t m k ≤ C * q ^ (...)` for every
finite field `F`. -/
theorem exists_pos_const_solvableMatrixRankPairCount_le
    {n t m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F],
      solvableMatrixRankPairCount F n t m k ≤
        C * Fintype.card F ^ (n * m + m * (t - m) + m * k + k * (n - k)) :=
  ⟨max (t.choose m * n.choose k) 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    fun F _ _ ↦ (solvableMatrixRankPairCount_le F hkm hmn).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))⟩

end SolvableMatrixPairs

end Papers.arxiv_2106_03319
