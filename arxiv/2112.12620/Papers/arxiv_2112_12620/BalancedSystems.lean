module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Matrix.AffineRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Balanced Linear Systems, Matroid Union Bounds, and Affine Rank of Solutions

This module formalizes the foundational linear-algebraic, matroid-theoretic, and affine-rank
preliminaries for systems of balanced homogeneous linear equations over fields and finite fields
from Dion Gijswijt, *Excluding affine configurations over a finite field* (`arXiv:2112.12620`).

## Main declarations

- `Papers.arxiv_2112_12620.submodRestrict`,
  `Papers.arxiv_2112_12620.exists_submodRestrict_bijective`,
  `Papers.arxiv_2112_12620.exists_submodRestrict_linearEquiv`: coordinate support isomorphism
  for finite-dimensional subspaces of `S → F`.
- `Papers.arxiv_2112_12620.IsRowBalanced`, `Papers.arxiv_2112_12620.IsSolution`,
  `Papers.arxiv_2112_12620.IsNontrivialSolution`, `Papers.arxiv_2112_12620.IsShapeSolution`,
  `Papers.arxiv_2112_12620.annBal`, `Papers.arxiv_2112_12620.rowSpace`,
  `Papers.arxiv_2112_12620.IsGenericSolution`, `Papers.arxiv_2112_12620.IsModerate`,
  `Papers.arxiv_2112_12620.IsTemperate`, `Papers.arxiv_2112_12620.blockElimMatrix`,
  `Papers.arxiv_2112_12620.isTemperate_blockElimMatrix_iff`: row-balanced systems, solution
  classes, balanced annihilators, moderate and temperate systems, and variable-equality block
  elimination.
- `Papers.arxiv_2112_12620.colRank`, `Papers.arxiv_2112_12620.IsColBasis`,
  `Papers.arxiv_2112_12620.exists_colIndep_subset_union_card_eq`,
  `Papers.arxiv_2112_12620.exists_disjoint_isColBasis_subset`,
  `Papers.arxiv_2112_12620.max_card_union_colIndep_eq_min`: matrix column-subset rank, column
  bases, and matroid union min–max formulas.
- `Papers.arxiv_2112_12620.affineRankTuple`, `Papers.arxiv_2112_12620.affineRankRestrict`,
  `Papers.arxiv_2112_12620.solutionsRankGeFinset`,
  `Papers.arxiv_2112_12620.affineRankTuple_add_finrank_annBal`,
  `Papers.arxiv_2112_12620.affineRankTuple_le_sub_of_isSolution`,
  `Papers.arxiv_2112_12620.affineRankTuple_eq_sub_iff_isGenericSolution`,
  `Papers.arxiv_2112_12620.exists_isGenericSolution_lowDim`,
  `Papers.arxiv_2112_12620.isColBasis_iff_affineRankRestrict_compl`: affine rank of vector tuples,
  affine rank–nullity, generic solution characterizations, low-dimensional generic solutions, and
  complementary affine-rank criterion for column bases.

## Source correspondence

- Section 1 (Introduction, lines 96–122, 207–215): `IsRowBalanced`, `IsSolution`,
  `IsNontrivialSolution`, `IsShapeSolution`, `IsGenericSolution`, `IsModerate`, `IsTemperate`,
  `IsTemperate.isModerate`, `blockElimMatrix`, `isTemperate_blockElimMatrix_iff`.
- Section 2, Lemma 2.1 (lines 254–256): `submodRestrict`,
  `exists_submodRestrict_bijective`, `exists_submodRestrict_linearEquiv`.
- Section 2, Proposition 2.3 (lines 296–305): `colRank`, `IsColBasis`,
  `exists_colIndep_subset_union_card_eq`, `exists_disjoint_isColBasis_subset`,
  `max_card_union_colIndep_eq_min`.
- Section 2, Lemmas 2.6–2.9 (,
  , , lines 309–377): `affineRankTuple`,
  `affineRankRestrict`, `solutionsRankGeFinset`, `affineRankTuple_add_finrank_annBal`,
  `affineRankTuple_le_sub_of_isSolution`, `affineRankTuple_eq_sub_iff_isGenericSolution`,
  `exists_isGenericSolution_lowDim`, `isColBasis_iff_affineRankRestrict_compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Coordinate Support Isomorphism for Subspaces of Function Spaces -/

/-- Restriction of a submodule `V ≤ (S → F)` to coordinates in a finite subset `T : Finset S`. -/
def submodRestrict {F S : Type*} [Semiring F] (V : Submodule F (S → F)) (T : Finset S) :
    V →ₗ[F] (T → F) where
  toFun f t := f.1 t.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `submodRestrict`. -/
theorem submodRestrict_def {F S : Type*} [Semiring F] (V : Submodule F (S → F)) (T : Finset S) :
    submodRestrict V T =
      { toFun := fun f t ↦ f.1 t.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `submodRestrict V T` at `f : V` and `t : T`. -/
@[simp, grind =]
theorem submodRestrict_apply {F S : Type*} [Semiring F] (V : Submodule F (S → F)) (T : Finset S)
    (f : V) (t : T) :
    submodRestrict V T f t = f.1 t.1 := rfl

private theorem exists_submodRestrict_bijective_aux {F S : Type*} [Field F] :
    ∀ (d : ℕ) (V : Submodule F (S → F)) [FiniteDimensional F V],
      Module.finrank F V = d →
        ∃ T : Finset S, T.card = d ∧ Bijective (submodRestrict V T) := by
  classical
  intro d
  induction d with
  | zero =>
    intro V _ hd
    refine ⟨∅, rfl, ?_⟩
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hd
    refine ⟨fun a b _ ↦ Subtype.ext ?_,
      fun y ↦ ⟨0, funext fun t ↦ (Finset.notMem_empty t.1 t.2).elim⟩⟩
    have ha : a.1 = 0 := (Submodule.mem_bot F).mp (hbot ▸ a.2)
    have hb : b.1 = 0 := (Submodule.mem_bot F).mp (hbot ▸ b.2)
    exact ha.trans hb.symm
  | succ d ih =>
    intro V _ hd
    have hne : V ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hd
      exact Nat.succ_ne_zero d hd.symm
    obtain ⟨g, hgV, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hgs_ex : ∃ s : S, g s ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg0 (funext hall)
    obtain ⟨s, hgs⟩ := hgs_ex
    let ev : V →ₗ[F] F :=
      { toFun := fun f ↦ f.1 s
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrng : Module.finrank F (LinearMap.range ev) = 1 := by
      have htop : LinearMap.range ev = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨(c * (g s)⁻¹) • ⟨g, hgV⟩, ?_⟩
        change (c * (g s)⁻¹) * g s = c
        rw [mul_assoc, inv_mul_cancel₀ hgs, mul_one]
      rw [htop, finrank_top, Module.finrank_self]
    have hker_dim : Module.finrank F (LinearMap.ker ev) = d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev
      rw [hrng, hd] at hrn
      omega
    let W' : Submodule F (S → F) := (LinearMap.ker ev).map V.subtype
    let eW : LinearMap.ker ev ≃ₗ[F] W' :=
      Submodule.equivMapOfInjective V.subtype V.injective_subtype (LinearMap.ker ev)
    have : FiniteDimensional F W' := Module.Finite.equiv eW
    have hW'_dim : Module.finrank F W' = d := eW.finrank_eq.symm.trans hker_dim
    obtain ⟨T₀, hT₀_card, hT₀_bij⟩ := ih W' hW'_dim
    have hs_notMem : s ∉ T₀ := by
      intro hs
      obtain ⟨w, hw⟩ := hT₀_bij.2 (Pi.single ⟨s, hs⟩ (1 : F))
      obtain ⟨f, hfW, hfw⟩ := w.2
      have h1 : w.1 s = 1 := by
        have ht := congr_fun hw ⟨s, hs⟩
        simpa [submodRestrict_apply] using ht
      have h0 : w.1 s = 0 := by
        have : f.1 s = 0 := hfW
        simpa [← hfw] using this
      exact one_ne_zero (h1.symm.trans h0)
    let T : Finset S := insert s T₀
    have hT_card : T.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hs_notMem, hT₀_card]
    have hinj : Injective (submodRestrict V T) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hfs : f.1 s = 0 := by
        simpa [submodRestrict_apply] using congr_fun hf ⟨s, Finset.mem_insert_self s T₀⟩
      have hfW : f ∈ LinearMap.ker ev := hfs
      let w : W' := ⟨f.1, ⟨f, hfW, rfl⟩⟩
      have hw0 : submodRestrict W' T₀ w = 0 := by
        ext t
        simpa [w, submodRestrict_apply] using
          congr_fun hf ⟨t.1, Finset.mem_insert_of_mem t.2⟩
      have hw_zero : w = 0 := hT₀_bij.1 (hw0.trans (map_zero _).symm)
      have hfval : f.1 = 0 := congr_arg Subtype.val hw_zero
      exact Subtype.ext hfval
    have hfin_eq : Module.finrank F V = Module.finrank F (T → F) := by
      rw [hd, Module.finrank_pi, Fintype.card_coe, hT_card]
    exact ⟨T, hT_card, hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩

/-- Every finite-dimensional subspace `V ≤ (S → F)` over a field `F` admits a finite coordinate set
`T : Finset S` of cardinality `Module.finrank F V` on which coordinate restriction is bijective. -/
theorem exists_submodRestrict_bijective {F S : Type*} [Field F] (V : Submodule F (S → F))
    [FiniteDimensional F V] :
    ∃ T : Finset S, T.card = Module.finrank F V ∧ Bijective (submodRestrict V T) :=
  exists_submodRestrict_bijective_aux (Module.finrank F V) V rfl

/-- Linear-equivalence packaging of `exists_submodRestrict_bijective`: there exist `T : Finset S`
with `T.card = Module.finrank F V` and `e : V ≃ₗ[F] (T → F)` given by coordinate restriction. -/
theorem exists_submodRestrict_linearEquiv {F S : Type*} [Field F] (V : Submodule F (S → F))
    [FiniteDimensional F V] :
    ∃ (T : Finset S) (e : V ≃ₗ[F] (T → F)),
      T.card = Module.finrank F V ∧ ∀ (f : V) (t : T), e f t = f.1 t.1 := by
  obtain ⟨T, hcard, hbij⟩ := exists_submodRestrict_bijective V
  exact ⟨T, LinearEquiv.ofBijective (submodRestrict V T) hbij, hcard, fun _ _ ↦ rfl⟩

/-! ### 2. Balanced Linear Systems and Solution Notions -/

/-- A matrix `A : Matrix (Fin m) (Fin k) F` is row-balanced if every row sums to zero. -/
def IsRowBalanced {F : Type*} [AddCommMonoid F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) : Prop :=
  ∀ i : Fin m, ∑ j : Fin k, A i j = 0

/-- Definitional unfolding of `IsRowBalanced`. -/
theorem isRowBalanced_def {F : Type*} [AddCommMonoid F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) :
    IsRowBalanced A = ∀ i : Fin m, ∑ j : Fin k, A i j = 0 := rfl

/-- Rowwise characterization of `IsRowBalanced`. -/
@[simp, grind =]
theorem isRowBalanced_iff {F : Type*} [AddCommMonoid F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} :
    IsRowBalanced A ↔ ∀ i : Fin m, ∑ j : Fin k, A i j = 0 := Iff.rfl

/-- If a row-balanced `m × k` matrix over a field has `k ≥ 1` and full row rank `m`, then
`m + 1 ≤ k`. -/
theorem rank_add_one_le_of_isRowBalanced {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hk : 1 ≤ k) (hbal : IsRowBalanced A) (hrank : A.rank = m) :
    m + 1 ≤ k := by
  let ones : Fin k → F := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, by omega⟩
    exact one_ne_zero this
  have hker : ones ∈ LinearMap.ker A.mulVecLin := by
    ext i
    simp [Matrix.mulVec, dotProduct, ones, hbal i]
  have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker A.mulVecLin) := by
    have hle : Submodule.span F {ones} ≤ LinearMap.ker A.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker)
    simpa [finrank_span_singleton hones_ne] using Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = k at hrn
  omega

/-- If a row-balanced `m × k` matrix over a field has `1 ≤ m` and full row rank `m`, then
`m + 1 ≤ k` and `2 ≤ k`. -/
theorem rank_add_one_le_and_two_le_of_isRowBalanced {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hm : 1 ≤ m) (hbal : IsRowBalanced A) (hrank : A.rank = m) :
    m + 1 ≤ k ∧ 2 ≤ k := by
  have hmk : m ≤ k := hrank ▸ A.rank_le_width
  have h1 : m + 1 ≤ k := rank_add_one_le_of_isRowBalanced (by omega) hbal hrank
  exact ⟨h1, by omega⟩

/-- A `k`-tuple of vectors `x : Fin k → (Fin n → F)` is a solution to the homogeneous system with
coefficient matrix `A` if `∑ j, A i j • x j = 0` for every row `i`. -/
def IsSolution {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) : Prop :=
  ∀ i : Fin m, ∑ j : Fin k, A i j • x j = 0

/-- Definitional unfolding of `IsSolution`. -/
theorem isSolution_def {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) :
    IsSolution A x = ∀ i : Fin m, ∑ j : Fin k, A i j • x j = 0 := rfl

/-- Equationwise characterization of `IsSolution`. -/
@[simp, grind =] theorem isSolution_iff {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)} :
    IsSolution A x ↔ ∀ i : Fin m, ∑ j : Fin k, A i j • x j = 0 := Iff.rfl

/-- Matrix-product characterization of `IsSolution`: `IsSolution A x` holds iff
`A * Matrix.of x = 0`. -/
theorem isSolution_iff_mul_eq_zero {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)} :
    IsSolution A x ↔ A * Matrix.of x = 0 := by
  rw [isSolution_iff, ← Matrix.ext_iff]
  exact forall_congr' fun i ↦ funext_iff.trans <| forall_congr' fun c ↦ by
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Any constant tuple `fun _ ↦ v` is a solution to a row-balanced system `A`. -/
theorem isSolution_const {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (v : Fin n → F) :
    IsSolution A (fun _ ↦ v) :=
  fun i ↦ by rw [← Finset.sum_smul, hbal i, zero_smul]

/-- Post-composing a solution tuple entrywise with an `F`-linear map preserves `IsSolution`. -/
theorem IsSolution.comp_linearMap {F : Type*} [Semiring F] {m k n n' : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)} (hx : IsSolution A x)
    (L : (Fin n → F) →ₗ[F] (Fin n' → F)) : IsSolution A (fun j ↦ L (x j)) :=
  fun i ↦ by simpa [map_sum, map_smul] using congr_arg L (hx i)

/-- Translating every vector of a solution tuple by a constant vector `v` preserves `IsSolution`
for any row-balanced matrix `A`. -/
theorem IsSolution.add_const {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A)
    {x : Fin k → (Fin n → F)} (hx : IsSolution A x) (v : Fin n → F) :
    IsSolution A (fun j ↦ x j + v) := fun i ↦ by
  simp only [smul_add, Finset.sum_add_distrib, hx i, zero_add, ← Finset.sum_smul, hbal i, zero_smul]

/-- Translation invariance of `IsSolution` over a ring when `A` is row-balanced. -/
theorem isSolution_add_const_iff {F : Type*} [Ring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A)
    (x : Fin k → (Fin n → F)) (v : Fin n → F) :
    IsSolution A (fun j ↦ x j + v) ↔ IsSolution A x :=
  ⟨fun h ↦ by simpa using h.add_const hbal (-v), fun h ↦ h.add_const hbal v⟩

/-- A solution `x` to `A` is nontrivial if `x i ≠ x j` for some indices `i, j`. -/
def IsNontrivialSolution {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) : Prop :=
  IsSolution A x ∧ ∃ i j : Fin k, x i ≠ x j

/-- Definitional unfolding of `IsNontrivialSolution`. -/
theorem isNontrivialSolution_def {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) :
    IsNontrivialSolution A x = (IsSolution A x ∧ ∃ i j : Fin k, x i ≠ x j) := rfl

/-- Characterization of `IsNontrivialSolution`. -/
@[simp, grind =] theorem isNontrivialSolution_iff {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)} :
    IsNontrivialSolution A x ↔ IsSolution A x ∧ ∃ i j : Fin k, x i ≠ x j := Iff.rfl

/-- A solution `x` to `A` is a shape solution if its components `x 0, …, x (k - 1)` are pairwise
distinct (`Function.Injective x`). -/
def IsShapeSolution {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) : Prop :=
  IsSolution A x ∧ Injective x

/-- Definitional unfolding of `IsShapeSolution`. -/
theorem isShapeSolution_def {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) :
    IsShapeSolution A x = (IsSolution A x ∧ Injective x) := rfl

/-- Characterization of `IsShapeSolution`. -/
@[simp, grind =] theorem isShapeSolution_iff {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)} :
    IsShapeSolution A x ↔ IsSolution A x ∧ Injective x := Iff.rfl

/-- When `2 ≤ k`, every shape solution is a nontrivial solution. -/
theorem IsShapeSolution.isNontrivialSolution {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)}
    (hx : IsShapeSolution A x) (hk : 2 ≤ k) : IsNontrivialSolution A x :=
  ⟨hx.1, ⟨0, by omega⟩, ⟨1, by omega⟩, fun heq ↦ absurd (congr_arg Fin.val (hx.2 heq)) (by simp)⟩

/-- The balanced annihilator submodule of a `k`-tuple `x : Fin k → (Fin n → F)`, consisting of all
coefficient vectors `μ : Fin k → F` with `∑ j, μ j • x j = 0` and `∑ j, μ j = 0`. -/
def annBal {F : Type*} [CommRing F] {k n : ℕ} (x : Fin k → (Fin n → F)) :
    Submodule F (Fin k → F) where
  carrier := { μ | ∑ j : Fin k, μ j • x j = 0 ∧ ∑ j : Fin k, μ j = 0 }
  zero_mem' := by simp
  add_mem' {μ ν} hμ hν :=
    ⟨by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hμ.1, hν.1, add_zero],
      by simp only [Pi.add_apply, Finset.sum_add_distrib, hμ.2, hν.2, add_zero]⟩
  smul_mem' c μ hμ :=
    ⟨by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hμ.1, smul_zero],
      by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hμ.2, mul_zero]⟩

/-- Definitional unfolding of `annBal` on underlying sets. -/
theorem annBal_def {F : Type*} [CommRing F] {k n : ℕ} (x : Fin k → (Fin n → F)) :
    (annBal x : Set (Fin k → F)) =
      { μ | ∑ j : Fin k, μ j • x j = 0 ∧ ∑ j : Fin k, μ j = 0 } := rfl

/-- Membership characterization for `annBal x`. -/
@[simp, grind =] theorem mem_annBal_iff {F : Type*} [CommRing F] {k n : ℕ}
    {x : Fin k → (Fin n → F)} {μ : Fin k → F} :
    μ ∈ annBal x ↔ ∑ j : Fin k, μ j • x j = 0 ∧ ∑ j : Fin k, μ j = 0 := Iff.rfl

/-- Translating all points of `x` by a constant vector `v` leaves `annBal` invariant. -/
@[simp] theorem annBal_add_const {F : Type*} [CommRing F] {k n : ℕ} (x : Fin k → (Fin n → F))
    (v : Fin n → F) : annBal (fun j ↦ x j + v) = annBal x := by
  ext μ
  simp only [mem_annBal_iff, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [h2, zero_smul, add_zero] at h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2, zero_smul, add_zero], h2⟩⟩

/-- Applying an injective linear map entrywise to `x` leaves `annBal` invariant. -/
theorem annBal_comp_linearMap_of_injective {F : Type*} [CommRing F] {k n n' : ℕ}
    (x : Fin k → (Fin n → F)) {L : (Fin n → F) →ₗ[F] (Fin n' → F)} (hL : Injective L) :
    annBal (fun j ↦ L (x j)) = annBal x := by
  ext μ
  refine mem_annBal_iff.trans <| (and_congr_left fun _ ↦ ?_).trans mem_annBal_iff.symm
  have hmap : (∑ j : Fin k, μ j • L (x j)) = L (∑ j : Fin k, μ j • x j) := by
    simp [map_sum, map_smul]
  rw [hmap, ← map_zero L, hL.eq_iff]

/-- The row space of `A : Matrix (Fin m) (Fin k) F`, defined as the `F`-span of its rows in
`Fin k → F`. -/
def rowSpace {F : Type*} [Semiring F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) :
    Submodule F (Fin k → F) := Submodule.span F (Set.range A)

/-- Definitional unfolding of `rowSpace`. -/
theorem rowSpace_def {F : Type*} [Semiring F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) :
    rowSpace A = Submodule.span F (Set.range A) := rfl

/-- Vector-matrix multiplication characterization of `rowSpace A`: `v ∈ rowSpace A` iff
`v = Matrix.vecMul c A` for some `c : Fin m → F`. -/
theorem mem_rowSpace_iff_exists_vecMul {F : Type*} [Semiring F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {v : Fin k → F} :
    v ∈ rowSpace A ↔ ∃ c : Fin m → F, Matrix.vecMul c A = v := by
  change v ∈ Submodule.span F (Set.range fun i : Fin m ↦ A i) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun c ↦ funext_iff.trans <| (forall_congr' fun j ↦ by
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]).trans
      funext_iff.symm

/-- Over a field, the dimension of `rowSpace A` equals `A.rank`. -/
theorem finrank_rowSpace_eq_rank {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) :
    Module.finrank F (rowSpace A) = A.rank := by
  rw [rowSpace_def, A.rank_eq_finrank_span_row]; rfl

/-- For a row-balanced matrix `A`, every vector in `rowSpace A` has zero coordinate sum. -/
theorem sum_eq_zero_of_mem_rowSpace {F : Type*} [Semiring F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) {μ : Fin k → F}
    (hμ : μ ∈ rowSpace A) : ∑ j : Fin k, μ j = 0 := by
  rw [rowSpace_def] at hμ
  induction hμ using Submodule.span_induction with
  | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hbal i
  | zero => simp
  | add _ _ _ _ hu hv => simp [Finset.sum_add_distrib, hu, hv]
  | smul _ _ _ hu => simp [← Finset.mul_sum, hu]

/-- When `A` is row-balanced, `rowSpace A ≤ annBal x` holds if and only if `IsSolution A x`. -/
theorem rowSpace_le_annBal_iff_isSolution {F : Type*} [CommRing F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) {x : Fin k → (Fin n → F)} :
    rowSpace A ≤ annBal x ↔ IsSolution A x := by
  rw [rowSpace_def, Submodule.span_le]
  exact ⟨fun h i ↦ (mem_annBal_iff.mp (h ⟨i, rfl⟩)).1,
    fun hx _ ⟨i, hi⟩ ↦ hi ▸ mem_annBal_iff.mpr ⟨hx i, hbal i⟩⟩

/-- A tuple `x : Fin k → (Fin n → F)` is a generic solution to `A` if it solves `A` and its
balanced annihilator equals `rowSpace A`. -/
def IsGenericSolution {F : Type*} [CommRing F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) : Prop :=
  IsSolution A x ∧ annBal x = rowSpace A

/-- Definitional unfolding of `IsGenericSolution`. -/
theorem isGenericSolution_def {F : Type*} [CommRing F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) :
    IsGenericSolution A x = (IsSolution A x ∧ annBal x = rowSpace A) := rfl

/-- Characterization of `IsGenericSolution`. -/
@[simp, grind =] theorem isGenericSolution_iff {F : Type*} [CommRing F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)} :
    IsGenericSolution A x ↔ IsSolution A x ∧ annBal x = rowSpace A := Iff.rfl

/-- Translation invariance of `IsGenericSolution` for row-balanced systems. -/
theorem IsGenericSolution.add_const {F : Type*} [CommRing F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A)
    {x : Fin k → (Fin n → F)} (hx : IsGenericSolution A x) (v : Fin n → F) :
    IsGenericSolution A (fun j ↦ x j + v) :=
  ⟨hx.1.add_const hbal v, (annBal_add_const x v).trans hx.2⟩

/-- Equivalence form of translation invariance for `IsGenericSolution`. -/
theorem isGenericSolution_add_const_iff {F : Type*} [CommRing F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A)
    (x : Fin k → (Fin n → F)) (v : Fin n → F) :
    IsGenericSolution A (fun j ↦ x j + v) ↔ IsGenericSolution A x :=
  ⟨fun h ↦ by simpa using h.add_const hbal (-v), fun h ↦ h.add_const hbal v⟩

/-- Invariance of `IsGenericSolution` under post-composition by an injective linear map. -/
theorem IsGenericSolution.comp_linearMap_of_injective {F : Type*} [CommRing F] {m k n n' : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {x : Fin k → (Fin n → F)} (hx : IsGenericSolution A x)
    {L : (Fin n → F) →ₗ[F] (Fin n' → F)} (hL : Injective L) :
    IsGenericSolution A (fun j ↦ L (x j)) :=
  ⟨hx.1.comp_linearMap L, (annBal_comp_linearMap_of_injective x hL).trans hx.2⟩

/-- If `rowSpace A` contains no difference of distinct standard basis vectors
`Pi.single j₁ 1 - Pi.single j₂ 1`, then every generic solution to `A` is a shape solution. -/
theorem IsGenericSolution.isShapeSolution {F : Type*} [CommRing F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F}
    (hno : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Pi.single j₁ (1 : F) - Pi.single j₂ 1 ∉ rowSpace A)
    {x : Fin k → (Fin n → F)} (hx : IsGenericSolution A x) :
    IsShapeSolution A x := by
  refine ⟨hx.1, fun j₁ j₂ heq ↦ ?_⟩
  by_contra hne
  apply hno j₁ j₂ hne
  rw [← hx.2, mem_annBal_iff]
  refine ⟨?_, ?_⟩
  · simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, heq]
  · simp [Finset.sum_sub_distrib]

/-- Conversely, if `Pi.single j₁ 1 - Pi.single j₂ 1 ∈ rowSpace A` for some `j₁ ≠ j₂` over a
nontrivial commutative ring, then every solution `x` satisfies `x j₁ = x j₂`, so no shape solution
exists. -/
theorem not_isShapeSolution_of_single_sub_single_mem_rowSpace {F : Type*} [CommRing F]
    {m k n : ℕ} {A : Matrix (Fin m) (Fin k) F} {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂)
    (hmem : Pi.single j₁ (1 : F) - Pi.single j₂ 1 ∈ rowSpace A)
    (x : Fin k → (Fin n → F)) :
    ¬ IsShapeSolution A x := by
  rintro ⟨hsol, hinj⟩
  obtain ⟨c, hc⟩ := mem_rowSpace_iff_exists_vecMul.mp hmem
  have hcomb : ∑ j : Fin k, (Matrix.vecMul c A j) • x j = 0 := by
    have : ∀ j, Matrix.vecMul c A j = ∑ i : Fin m, c i * A i j := fun j ↦ rfl
    simp_rw [this, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.smul_sum, hsol i, smul_zero]
  rw [hc] at hcomb
  have heq : x j₁ - x j₂ = 0 := by
    simpa [sub_smul, Finset.sum_sub_distrib, Pi.single_apply] using hcomb
  exact hne (hinj (sub_eq_zero.mp heq))

/-! ### 3. Subset Solution Predicates, Moderate Systems, and Temperate Systems -/

/-- A `k`-tuple `x : Fin k → α` is contained in `S : Finset α` if `x j ∈ S` for every `j`. -/
def ContainedInTuple {α : Type*} {k : ℕ} (S : Finset α) (x : Fin k → α) : Prop :=
  ∀ j : Fin k, x j ∈ S

/-- Definitional unfolding of `ContainedInTuple`. -/
theorem containedInTuple_def {α : Type*} {k : ℕ} (S : Finset α) (x : Fin k → α) :
    ContainedInTuple S x = ∀ j : Fin k, x j ∈ S := rfl

/-- Coordinatewise characterization of `ContainedInTuple`. -/
@[simp, grind =] theorem containedInTuple_iff {α : Type*} {k : ℕ} {S : Finset α}
    {x : Fin k → α} : ContainedInTuple S x ↔ ∀ j : Fin k, x j ∈ S := Iff.rfl

/-- `S : Finset (Fin n → F)` contains a nontrivial solution to `A`. -/
def HasNontrivialSolutionIn {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) : Prop :=
  ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsNontrivialSolution A x

/-- Definitional unfolding of `HasNontrivialSolutionIn`. -/
theorem hasNontrivialSolutionIn_def {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) :
    HasNontrivialSolutionIn A S =
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsNontrivialSolution A x := rfl

/-- Characterization of `HasNontrivialSolutionIn`. -/
@[simp, grind =] theorem hasNontrivialSolutionIn_iff {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)} :
    HasNontrivialSolutionIn A S ↔
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsNontrivialSolution A x := Iff.rfl

/-- `S : Finset (Fin n → F)` contains a shape solution to `A`. -/
def HasShapeSolutionIn {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) : Prop :=
  ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsShapeSolution A x

/-- Definitional unfolding of `HasShapeSolutionIn`. -/
theorem hasShapeSolutionIn_def {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) :
    HasShapeSolutionIn A S =
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsShapeSolution A x := rfl

/-- Characterization of `HasShapeSolutionIn`. -/
@[simp, grind =] theorem hasShapeSolutionIn_iff {F : Type*} [Semiring F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)} :
    HasShapeSolutionIn A S ↔
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsShapeSolution A x := Iff.rfl

/-- `S : Finset (Fin n → F)` contains a generic solution to `A`. -/
def HasGenericSolutionIn {F : Type*} [CommRing F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) : Prop :=
  ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsGenericSolution A x

/-- Definitional unfolding of `HasGenericSolutionIn`. -/
theorem hasGenericSolutionIn_def {F : Type*} [CommRing F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) :
    HasGenericSolutionIn A S =
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsGenericSolution A x := rfl

/-- Characterization of `HasGenericSolutionIn`. -/
@[simp, grind =] theorem hasGenericSolutionIn_iff {F : Type*} [CommRing F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)} :
    HasGenericSolutionIn A S ↔
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsGenericSolution A x := Iff.rfl

/-- The finite set of all solution tuples `x ∈ S^k` satisfying `IsSolution A x`. -/
noncomputable def solutionsFinset {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) : Finset (Fin k → (Fin n → F)) :=
  @Finset.filter (Fin k → (Fin n → F)) (IsSolution A) (Classical.decPred _)
    (Fintype.piFinset fun _ : Fin k ↦ S)

/-- Definitional unfolding of `solutionsFinset`. -/
theorem solutionsFinset_def {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) :
    solutionsFinset A S = @Finset.filter (Fin k → (Fin n → F)) (IsSolution A) (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin k ↦ S) := rfl

/-- Membership characterization for `solutionsFinset A S`. -/
@[simp, grind =] theorem mem_solutionsFinset_iff {F : Type*} [Semiring F]
    {m k n : ℕ} {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)}
    {x : Fin k → (Fin n → F)} :
    x ∈ solutionsFinset A S ↔ ContainedInTuple S x ∧ IsSolution A x := by
  classical simp [solutionsFinset, Fintype.mem_piFinset, ContainedInTuple]

/-- A system with coefficient matrix `A` over a finite field `F` is moderate if there exist
`δ > 0`, `C > 0`, and `n₀ : ℕ` such that for all `n ≥ n₀`, every subset `S ⊆ F^n` without a
shape solution to `A` satisfies `|S| ≤ C · |F|^{(1 - δ) n}`. -/
def IsModerate {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
    ¬ HasShapeSolutionIn A S →
      (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ))

/-- Definitional unfolding of `IsModerate`. -/
theorem isModerate_def {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) :
    IsModerate A =
      (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
        ¬ HasShapeSolutionIn A S →
          (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ))) := rfl

/-- A system with coefficient matrix `A` over a finite field `F` is temperate if there exist
`δ > 0`, `C > 0`, and `n₀ : ℕ` such that for all `n ≥ n₀`, every subset `S ⊆ F^n` without a
generic solution to `A` satisfies `|S| ≤ C · |F|^{(1 - δ) n}`. -/
def IsTemperate {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
    ¬ HasGenericSolutionIn A S →
      (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ))

/-- Definitional unfolding of `IsTemperate`. -/
theorem isTemperate_def {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) :
    IsTemperate A =
      (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
        ¬ HasGenericSolutionIn A S →
          (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ))) := rfl

private lemma eliminate_threshold_bound {F : Type*} [Field F] [Fintype F]
    {P : ∀ n : ℕ, Finset (Fin n → F) → Prop} :
    (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
      ¬ P n S → (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ))) ↔
    (∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ S : Finset (Fin n → F),
      ¬ P n S → (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ))) := by
  constructor
  · rintro ⟨δ₀, hδ₀, C₀, hC₀, n₀, hbound⟩
    let δ : ℝ := min δ₀ 1
    have hq_ge_one : (1 : ℝ) ≤ (Fintype.card F : ℝ) :=
      Nat.one_le_cast.mpr Fintype.card_pos
    let C : ℝ := max C₀ ((Fintype.card F : ℝ) ^ n₀)
    have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
    refine ⟨δ, ⟨lt_min hδ₀ zero_lt_one, min_le_right δ₀ 1⟩, C, hC_pos, fun n S hS ↦ ?_⟩
    rcases le_or_gt n₀ n with hn | hn
    · have hexp : (1 - δ₀) * (n : ℝ) ≤ (1 - δ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ₀ 1) 1) (Nat.cast_nonneg n)
      have hrpow :
          (Fintype.card F : ℝ) ^ ((1 - δ₀) * (n : ℝ)) ≤
            (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge_one hexp
      exact (hbound n hn S hS).trans
        (mul_le_mul (le_max_left _ _) hrpow (Real.rpow_nonneg (zero_le_one.trans hq_ge_one) _)
          hC_pos.le)
    · have hScard_nat : S.card ≤ Fintype.card F ^ n₀ := by
        calc S.card ≤ Fintype.card (Fin n → F) := S.card_le_univ
          _ = Fintype.card F ^ n := by simp
          _ ≤ Fintype.card F ^ n₀ := Nat.pow_le_pow_right Fintype.card_pos hn.le
      have hScard : (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ n₀ := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.mpr hScard_nat
      have hone_le : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
        Real.one_le_rpow hq_ge_one
          (mul_nonneg (sub_nonneg.mpr (min_le_right δ₀ 1)) (Nat.cast_nonneg n))
      calc (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ n₀ := hScard
        _ ≤ C := le_max_right _ _
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hone_le hC_pos.le
  · rintro ⟨δ, hδ, C, hC, hall⟩
    exact ⟨δ, hδ.1, C, hC, 0, fun n _ S hS ↦ hall n S hS⟩

/-- Equivalence of `IsModerate A` with a uniform bound valid for all `n : ℕ` and `δ ∈ (0, 1]`. -/
theorem isModerate_iff_forall_nat {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} :
    IsModerate A ↔
      ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ S : Finset (Fin n → F),
        ¬ HasShapeSolutionIn A S →
          (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
  eliminate_threshold_bound

/-- Equivalence of `IsTemperate A` with a uniform bound valid for all `n : ℕ` and `δ ∈ (0, 1]`. -/
theorem isTemperate_iff_forall_nat {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} :
    IsTemperate A ↔
      ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ S : Finset (Fin n → F),
        ¬ HasGenericSolutionIn A S →
          (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
  eliminate_threshold_bound

/-- Every temperate system that implies no two-variable equality `x j₁ - x j₂ = 0` is moderate. -/
theorem IsTemperate.isModerate {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F}
    (hno : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Pi.single j₁ (1 : F) - Pi.single j₂ 1 ∉ rowSpace A)
    (htemp : IsTemperate A) :
    IsModerate A := by
  obtain ⟨δ, hδ, C, hC, n₀, hbound⟩ := htemp
  refine ⟨δ, hδ, C, hC, n₀, fun n hn S hS ↦ hbound n hn S fun ⟨x, hxS, hxg⟩ ↦ ?_⟩
  exact hS ⟨x, hxS, hxg.isShapeSolution hno⟩

/-- Block matrix augmenting `B : Matrix (Fin m) (Fin (k + 1)) F` by a leading variable-equality row
`[1, -1, 0, …, 0]` above `[0 | B]`. -/
def blockElimMatrix {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) : Matrix (Fin (m + 1)) (Fin (k + 2)) F :=
  Matrix.of (Fin.cases (Fin.cases (1 : F) (Fin.cases (-1 : F) (fun _ ↦ 0)))
    (fun i ↦ Fin.cases 0 (B i)))

/-- Definitional unfolding of `blockElimMatrix`. -/
theorem blockElimMatrix_def {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) :
    blockElimMatrix B =
      Matrix.of (Fin.cases (Fin.cases (1 : F) (Fin.cases (-1 : F) (fun _ ↦ 0)))
        (fun i ↦ Fin.cases 0 (B i))) := rfl

/-- Top-left entry `(0, 0)` of `blockElimMatrix B`. -/
@[simp] theorem blockElimMatrix_zero_zero {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) : blockElimMatrix B 0 0 = 1 := rfl

/-- Entry `(0, 1)` of `blockElimMatrix B`. -/
@[simp] theorem blockElimMatrix_zero_one {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) : blockElimMatrix B 0 1 = -1 := rfl

/-- Top-row entry `(0, j.succ.succ)` of `blockElimMatrix B`. -/
@[simp] theorem blockElimMatrix_zero_succ_succ {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) (j : Fin k) : blockElimMatrix B 0 j.succ.succ = 0 := rfl

/-- First-column entry `(i.succ, 0)` of `blockElimMatrix B`. -/
@[simp] theorem blockElimMatrix_succ_zero {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) (i : Fin m) : blockElimMatrix B i.succ 0 = 0 := rfl

/-- Second-column entry `(i.succ, 1)` of `blockElimMatrix B`. -/
@[simp] theorem blockElimMatrix_succ_one {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) (i : Fin m) : blockElimMatrix B i.succ 1 = B i 0 := rfl

/-- Subblock entry `(i.succ, j.succ)` of `blockElimMatrix B`. -/
@[simp] theorem blockElimMatrix_succ_succ {F : Type*} [Zero F] [One F] [Neg F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) (i : Fin m) (j : Fin (k + 1)) :
    blockElimMatrix B i.succ j.succ = B i j := rfl

/-- `blockElimMatrix B` is row-balanced if and only if `B` is row-balanced. -/
theorem isRowBalanced_blockElimMatrix_iff {F : Type*} [AddCommGroup F] [One F] {m k : ℕ}
    {B : Matrix (Fin m) (Fin (k + 1)) F} :
    IsRowBalanced (blockElimMatrix B) ↔ IsRowBalanced B := by
  rw [isRowBalanced_iff, isRowBalanced_iff, Fin.forall_fin_succ]
  have h0 : ∑ j : Fin (k + 2), blockElimMatrix B 0 j = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp
  rw [and_iff_right h0]
  exact forall_congr' fun i ↦ by rw [Fin.sum_univ_succ, blockElimMatrix_succ_zero, zero_add]; rfl

private def contractCoeff {F : Type*} [AddCommGroup F] {k : ℕ} (μ : Fin (k + 2) → F) :
    Fin (k + 1) → F :=
  Fin.cases (μ 0 + μ 1) (fun j : Fin k ↦ μ j.succ.succ)

private lemma mem_rowSpace_blockElimMatrix_iff {F : Type*} [CommRing F] {m k : ℕ}
    {B : Matrix (Fin m) (Fin (k + 1)) F} {μ : Fin (k + 2) → F} :
    μ ∈ rowSpace (blockElimMatrix B) ↔ contractCoeff μ ∈ rowSpace B := by
  simp only [mem_rowSpace_iff_exists_vecMul]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ c i.succ, funext fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, blockElimMatrix_zero_zero,
        blockElimMatrix_succ_zero, mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h0
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, blockElimMatrix_zero_one,
        blockElimMatrix_succ_one] at h1
      change ∑ i : Fin m, c i.succ * B i 0 = μ 0 + μ 1
      rw [← h0]
      linear_combination h1
    · have hj := congr_fun hc j'.succ.succ
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, contractCoeff] using hj
  · rintro ⟨c, hc⟩
    refine ⟨Fin.cases (μ 0) c, funext fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun j₁ ↦ Fin.cases ?_ (fun j' ↦ ?_) j₁) j
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    · have h0 := congr_fun hc 0
      simp only [Matrix.vecMul, dotProduct, contractCoeff, Fin.cases_zero] at h0
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
        Fin.succ_zero_eq_one, blockElimMatrix_zero_one, blockElimMatrix_succ_one]
      linear_combination h0
    · have hj := congr_fun hc j'.succ
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, contractCoeff] using hj

private lemma mem_annBal_dupFirst_iff {F : Type*} [CommRing F] {k n : ℕ}
    {y : Fin (k + 1) → (Fin n → F)} {μ : Fin (k + 2) → F} :
    μ ∈ annBal (Fin.cases (y 0) y : Fin (k + 2) → (Fin n → F)) ↔
      contractCoeff μ ∈ annBal y := by
  simp only [mem_annBal_iff]
  have h1 : (Fin.cases (y 0) y : Fin (k + 2) → (Fin n → F)) 1 = y 0 := rfl
  have hvec : (∑ j : Fin (k + 2), μ j • (Fin.cases (y 0) y : Fin (k + 2) → _) j) =
      ∑ j : Fin (k + 1), contractCoeff μ j • y j := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [contractCoeff, h1, add_smul, add_assoc]
  have hsum : (∑ j : Fin (k + 2), μ j) = ∑ j : Fin (k + 1), contractCoeff μ j := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [contractCoeff, add_assoc]
  rw [hvec, hsum]

/-- `S` contains a generic solution to `blockElimMatrix B` if and only if `S` contains a generic
solution to `B`. -/
theorem hasGenericSolutionIn_blockElimMatrix_iff {F : Type*} [CommRing F] {m k n : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) (S : Finset (Fin n → F)) :
    HasGenericSolutionIn (blockElimMatrix B) S ↔ HasGenericSolutionIn B S := by
  constructor
  · rintro ⟨x, hxS, hsol, hann⟩
    let y : Fin (k + 1) → (Fin n → F) := fun j ↦ x j.succ
    have hx01 : x 0 = y 0 := by
      have h0 := hsol 0
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
      simp only [blockElimMatrix_zero_zero, one_smul, Fin.succ_zero_eq_one,
        blockElimMatrix_zero_one, neg_one_smul, blockElimMatrix_zero_succ_succ, zero_smul,
        Finset.sum_const_zero, add_zero] at h0
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg, y] using h0)
    have hxeq : x = Fin.cases (y 0) y :=
      funext (Fin.cases hx01 (fun _ ↦ rfl))
    refine ⟨y, fun j ↦ hxS j.succ, fun i ↦ ?_, ?_⟩
    · have hi := hsol i.succ
      rw [Fin.sum_univ_succ, blockElimMatrix_succ_zero, zero_smul, zero_add] at hi
      exact hi
    · ext ν
      have hν0 : (Fin.cases (0 : F) ν : Fin (k + 2) → F) 1 = ν 0 := rfl
      have hν : contractCoeff (Fin.cases (0 : F) ν) = ν :=
        funext (Fin.cases (by simp [contractCoeff, hν0]) (fun _ ↦ rfl))
      rw [← hν, ← mem_annBal_dupFirst_iff, ← hxeq, hann, mem_rowSpace_blockElimMatrix_iff]
  · rintro ⟨y, hyS, hsol, hann⟩
    let x : Fin (k + 2) → (Fin n → F) := Fin.cases (y 0) y
    have hx1 : x 1 = y 0 := rfl
    refine ⟨x, fun j ↦ Fin.cases (hyS 0) hyS j, ?_, ?_⟩
    · refine Fin.forall_fin_succ.mpr ⟨?_, fun i ↦ ?_⟩
      · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp [x, hx1]
      · rw [Fin.sum_univ_succ]
        simpa [x] using hsol i
    · ext μ
      rw [mem_annBal_dupFirst_iff, hann, mem_rowSpace_blockElimMatrix_iff]

/-- Adding a leading variable-equality row `[1, -1, 0, …, 0]` above `[0 | B]` preserves
temperateness: `IsTemperate (blockElimMatrix B) ↔ IsTemperate B`. -/
theorem isTemperate_blockElimMatrix_iff {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) F) :
    IsTemperate (blockElimMatrix B) ↔ IsTemperate B := by
  simp only [isTemperate_def, hasGenericSolutionIn_blockElimMatrix_iff]

/-! ### 4. Matroid Rank, Column Bases, and Matroid Union Bounds -/

/-- The column rank `colRank A U` of a column subset `U : Finset (Fin k)` in `A`, defined as the
matroid subset rank `(A.colMatroid).rk (U : Set (Fin k))`. -/
noncomputable def colRank {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (U : Finset (Fin k)) : ℕ :=
  A.colMatroid.rk (U : Set (Fin k))

/-- Definitional unfolding of `colRank`. -/
theorem colRank_def {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (U : Finset (Fin k)) :
    colRank A U = A.colMatroid.rk (U : Set (Fin k)) := rfl

/-- `colRank A U` equals the matrix rank of the column-restricted submatrix
`A.submatrix id ((↑) : U → Fin k)`. -/
theorem colRank_eq_submatrix_rank {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (U : Finset (Fin k)) :
    colRank A U = (A.submatrix id ((↑) : U → Fin k)).rank := by
  rw [colRank_def, Matrix.colMatroid_rk_eq_finrank,
    (A.submatrix id ((↑) : U → Fin k)).rank_eq_finrank_span_cols]
  have hset : (fun j i ↦ A i j) '' (U : Set (Fin k)) =
      Set.range (A.submatrix id ((↑) : U → Fin k)).col := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    exact ⟨fun ⟨j, hj, hv⟩ ↦ ⟨⟨j, hj⟩, hv⟩, fun ⟨u, hv⟩ ↦ ⟨u.1, u.2, hv⟩⟩
  rw [hset]

/-- The column rank of the empty column set is `0`. -/
@[simp] theorem colRank_empty {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) :
    colRank A ∅ = 0 := by rw [colRank_def, Finset.coe_empty, Matroid.rk_empty]

/-- The column rank of `Finset.univ` equals `A.rank`. -/
@[simp] theorem colRank_univ {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) :
    colRank A Finset.univ = A.rank := by
  rw [colRank_def, Finset.coe_univ, Matrix.colMatroid_rk_eq_finrank,
    A.rank_eq_finrank_span_cols, Set.image_univ]; rfl

/-- Ambient rank of `A.colMatroid` equals `A.rank`. -/
theorem colMatroid_rank_eq_rank {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) :
    A.colMatroid.rank = A.rank := by
  rw [← Matroid.rk_ground, Matrix.colMatroid_ground, ← Finset.coe_univ, ← colRank_def, colRank_univ]

/-- Monotonicity of `colRank A` with respect to finset inclusion. -/
theorem colRank_mono {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F)
    {U V : Finset (Fin k)} (hUV : U ⊆ V) : colRank A U ≤ colRank A V :=
  A.colMatroid.rk_mono (Finset.coe_subset.mpr hUV)

/-- `colRank A U` is at most `U.card`. -/
theorem colRank_le_card {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F)
    (U : Finset (Fin k)) : colRank A U ≤ U.card := by
  simpa [colRank_def] using A.colMatroid.rk_le_ncard U.finite_toSet

/-- `colRank A U` is at most `A.rank`. -/
theorem colRank_le_rank {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F)
    (U : Finset (Fin k)) : colRank A U ≤ A.rank :=
  colRank_univ A ▸ colRank_mono A (Finset.subset_univ U)

/-- Submodularity of `colRank A` on column finsets. -/
theorem colRank_submod {F : Type*} [Field F] {m k : ℕ} (A : Matrix (Fin m) (Fin k) F)
    (U V : Finset (Fin k)) : colRank A (U ∩ V) + colRank A (U ∪ V) ≤ colRank A U + colRank A V := by
  simpa [colRank_def, Finset.coe_inter, Finset.coe_union] using
    A.colMatroid.rk_submod (U : Set (Fin k)) (V : Set (Fin k))

/-- Left multiplication by an invertible matrix preserves `colRank`. -/
theorem colRank_mul_of_isUnit_det {F : Type*} [Field F] {m k : ℕ}
    {P : Matrix (Fin m) (Fin m) F} (hP : IsUnit P.det)
    (A : Matrix (Fin m) (Fin k) F) (U : Finset (Fin k)) : colRank (P * A) U = colRank A U := by
  rw [colRank_def, colRank_def, Matrix.colMatroid_mul_of_isUnit_det hP A]

/-- A column subset `I : Finset (Fin k)` is independent in `A.colMatroid` if and only if
`colRank A I = I.card`. -/
theorem colMatroid_indep_iff_colRank {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (I : Finset (Fin k)) :
    A.colMatroid.Indep (I : Set (Fin k)) ↔ colRank A I = I.card := by
  rw [colRank_def]
  refine ⟨fun hI ↦ by simpa using hI.rk_eq_ncard, fun hrk ↦ ?_⟩
  obtain ⟨J, hJ⟩ := A.colMatroid.exists_isBasis (I : Set (Fin k)) (Set.subset_univ _)
  exact (Set.eq_of_subset_of_ncard_le hJ.subset
    (by rw [← hJ.rk_eq_ncard, hrk, Set.ncard_coe_finset]) I.finite_toSet) ▸ hJ.indep

/-- A column subset `U : Finset (Fin k)` is a column basis of `A` if `U.card = colRank A U` and
`colRank A U = A.rank`. -/
def IsColBasis {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (U : Finset (Fin k)) : Prop :=
  U.card = colRank A U ∧ colRank A U = A.rank

/-- Definitional unfolding of `IsColBasis`. -/
theorem isColBasis_def {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (U : Finset (Fin k)) :
    IsColBasis A U = (U.card = colRank A U ∧ colRank A U = A.rank) := rfl

/-- Characterization of `IsColBasis`. -/
@[simp, grind =] theorem isColBasis_iff {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {U : Finset (Fin k)} :
    IsColBasis A U ↔ U.card = colRank A U ∧ colRank A U = A.rank := Iff.rfl

/-- `IsColBasis A U` holds if and only if `(U : Set (Fin k))` is a base of `A.colMatroid`. -/
theorem isColBasis_iff_isBase_colMatroid {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (U : Finset (Fin k)) :
    IsColBasis A U ↔ A.colMatroid.IsBase (U : Set (Fin k)) := by
  rw [isColBasis_iff]
  constructor
  · rintro ⟨hcard, hrk⟩
    have hind : A.colMatroid.Indep (U : Set (Fin k)) :=
      (colMatroid_indep_iff_colRank A U).mpr hcard.symm
    obtain ⟨B, hB, hUB⟩ := hind.exists_isBase_superset
    have hBeq : (U : Set (Fin k)) = B := Set.eq_of_subset_of_ncard_le hUB
      (by rw [hB.ncard_eq_rank, colMatroid_rank_eq_rank, Set.ncard_coe_finset, hcard, hrk])
      (A.colMatroid.ground_finite.subset hB.subset_ground)
    exact hBeq.symm ▸ hB
  · intro hB
    have hcard : U.card = A.rank := by
      simpa [colMatroid_rank_eq_rank] using hB.ncard_eq_rank
    have hrk : colRank A U = U.card :=
      (colMatroid_indep_iff_colRank A U).mp hB.indep
    exact ⟨hrk.symm, hrk.trans hcard⟩

/-- Every independent column set (`colRank A I = I.card`) extends to a column basis of `A`. -/
theorem exists_isColBasis_superset_of_colRank_eq_card {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) {I : Finset (Fin k)} (hI : colRank A I = I.card) :
    ∃ B : Finset (Fin k), I ⊆ B ∧ IsColBasis A B := by
  have hind : A.colMatroid.Indep (I : Set (Fin k)) :=
    (colMatroid_indep_iff_colRank A I).mpr hI
  obtain ⟨B₀, hB₀, hIB₀⟩ := hind.exists_isBase_superset
  let B : Finset (Fin k) := (A.colMatroid.ground_finite.subset hB₀.subset_ground).toFinset
  have hB_coe : (B : Set (Fin k)) = B₀ := Set.Finite.coe_toFinset _
  refine ⟨B, ?_, (isColBasis_iff_isBase_colMatroid A B).mpr (hB_coe ▸ hB₀)⟩
  rw [← Finset.coe_subset, hB_coe]
  exact hIB₀

/-- Subset-restricted matroid union theorem for matrix columns: for any `E : Finset (Fin k)` and
`t : ℕ` with `t ≤ E.card`, if `E.card - U.card + 2 * colRank A U ≥ t` for every `U ⊆ E`, then
there exist disjoint `I, J ⊆ E` with `colRank A I = I.card`, `colRank A J = J.card`, and
`t ≤ (I ∪ J).card`. -/
theorem exists_colIndep_subset_union_card_eq {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (E : Finset (Fin k)) {t : ℕ}
    (ht : ∀ U : Finset (Fin k), U ⊆ E → t ≤ E.card - U.card + 2 * colRank A U) :
    ∃ I J : Finset (Fin k), I ⊆ E ∧ J ⊆ E ∧ Disjoint I J ∧
      colRank A I = I.card ∧ colRank A J = J.card ∧ t ≤ (I ∪ J).card := by
  let M := A.colMatroid
  let N := M.matroidUnion M
  obtain ⟨S₀, hS₀_sub, hS₀_eq⟩ := Matroid.exists_matroidUnion_rk_eq M M (E : Set (Fin k))
  have hEN : (E : Set (Fin k)) ∩ (M.E ∪ M.E) = (E : Set (Fin k)) := by simp [M]
  rw [hEN] at hS₀_sub hS₀_eq
  let U : Finset (Fin k) := (E.finite_toSet.subset hS₀_sub).toFinset
  have hU_coe : (U : Set (Fin k)) = S₀ := Set.Finite.coe_toFinset _
  have hUE : U ⊆ E := Finset.coe_subset.mp (hU_coe ▸ hS₀_sub)
  have hsdiff_ncard : ((E : Set (Fin k)) \ S₀).ncard = E.card - U.card := by
    rw [← hU_coe, ← Finset.coe_sdiff, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hUE]
  have hrk_ge : t ≤ N.rk (E : Set (Fin k)) := by
    have hbound := ht U hUE
    rw [hS₀_eq, hsdiff_ncard, ← hU_coe, ← colRank_def]
    omega
  obtain ⟨K₀, hK₀⟩ := N.exists_isBasis (E : Set (Fin k)) (by simp [N, M])
  obtain ⟨I₀, J₀, hI₀, hJ₀, hdisj₀, hK₀_eq⟩ :=
    (Matroid.matroidUnion_indep_iff_disjoint M M).mp hK₀.indep
  have hI₀E : I₀ ⊆ (E : Set (Fin k)) := Set.subset_union_left.trans (hK₀_eq ▸ hK₀.subset)
  have hJ₀E : J₀ ⊆ (E : Set (Fin k)) := Set.subset_union_right.trans (hK₀_eq ▸ hK₀.subset)
  let I : Finset (Fin k) := (E.finite_toSet.subset hI₀E).toFinset
  let J : Finset (Fin k) := (E.finite_toSet.subset hJ₀E).toFinset
  have hI_coe : (I : Set (Fin k)) = I₀ := Set.Finite.coe_toFinset _
  have hJ_coe : (J : Set (Fin k)) = J₀ := Set.Finite.coe_toFinset _
  refine ⟨I, J, Finset.coe_subset.mp (hI_coe ▸ hI₀E), Finset.coe_subset.mp (hJ_coe ▸ hJ₀E),
    Finset.disjoint_coe.mp (by rwa [hI_coe, hJ_coe]),
    (colMatroid_indep_iff_colRank A I).mp (hI_coe ▸ hI₀),
    (colMatroid_indep_iff_colRank A J).mp (hJ_coe ▸ hJ₀), ?_⟩
  have hcard_union : (I ∪ J).card = N.rk (E : Set (Fin k)) := by
    rw [hK₀.rk_eq_ncard, hK₀_eq, ← hI_coe, ← hJ_coe, ← Finset.coe_union, Set.ncard_coe_finset]
  omega

/-- Disjoint column-basis packing inside `E : Finset (Fin k)`: if
`2 * A.rank ≤ E.card - U.card + 2 * colRank A U` for every `U ⊆ E`, then `E` contains two
disjoint column bases `B₁, B₂` of `A`. -/
theorem exists_disjoint_isColBasis_subset {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (E : Finset (Fin k))
    (h : ∀ U : Finset (Fin k), U ⊆ E → 2 * A.rank ≤ E.card - U.card + 2 * colRank A U) :
    ∃ B₁ B₂ : Finset (Fin k), B₁ ⊆ E ∧ B₂ ⊆ E ∧ Disjoint B₁ B₂ ∧
      IsColBasis A B₁ ∧ IsColBasis A B₂ := by
  obtain ⟨B₁, B₂, h₁E, h₂E, hdisj, hrk₁, hrk₂, hcard⟩ :=
    exists_colIndep_subset_union_card_eq A E h
  have hle₁ : B₁.card ≤ A.rank := hrk₁ ▸ colRank_le_rank A B₁
  have hle₂ : B₂.card ≤ A.rank := hrk₂ ▸ colRank_le_rank A B₂
  have hunion : (B₁ ∪ B₂).card = B₁.card + B₂.card := Finset.card_union_of_disjoint hdisj
  have hc₁ : B₁.card = A.rank := by omega
  have hc₂ : B₂.card = A.rank := by omega
  exact ⟨B₁, B₂, h₁E, h₂E, hdisj, ⟨hrk₁.symm, hrk₁.trans hc₁⟩, ⟨hrk₂.symm, hrk₂.trans hc₂⟩⟩

/-- Min–max formula for the maximum cardinality of a union of two sets of linearly independent
columns of `A : Matrix (Fin m) (Fin k) F`:
`max_{I, J : r_A(I) = |I|, r_A(J) = |J|} |I ∪ J| = min_{U ⊆ [k]} (k - |U| + 2 r_A(U))`. -/
theorem max_card_union_colIndep_eq_min {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) :
    (((Finset.univ ×ˢ Finset.univ).filter
      fun p : Finset (Fin k) × Finset (Fin k) ↦
        colRank A p.1 = p.1.card ∧ colRank A p.2 = p.2.card).sup'
      ⟨(∅, ∅), by simp⟩ fun p ↦ (p.1 ∪ p.2).card) =
      Finset.univ.inf' ⟨∅, Finset.mem_univ ∅⟩
        fun U : Finset (Fin k) ↦ k - U.card + 2 * colRank A U := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p hp ↦ Finset.le_inf' _ _ fun U _ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hI : A.colMatroid.Indep (p.1 : Set (Fin k)) :=
      (colMatroid_indep_iff_colRank A p.1).mpr hp.1
    have hJ : A.colMatroid.Indep (p.2 : Set (Fin k)) :=
      (colMatroid_indep_iff_colRank A p.2).mpr hp.2
    have hIU : (p.1 ∩ U).card ≤ colRank A U := by
      have hind : A.colMatroid.Indep ((p.1 ∩ U : Finset (Fin k)) : Set (Fin k)) :=
        hI.subset (by simp)
      rw [← (colMatroid_indep_iff_colRank A (p.1 ∩ U)).mp hind]
      exact colRank_mono A Finset.inter_subset_right
    have hJU : (p.2 ∩ U).card ≤ colRank A U := by
      have hind : A.colMatroid.Indep ((p.2 ∩ U : Finset (Fin k)) : Set (Fin k)) :=
        hJ.subset (by simp)
      rw [← (colMatroid_indep_iff_colRank A (p.2 ∩ U)).mp hind]
      exact colRank_mono A Finset.inter_subset_right
    have hunion_inter : ((p.1 ∪ p.2) ∩ U).card ≤ (p.1 ∩ U).card + (p.2 ∩ U).card := by
      rw [Finset.union_inter_distrib_right]
      exact Finset.card_union_le _ _
    have hsdiff_le : ((p.1 ∪ p.2) \ U).card ≤ k - U.card := by
      have hsub : (p.1 ∪ p.2) \ U ⊆ Finset.univ \ U :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
      calc ((p.1 ∪ p.2) \ U).card ≤ (Finset.univ \ U).card := Finset.card_le_card hsub
        _ = k - U.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
            Fintype.card_fin]
    have hsplit : ((p.1 ∪ p.2) ∩ U).card + ((p.1 ∪ p.2) \ U).card = (p.1 ∪ p.2).card :=
      Finset.card_inter_add_card_sdiff (p.1 ∪ p.2) U
    omega
  · let rhs := Finset.univ.inf' ⟨∅, Finset.mem_univ ∅⟩
      fun U : Finset (Fin k) ↦ k - U.card + 2 * colRank A U
    have hbound : ∀ U : Finset (Fin k), U ⊆ Finset.univ →
        rhs ≤ (Finset.univ : Finset (Fin k)).card - U.card + 2 * colRank A U := by
      intro U _
      simpa [rhs] using Finset.inf'_le (f := fun U : Finset (Fin k) ↦ k - U.card + 2 * colRank A U)
        (Finset.mem_univ U)
    obtain ⟨I, J, _, _, _, hrkI, hrkJ, hle⟩ :=
      exists_colIndep_subset_union_card_eq A Finset.univ hbound
    have hmem : (I, J) ∈ (Finset.univ ×ˢ Finset.univ).filter
        fun p : Finset (Fin k) × Finset (Fin k) ↦
          colRank A p.1 = p.1.card ∧ colRank A p.2 = p.2.card := by
      simp [hrkI, hrkJ]
    exact hle.trans (Finset.le_sup' (fun p : Finset (Fin k) × Finset (Fin k) ↦ (p.1 ∪ p.2).card)
      hmem)

/-! ### 5. Affine Rank and Generic Solutions -/

/-- The affine rank `affineRankTuple x` of a tuple of vectors `x : ι → (Fin n → F)` over a finite
index type `ι`, defined as the affine column rank of `(Matrix.of x)ᵀ`. -/
noncomputable def affineRankTuple {F ι : Type*} [Field F] [Fintype ι] {n : ℕ}
    (x : ι → (Fin n → F)) : ℕ :=
  ((Matrix.of x)ᵀ).affineColRank

/-- Definitional unfolding of `affineRankTuple`. -/
theorem affineRankTuple_def {F ι : Type*} [Field F] [Fintype ι] {n : ℕ}
    (x : ι → (Fin n → F)) :
    affineRankTuple x = ((Matrix.of x)ᵀ).affineColRank := rfl

/-- `affineRankTuple x` equals the finite-set affine rank `(Finset.univ.image x).affineRank F`. -/
theorem affineRankTuple_eq_affineRank_image {F ι : Type*} [Field F] [Fintype ι] {n : ℕ}
    [DecidableEq (Fin n → F)] (x : ι → (Fin n → F)) :
    affineRankTuple x = (Finset.univ.image x).affineRank F := by
  rw [affineRankTuple_def, Matrix.affineColRank_eq_affineRank_cols]
  rfl

/-- Any nonempty constant tuple `fun _ : Fin k ↦ v` (`1 ≤ k`) has affine rank `1`. -/
@[simp]
theorem affineRankTuple_const {F : Type*} [Field F] {k n : ℕ} (hk : 1 ≤ k) (v : Fin n → F) :
    affineRankTuple (fun _ : Fin k ↦ v) = 1 := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [affineRankTuple_eq_affineRank_image, Finset.image_const hne, Finset.affineRank_singleton]

/-- `affineRankTuple x` is at most the number of vectors `Fintype.card ι`. -/
theorem affineRankTuple_le_card_fintype {F ι : Type*} [Field F] [Fintype ι] {n : ℕ}
    (x : ι → (Fin n → F)) :
    affineRankTuple x ≤ Fintype.card ι := by
  rw [affineRankTuple_def, Matrix.affineColRank_eq_rank_borderOnesRow,
    Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi F)

/-- `affineRankTuple x` for `x : Fin k → (Fin n → F)` is at most `k`. -/
theorem affineRankTuple_le_card {F : Type*} [Field F] {k n : ℕ} (x : Fin k → (Fin n → F)) :
    affineRankTuple x ≤ k := by
  simpa using affineRankTuple_le_card_fintype x

/-- `affineRankTuple x` in `Fin n → F` is at most `n + 1`. -/
theorem affineRankTuple_le_dim_succ {F : Type*} [Field F] {k n : ℕ} (x : Fin k → (Fin n → F)) :
    affineRankTuple x ≤ n + 1 := by
  rw [affineRankTuple_def]
  exact (((Matrix.of x)ᵀ).affineColRank_le_rank_succ).trans
    (Nat.add_le_add_right (by simpa using ((Matrix.of x)ᵀ).rank_le_height) 1)

/-- Translating every entry of `x` by a constant vector `v` leaves `affineRankTuple` unchanged. -/
@[simp]
theorem affineRankTuple_add_const {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) (v : Fin n → F) :
    affineRankTuple (fun j ↦ x j + v) = affineRankTuple x := by
  classical
  rw [affineRankTuple_eq_affineRank_image, affineRankTuple_eq_affineRank_image,
    ← Finset.affineRank_image_add_const (Finset.univ.image x) v, Finset.image_image]
  rfl

/-- Applying a linear map entrywise cannot increase `affineRankTuple`. -/
theorem affineRankTuple_comp_linearMap_le {F : Type*} [Field F] {k n n' : ℕ}
    (x : Fin k → (Fin n → F)) (L : (Fin n → F) →ₗ[F] (Fin n' → F)) :
    affineRankTuple (fun j ↦ L (x j)) ≤ affineRankTuple x := by
  classical
  have himg : Finset.univ.image (fun j ↦ L (x j)) = (Finset.univ.image x).image L := by
    rw [Finset.image_image]; rfl
  rw [affineRankTuple_eq_affineRank_image, affineRankTuple_eq_affineRank_image, himg]
  exact Finset.affineRank_image_le L _

/-- Applying an injective linear map entrywise preserves `affineRankTuple`. -/
theorem affineRankTuple_comp_linearMap_of_injective {F : Type*} [Field F] {k n n' : ℕ}
    (x : Fin k → (Fin n → F)) {L : (Fin n → F) →ₗ[F] (Fin n' → F)} (hL : Injective L) :
    affineRankTuple (fun j ↦ L (x j)) = affineRankTuple x := by
  classical
  have himg : Finset.univ.image (fun j ↦ L (x j)) = (Finset.univ.image x).image L := by
    rw [Finset.image_image]; rfl
  rw [affineRankTuple_eq_affineRank_image, affineRankTuple_eq_affineRank_image, himg,
    Finset.affineRank_image_of_injective hL]

/-- The affine rank `affineRankRestrict x I` of the subtuple of `x : Fin k → (Fin n → F)` indexed
by `I : Finset (Fin k)`. -/
noncomputable def affineRankRestrict {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) (I : Finset (Fin k)) : ℕ :=
  affineRankTuple (fun i : I ↦ x i.1)

/-- Definitional unfolding of `affineRankRestrict`. -/
theorem affineRankRestrict_def {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) (I : Finset (Fin k)) :
    affineRankRestrict x I = affineRankTuple (fun i : I ↦ x i.1) := rfl

/-- `affineRankRestrict x I` equals the finite-set affine rank `(I.image x).affineRank F`. -/
theorem affineRankRestrict_eq_affineRank_image {F : Type*} [Field F] {k n : ℕ}
    [DecidableEq (Fin n → F)] (x : Fin k → (Fin n → F)) (I : Finset (Fin k)) :
    affineRankRestrict x I = (I.image x).affineRank F := by
  rw [affineRankRestrict_def, affineRankTuple_eq_affineRank_image]
  congr 1; ext v; simp

/-- The restricted affine rank on the empty index set is `0`. -/
@[simp] theorem affineRankRestrict_empty {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) : affineRankRestrict x ∅ = 0 := by
  classical
  rw [affineRankRestrict_eq_affineRank_image, Finset.image_empty, Finset.affineRank_empty]

/-- Restricting to `Finset.univ` recovers `affineRankTuple x`. -/
@[simp] theorem affineRankRestrict_univ {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) : affineRankRestrict x Finset.univ = affineRankTuple x := by
  classical
  rw [affineRankRestrict_eq_affineRank_image, affineRankTuple_eq_affineRank_image]

/-- Monotonicity of `affineRankRestrict x` with respect to index inclusion. -/
theorem affineRankRestrict_mono {F : Type*} [Field F] {k n : ℕ} (x : Fin k → (Fin n → F))
    {I J : Finset (Fin k)} (hIJ : I ⊆ J) :
    affineRankRestrict x I ≤ affineRankRestrict x J := by
  classical
  rw [affineRankRestrict_eq_affineRank_image, affineRankRestrict_eq_affineRank_image]
  exact Finset.affineRank_mono (Finset.image_subset_image hIJ)

/-- `affineRankRestrict x I` never exceeds `affineRankTuple x`. -/
theorem affineRankRestrict_le_affineRankTuple {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) (I : Finset (Fin k)) :
    affineRankRestrict x I ≤ affineRankTuple x :=
  affineRankRestrict_univ x ▸ affineRankRestrict_mono x (Finset.subset_univ I)

/-- `affineRankRestrict x I` is at most `I.card`. -/
theorem affineRankRestrict_le_card {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) (I : Finset (Fin k)) :
    affineRankRestrict x I ≤ I.card := by
  simpa [affineRankRestrict_def] using affineRankTuple_le_card_fintype (fun i : I ↦ x i.1)

/-- The finite set of all solutions `x ∈ S^k` to `A` satisfying `r ≤ affineRankTuple x`. -/
noncomputable def solutionsRankGeFinset {F : Type*} [Field F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) (r : ℕ) :
    Finset (Fin k → (Fin n → F)) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k ↦ S).filter
    fun x ↦ IsSolution A x ∧ r ≤ affineRankTuple x

/-- Membership characterization for `solutionsRankGeFinset A S r`. -/
@[simp, grind =]
theorem mem_solutionsRankGeFinset_iff {F : Type*} [Field F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)} {r : ℕ}
    {x : Fin k → (Fin n → F)} :
    x ∈ solutionsRankGeFinset A S r ↔
      ContainedInTuple S x ∧ IsSolution A x ∧ r ≤ affineRankTuple x := by
  classical
  simp [solutionsRankGeFinset, Fintype.mem_piFinset, ContainedInTuple]

/-- Affine rank–nullity identity: for any tuple `x : Fin k → (Fin n → F)` over a field `F`,
`affineRankTuple x + Module.finrank F (annBal x) = k`. -/
theorem affineRankTuple_add_finrank_annBal {F : Type*} [Field F] {k n : ℕ}
    (x : Fin k → (Fin n → F)) :
    affineRankTuple x + Module.finrank F (annBal x) = k := by
  let M : Matrix (Option (Fin n)) (Fin k) F := ((Matrix.of x)ᵀ).borderOnesRow
  have hker : LinearMap.ker M.mulVecLin = annBal x := by
    ext μ
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Option.forall, mem_annBal_iff]
    refine ⟨fun ⟨hnone, hsome⟩ ↦ ⟨funext fun c ↦ ?_, ?_⟩,
      fun ⟨hvec, hsum⟩ ↦ ⟨?_, fun c ↦ ?_⟩⟩
    · simpa [M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hsome c
    · simpa [M, Matrix.mulVec, dotProduct] using hnone
    · simpa [M, Matrix.mulVec, dotProduct] using hsum
    · simpa [M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using congr_fun hvec c
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun, hker] at hrn
  change M.rank + Module.finrank F (annBal x) = k at hrn
  rwa [affineRankTuple_def, Matrix.affineColRank_eq_rank_borderOnesRow]

/-- Upper bound on the affine rank of any solution to a full-row-rank row-balanced system:
if `IsRowBalanced A`, `A.rank = m`, and `IsSolution A x`, then `affineRankTuple x ≤ k - m`. -/
theorem affineRankTuple_le_sub_of_isSolution {F : Type*} [Field F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hrank : A.rank = m)
    {x : Fin k → (Fin n → F)} (hsol : IsSolution A x) :
    affineRankTuple x ≤ k - m := by
  have hdim : m ≤ Module.finrank F (annBal x) := by
    have := Submodule.finrank_mono ((rowSpace_le_annBal_iff_isSolution hbal).mpr hsol)
    rwa [finrank_rowSpace_eq_rank, hrank] at this
  have hrn := affineRankTuple_add_finrank_annBal x
  omega

/-- Equality characterization of generic solutions via affine rank: for a full-row-rank
row-balanced matrix `A` and solution `x`, `affineRankTuple x = k - m` holds if and only if
`IsGenericSolution A x`. -/
theorem affineRankTuple_eq_sub_iff_isGenericSolution {F : Type*} [Field F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hrank : A.rank = m)
    {x : Fin k → (Fin n → F)} (hsol : IsSolution A x) :
    affineRankTuple x = k - m ↔ IsGenericSolution A x := by
  have hle : rowSpace A ≤ annBal x := (rowSpace_le_annBal_iff_isSolution hbal).mpr hsol
  have hrn := affineRankTuple_add_finrank_annBal x
  have hrow_dim : Module.finrank F (rowSpace A) = m := (finrank_rowSpace_eq_rank A).trans hrank
  have hmk : m ≤ k := hrank ▸ A.rank_le_width
  refine ⟨fun heq ↦ ?_, fun ⟨_, hann⟩ ↦ ?_⟩
  · have hann_dim : Module.finrank F (annBal x) = m := by omega
    exact ⟨hsol, (Submodule.eq_of_le_of_finrank_eq hle (hrow_dim.trans hann_dim.symm)).symm⟩
  · rw [hann, hrow_dim] at hrn; omega

/-- Every row-balanced `m × k` matrix of rank `m` over a field `F` admits a generic solution in
`F^{k - m - 1}`. -/
theorem exists_isGenericSolution_lowDim {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (hbal : IsRowBalanced A) (hrank : A.rank = m) :
    ∃ x : Fin k → (Fin (k - m - 1) → F), IsGenericSolution A x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hm0 : m = 0 := by have := A.rank_le_width; omega
    subst hm0
    refine ⟨fun j ↦ j.elim0, fun i ↦ i.elim0, ?_⟩
    ext μ
    exact ⟨fun _ ↦ (funext fun j ↦ j.elim0 : μ = 0) ▸ (rowSpace A).zero_mem,
      fun _ ↦ ⟨funext fun c ↦ c.elim0, by simp⟩⟩
  · have hmk1 : m + 1 ≤ k := rank_add_one_le_of_isRowBalanced hk_pos hbal hrank
    obtain ⟨U, -, hU_basis⟩ := exists_isColBasis_superset_of_colRank_eq_card A (I := ∅) (by simp)
    have hU_card : U.card = m := hU_basis.1.trans (hU_basis.2.trans hrank)
    let d := k - m - 1
    have hUc_card : (Finset.univ \ U).card = d + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hU_card]
      omega
    obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card (Fin (d + 1)) =
      Fintype.card ↥(Finset.univ \ U) by rw [Fintype.card_fin, Fintype.card_coe, hUc_card])
    let zUc : Fin (d + 1) → (Fin d → F) := Fin.cases 0 (fun r : Fin d ↦ Pi.single r (1 : F))
    let P : Matrix (Fin m) U F := A.submatrix id ((↑) : U → Fin k)
    let eU : U ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU_card])
    let Psq : Matrix (Fin m) (Fin m) F := P.submatrix id eU.symm
    have hPsq_unit : IsUnit Psq.det := Ne.isUnit <|
      (Matrix.colMatroid_isBase_iff_det_ne_zero A eU.symm).mp
        ((isColBasis_iff_isBase_colMatroid A U).mp hU_basis)
    let rhs : Fin d → (Fin m → F) := fun c i ↦
      - ∑ j : ↥(Finset.univ \ U), A i j.1 * zUc (e.symm j) c
    let yU : U → (Fin d → F) := fun u c ↦ (Psq⁻¹ *ᵥ rhs c) (eU u)
    classical
    let x : Fin k → (Fin d → F) := fun j ↦
      if hj : j ∈ U then yU ⟨j, hj⟩
      else zUc (e.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    have hsol : IsSolution A x := fun i ↦ funext fun c ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Finset.sum_sdiff (Finset.subset_univ U)]
      have hsumU : (∑ j ∈ U, A i j * x j c) = (Psq *ᵥ (Psq⁻¹ *ᵥ rhs c)) i := by
        rw [← Finset.sum_coe_sort U]
        have h1 : (∑ u : U, A i u.1 * x u.1 c) = ∑ u : U, P i u * yU u c :=
          Finset.sum_congr rfl fun u _ ↦ by simp [x, u.2, P]
        rw [h1, ← eU.symm.sum_comp]
        simp [Matrix.mulVec, dotProduct, Psq, yU]
      have hsumUc : (∑ j ∈ Finset.univ \ U, A i j * x j c) = - rhs c i := by
        rw [← Finset.sum_coe_sort (Finset.univ \ U)]
        simp only [rhs, neg_neg]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [x, (Finset.mem_sdiff.mp j.2).2]
      rw [hsumU, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Psq hPsq_unit, Matrix.one_mulVec,
        hsumUc, neg_add_cancel]
    have hli_zUc : LinearIndependent F (fun t : Fin (d + 1) ↦ (zUc t, (1 : F))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hfst : ∑ t : Fin (d + 1), g t • zUc t = 0 := by
        simpa [Prod.fst_sum] using congr_arg Prod.fst hg
      have hsnd : ∑ t : Fin (d + 1), g t = 0 := by
        simpa [Prod.snd_sum] using congr_arg Prod.snd hg
      have hg_succ : ∀ r : Fin d, g r.succ = 0 := fun r ↦ by
        have hr := congr_fun hfst r
        rw [Fin.sum_univ_succ] at hr
        simpa [zUc, Pi.single_apply] using hr
      exact Fin.cases (by rw [Fin.sum_univ_succ] at hsnd; simpa [hg_succ] using hsnd) hg_succ
    have harank_ge : d + 1 ≤ affineRankTuple x := by
      have hli_sub : LinearIndependent F (fun j : ↥(Finset.univ \ U) ↦ (x j.1, (1 : F))) := by
        have hcomp : (fun j : ↥(Finset.univ \ U) ↦ (x j.1, (1 : F))) ∘ e =
            fun t : Fin (d + 1) ↦ (zUc t, (1 : F)) := funext fun t ↦ by
          simp [x, (Finset.mem_sdiff.mp (e t).2).2]
        exact (linearIndependent_equiv e).mp (hcomp ▸ hli_zUc)
      have hspan_le :
          Submodule.span F (Set.range fun j : ↥(Finset.univ \ U) ↦ (x j.1, (1 : F))) ≤
            Submodule.span F ((fun v : Fin d → F ↦ (v, (1 : F))) ''
              ((Finset.univ.image x : Finset (Fin d → F)) : Set (Fin d → F))) :=
        Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Submodule.subset_span
          ⟨x j.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ j.1)), rfl⟩
      rw [affineRankTuple_eq_affineRank_image, Finset.affineRank_def]
      calc d + 1 = Fintype.card ↥(Finset.univ \ U) := by rw [Fintype.card_coe, hUc_card]
        _ ≤ _ := (linearIndependent_iff_card_eq_finrank_span.mp hli_sub) ▸
          Submodule.finrank_mono hspan_le
    have harank_le := affineRankTuple_le_sub_of_isSolution hbal hrank hsol
    exact ⟨x, (affineRankTuple_eq_sub_iff_isGenericSolution hbal hrank hsol).mp (by omega)⟩

private lemma affineRankTuple_fin_equiv {F ι : Type*} [Field F] [Fintype ι] {k n : ℕ}
    (e : Fin k ≃ ι) (y : ι → (Fin n → F)) :
    affineRankTuple (y ∘ e) = affineRankTuple y := by
  classical
  rw [affineRankTuple_eq_affineRank_image, affineRankTuple_eq_affineRank_image]
  congr 1; ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

/-- Column-basis characterization via complementary restricted affine rank: for a row-balanced
`m × k` matrix `A` of rank `m`, a solution `x` with `affineRankTuple x = k - m`, and a column set
`U` with `U.card = m`, `IsColBasis A U` holds if and only if
`affineRankRestrict x (Finset.univ \ U) = k - m`. -/
theorem isColBasis_iff_affineRankRestrict_compl {F : Type*} [Field F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (hbal : IsRowBalanced A) (hrank : A.rank = m)
    {x : Fin k → (Fin n → F)} (hsol : IsSolution A x) (hx : affineRankTuple x = k - m)
    {U : Finset (Fin k)} (hU : U.card = m) :
    IsColBasis A U ↔ affineRankRestrict x (Finset.univ \ U) = k - m := by
  have hgen : IsGenericSolution A x :=
    (affineRankTuple_eq_sub_iff_isGenericSolution hbal hrank hsol).mp hx
  have hUc_card : (Finset.univ \ U).card = k - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hU]
  let e : Fin (k - m) ≃ ↥(Finset.univ \ U) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUc_card])).symm
  let y : Fin (k - m) → (Fin n → F) := fun t ↦ x (e t).1
  have harank_eq : affineRankRestrict x (Finset.univ \ U) = affineRankTuple y := by
    rw [affineRankRestrict_def, ← affineRankTuple_fin_equiv e (fun i : ↥(Finset.univ \ U) ↦ x i.1)]
    rfl
  let extMap : (Fin (k - m) → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun ν j ↦
        if hj : j ∈ U then 0
        else ν (e.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      map_add' := fun ν₁ ν₂ ↦ funext fun j ↦ by
        change (if hj : j ∈ U then 0 else (ν₁ + ν₂) _) = (if hj : j ∈ U then 0 else ν₁ _) +
          (if hj : j ∈ U then 0 else ν₂ _)
        split_ifs <;> simp
      map_smul' := fun c ν ↦ funext fun j ↦ by
        change (if hj : j ∈ U then 0 else (c • ν) _) = c • (if hj : j ∈ U then 0 else ν _)
        split_ifs <;> simp }
  have hext_inj : Injective extMap := fun ν₁ ν₂ h12 ↦ funext fun t ↦ by
    have ht := congr_fun h12 (e t).1
    simpa [extMap, (Finset.mem_sdiff.mp (e t).2).2] using ht
  have hext_ann : ∀ ν : Fin (k - m) → F, ν ∈ annBal y ↔ extMap ν ∈ annBal x := fun ν ↦ by
    simp only [mem_annBal_iff]
    have hsum1 : (∑ j : Fin k, extMap ν j • x j) = ∑ t : Fin (k - m), ν t • y t := by
      rw [← Finset.sum_sdiff (Finset.subset_univ U)]
      have hU0 : (∑ j ∈ U, extMap ν j • x j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [extMap, hj]
      rw [hU0, add_zero, ← Finset.sum_coe_sort (Finset.univ \ U), ← e.sum_comp]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [extMap, (Finset.mem_sdiff.mp (e t).2).2, y]
    have hsum2 : (∑ j : Fin k, extMap ν j) = ∑ t : Fin (k - m), ν t := by
      rw [← Finset.sum_sdiff (Finset.subset_univ U)]
      have hU0 : (∑ j ∈ U, extMap ν j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [extMap, hj]
      rw [hU0, add_zero, ← Finset.sum_coe_sort (Finset.univ \ U), ← e.sum_comp]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [extMap, (Finset.mem_sdiff.mp (e t).2).2]
    rw [hsum1, hsum2]
  let resU : (Fin m → F) →ₗ[F] (U → F) := ((A.submatrix id ((↑) : U → Fin k))ᵀ).mulVecLin
  have hker_resU : ∀ c : Fin m → F,
      c ∈ LinearMap.ker resU ↔ ∀ j ∈ U, Matrix.vecMul c A j = 0 := fun c ↦ by
    rw [LinearMap.mem_ker, funext_iff]
    constructor
    · intro h j hj
      simpa [resU, Matrix.mulVec, dotProduct, Matrix.vecMul, mul_comm] using h ⟨j, hj⟩
    · rintro h ⟨j, hj⟩
      simpa [resU, Matrix.mulVec, dotProduct, Matrix.vecMul, mul_comm] using h j hj
  have hc_inj : ∀ c : Fin m → F, Matrix.vecMul c A = 0 → c = 0 := fun c hc ↦ by
    let φ : (Fin m → F) →ₗ[F] (Fin k → F) := (Aᵀ).mulVecLin
    have hφ_eq : φ c = Matrix.vecMul c A := funext fun j ↦ by
      simp [φ, Matrix.vecMul, dotProduct, mul_comm]
    have hφ_range : Module.finrank F (LinearMap.range φ) = m := by
      change (Aᵀ).rank = m; rw [Matrix.rank_transpose, hrank]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun, hφ_range] at hrn
    have hker0 : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact (Submodule.mem_bot F).mp (hker0 ▸ LinearMap.mem_ker.mpr (hφ_eq.trans hc))
  have hrk_resU : Module.finrank F (LinearMap.range resU) = colRank A U := by
    rw [colRank_eq_submatrix_rank, ← Matrix.rank_transpose]; rfl
  have hrn_resU := LinearMap.finrank_range_add_finrank_ker resU
  rw [Module.finrank_fin_fun, hrk_resU] at hrn_resU
  have hrn_y := affineRankTuple_add_finrank_annBal y
  rw [isColBasis_iff, hU, hrank, harank_eq]
  constructor
  · rintro ⟨hcol_eq, -⟩
    have hker_bot : LinearMap.ker resU = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hann_bot : annBal y = ⊥ := eq_bot_iff.mpr fun ν hν ↦ (Submodule.mem_bot F).mpr <| by
      obtain ⟨c, hc⟩ := mem_rowSpace_iff_exists_vecMul.mp (hgen.2 ▸ (hext_ann ν).mp hν)
      have hc_ker : c ∈ LinearMap.ker resU := (hker_resU c).mpr fun j hj ↦ by
        rw [hc]; simp [extMap, hj]
      have hc0 : c = 0 := (Submodule.mem_bot F).mp (hker_bot ▸ hc_ker)
      exact hext_inj ((by rw [← hc, hc0, Matrix.zero_vecMul] : extMap ν = 0).trans
        (map_zero extMap).symm)
    rw [hann_bot, finrank_bot] at hrn_y; omega
  · intro hy_eq
    have hann_bot : annBal y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hker_bot : LinearMap.ker resU = ⊥ := eq_bot_iff.mpr fun c hc ↦
      (Submodule.mem_bot F).mpr <| by
        let ν : Fin (k - m) → F := fun t ↦ Matrix.vecMul c A (e t).1
        have hext_eq : extMap ν = Matrix.vecMul c A := funext fun j ↦ by
          by_cases hj : j ∈ U
          · simp [extMap, hj, (hker_resU c).mp hc j hj]
          · simp [extMap, hj, ν]
        have hν0 : ν = 0 := (Submodule.mem_bot F).mp <| hann_bot ▸ (hext_ann ν).mpr
          (hgen.2.symm ▸ hext_eq ▸ mem_rowSpace_iff_exists_vecMul.mpr ⟨c, rfl⟩)
        exact hc_inj c (by rw [← hext_eq, hν0, map_zero])
    rw [hker_bot, finrank_bot] at hrn_resU; omega

end Papers.arxiv_2112_12620
