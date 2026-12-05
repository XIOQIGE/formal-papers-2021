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

public import Papers.arxiv_2112_12620.TameMatrices

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Affine Copies of Vector Tuples, Annihilator Bases, and Tameness Reduction

This module formalizes Section 7 of Dion Gijswijt, *Excluding affine configurations over a finite
field* (`arXiv:2112.12620`), under standard Lean axioms. It defines affine copies of `k`-tuples of
vectors and finite subsets containing an affine copy, introduces row-basis matrices of `annBal z`,
proves Lemma 7.2 characterizing affine copies as generic solutions of the associated row-balanced
system, and proves the Corollary C tameness bridge from covering affine-independent unions.

## Main declarations

- `Papers.arxiv_2112_12620.IsAffineCopy`, `Papers.arxiv_2112_12620.IsAffineCopy.refl`,
  `Papers.arxiv_2112_12620.IsAffineCopy.trans`,
  `Papers.arxiv_2112_12620.isAffineCopy_add_const_iff`,
  `Papers.arxiv_2112_12620.HasAffineCopyIn`: affine copies, translation invariance, containment.
- `Papers.arxiv_2112_12620.IsRowBasisOfAnnBal` (`isRowBalanced`, `rank_eq`, `finrank_annBal_eq`,
  `affineRankTuple_eq`, `isGenericSolution_self`),
  `Papers.arxiv_2112_12620.exists_isRowBasisOfAnnBal`: row-basis matrices of `annBal z`.
- `Papers.arxiv_2112_12620.isAffineCopy_iff_isGenericSolution`,
  `Papers.arxiv_2112_12620.hasAffineCopyIn_iff_hasGenericSolutionIn`,
  `Papers.arxiv_2112_12620.exists_exp_bound_of_isRowBasisOfAnnBal_of_isTemperate`: Lemma 7.2,
  subset-containment form, and exponential density transfer from `IsTemperate`.
- `Papers.arxiv_2112_12620.isTame_of_isRowBasisOfAnnBal_of_union_affineIndependent`,
  `Papers.arxiv_2112_12620.isTame_of_isRowBasisOfAnnBal_of_set_union_affineIndependent`:
  tameness of row-basis matrices of `annBal z` from covering unions of affine-independent subsets.

## Source correspondence

- Section 7, Definition 7.1 (lines 1079–1082): `IsAffineCopy`, `isAffineCopy_add_const_iff`,
  `HasAffineCopyIn`.
- Section 7, Annihilator basis setup (lines 1077, 1084, 1108): `IsRowBasisOfAnnBal`,
  `exists_isRowBasisOfAnnBal`.
- Section 7, Lemma 7.2 (lines 1084–1103):
  `isAffineCopy_iff_isGenericSolution`, `hasAffineCopyIn_iff_hasGenericSolutionIn`.
- Section 1, Corollary C (lines 231–235) and Section 7, Corollary C tameness
  bridge (lines 1107–1111): `isTame_of_isRowBasisOfAnnBal_of_union_affineIndependent`,
  `isTame_of_isRowBasisOfAnnBal_of_set_union_affineIndependent`,
  `exists_exp_bound_of_isRowBasisOfAnnBal_of_isTemperate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Affine Copies of Vector Tuples (Definition 7.1) -/

/-- A `k`-tuple `x : Fin k → (Fin n → F)` is an *affine copy* of `z : Fin k → (Fin r → F)` if
there exist an injective `F`-linear map `L : (Fin r → F) →ₗ[F] (Fin n → F)` and a translation
vector `a : Fin n → F` such that `x i = L (z i) + a` for every `i : Fin k` (Definition 7.1). -/
def IsAffineCopy {F : Type*} [Ring F] {k r n : ℕ}
    (z : Fin k → (Fin r → F)) (x : Fin k → (Fin n → F)) : Prop :=
  ∃ (L : (Fin r → F) →ₗ[F] (Fin n → F)) (a : Fin n → F),
    Function.Injective L ∧ ∀ i : Fin k, x i = L (z i) + a

/-- Definitional expansion of `IsAffineCopy`. -/
theorem isAffineCopy_def {F : Type*} [Ring F] {k r n : ℕ}
    (z : Fin k → (Fin r → F)) (x : Fin k → (Fin n → F)) :
    IsAffineCopy z x =
      ∃ (L : (Fin r → F) →ₗ[F] (Fin n → F)) (a : Fin n → F),
        Function.Injective L ∧ ∀ i : Fin k, x i = L (z i) + a := by rfl

/-- Characterization of `IsAffineCopy` via an injective linear map and translation vector. -/
@[simp, grind =] theorem isAffineCopy_iff {F : Type*} [Ring F] {k r n : ℕ}
    {z : Fin k → (Fin r → F)} {x : Fin k → (Fin n → F)} :
    IsAffineCopy z x ↔
      ∃ (L : (Fin r → F) →ₗ[F] (Fin n → F)) (a : Fin n → F),
        Function.Injective L ∧ ∀ i : Fin k, x i = L (z i) + a := by rfl

/-- Every vector tuple `z` is an affine copy of itself. -/
theorem IsAffineCopy.refl {F : Type*} [Ring F] {k r : ℕ} (z : Fin k → (Fin r → F)) :
    IsAffineCopy z z := ⟨LinearMap.id, 0, Function.injective_id, fun i ↦ by simp⟩

/-- Being an affine copy is transitive across ambient dimensions. -/
theorem IsAffineCopy.trans {F : Type*} [Ring F] {k r m n : ℕ}
    {z : Fin k → (Fin r → F)} {y : Fin k → (Fin m → F)} {x : Fin k → (Fin n → F)}
    (hzy : IsAffineCopy z y) (hyx : IsAffineCopy y x) : IsAffineCopy z x := by
  rcases hzy with ⟨L₁, a₁, hL₁, h₁⟩
  rcases hyx with ⟨L₂, a₂, hL₂, h₂⟩
  refine ⟨L₂.comp L₁, L₂ a₁ + a₂, hL₂.comp hL₁, fun i ↦ ?_⟩
  rw [h₂ i, h₁ i, map_add, LinearMap.comp_apply, add_assoc]

/-- Translating `z` by `b` and `x` by `c` preserves `IsAffineCopy`. -/
theorem IsAffineCopy.add_const {F : Type*} [Ring F] {k r n : ℕ}
    {z : Fin k → (Fin r → F)} {x : Fin k → (Fin n → F)}
    (h : IsAffineCopy z x) (b : Fin r → F) (c : Fin n → F) :
    IsAffineCopy (fun i ↦ z i + b) (fun i ↦ x i + c) := by
  rcases h with ⟨L, a, hL, hx⟩
  refine ⟨L, a - L b + c, hL, fun i ↦ ?_⟩
  dsimp only; rw [hx i, map_add]; abel

/-- Any translate of `x` is an affine copy of any translate of `z` if and only if `x` is an affine
copy of `z` (`main.tex`, line 1082). -/
theorem isAffineCopy_add_const_iff {F : Type*} [Ring F] {k r n : ℕ}
    (z : Fin k → (Fin r → F)) (x : Fin k → (Fin n → F)) (b : Fin r → F) (c : Fin n → F) :
    IsAffineCopy (fun i ↦ z i + b) (fun i ↦ x i + c) ↔ IsAffineCopy z x :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-b) (-c),
    fun h ↦ h.add_const b c⟩

/-- An affine copy preserves pairwise distinctness of tuple entries. -/
theorem IsAffineCopy.injective_iff {F : Type*} [Ring F] {k r n : ℕ}
    {z : Fin k → (Fin r → F)} {x : Fin k → (Fin n → F)} (h : IsAffineCopy z x) :
    Function.Injective x ↔ Function.Injective z := by
  rcases h with ⟨L, a, hL, hx⟩
  refine ⟨fun hinj i j hij ↦ hinj ?_, fun hinj i j hij ↦ hinj ?_⟩
  · rw [hx i, hx j, hij]
  · rw [hx i, hx j, add_left_inj] at hij; exact hL hij

/-- Over a field, if `x : Fin k → (Fin n → F)` is an affine copy of `z : Fin k → (Fin r → F)`,
then `r ≤ n`. -/
theorem IsAffineCopy.dim_le {F : Type*} [Field F] {k r n : ℕ}
    {z : Fin k → (Fin r → F)} {x : Fin k → (Fin n → F)} (h : IsAffineCopy z x) : r ≤ n := by
  rcases h with ⟨L, _, hL, _⟩
  simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hL

/-- Over a field, an affine copy has the same tuple affine rank as the source tuple. -/
theorem IsAffineCopy.affineRankTuple_eq {F : Type*} [Field F] {k r n : ℕ}
    {z : Fin k → (Fin r → F)} {x : Fin k → (Fin n → F)} (h : IsAffineCopy z x) :
    affineRankTuple x = affineRankTuple z := by
  rcases h with ⟨L, a, hL, hx⟩
  rw [funext hx, affineRankTuple_add_const, affineRankTuple_comp_linearMap_of_injective z hL]

/-- A finite subset `S ⊆ Fⁿ` contains an affine copy of `z : Fin k → (Fin r → F)` if some tuple
`x : Fin k → (Fin n → F)` with entries in `S` is an affine copy of `z`. -/
def HasAffineCopyIn {F : Type*} [Ring F] {k r n : ℕ}
    (z : Fin k → (Fin r → F)) (S : Finset (Fin n → F)) : Prop :=
  ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsAffineCopy z x

/-- Definitional expansion of `HasAffineCopyIn`. -/
theorem hasAffineCopyIn_def {F : Type*} [Ring F] {k r n : ℕ}
    (z : Fin k → (Fin r → F)) (S : Finset (Fin n → F)) :
    HasAffineCopyIn z S =
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsAffineCopy z x := by rfl

/-- Characterization of `HasAffineCopyIn`. -/
@[simp, grind =] theorem hasAffineCopyIn_iff {F : Type*} [Ring F] {k r n : ℕ}
    {z : Fin k → (Fin r → F)} {S : Finset (Fin n → F)} :
    HasAffineCopyIn z S ↔
      ∃ x : Fin k → (Fin n → F), ContainedInTuple S x ∧ IsAffineCopy z x := by rfl

/-- `HasAffineCopyIn` is monotone with respect to subset inclusion on `S`. -/
theorem HasAffineCopyIn.mono {F : Type*} [Ring F] {k r n : ℕ}
    {z : Fin k → (Fin r → F)} {S T : Finset (Fin n → F)}
    (hST : S ⊆ T) (h : HasAffineCopyIn z S) : HasAffineCopyIn z T := by
  rcases h with ⟨x, hxS, hzx⟩; exact ⟨x, fun i ↦ hST (hxS i), hzx⟩

/-! ### 2. Row-Basis Matrices of `annBal z` -/

/-- The rows `A 0, ..., A (m - 1)` of `A : Matrix (Fin m) (Fin k) F` form an `F`-basis of the
balanced annihilator `annBal z` when `A` has linearly independent rows and `rowSpace A = annBal z`
(`main.tex`, lines 1077, 1084, 1108). -/
def IsRowBasisOfAnnBal {F : Type*} [Field F] {m k r : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (z : Fin k → (Fin r → F)) : Prop :=
  LinearIndependent F A ∧ rowSpace A = annBal z

/-- Definitional expansion of `IsRowBasisOfAnnBal`. -/
theorem isRowBasisOfAnnBal_def {F : Type*} [Field F] {m k r : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (z : Fin k → (Fin r → F)) :
    IsRowBasisOfAnnBal A z = (LinearIndependent F A ∧ rowSpace A = annBal z) := by rfl

/-- Characterization of `IsRowBasisOfAnnBal`. -/
@[simp, grind =] theorem isRowBasisOfAnnBal_iff {F : Type*} [Field F] {m k r : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {z : Fin k → (Fin r → F)} :
    IsRowBasisOfAnnBal A z ↔ LinearIndependent F A ∧ rowSpace A = annBal z := by rfl

/-- Any row-basis matrix of `annBal z` is row-balanced. -/
theorem IsRowBasisOfAnnBal.isRowBalanced {F : Type*} [Field F] {m k r : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {z : Fin k → (Fin r → F)} (hA : IsRowBasisOfAnnBal A z) :
    IsRowBalanced A := by
  rw [isRowBalanced_iff]
  intro i
  have hi : A i ∈ annBal z := hA.2 ▸ (rowSpace_def A ▸ Submodule.subset_span ⟨i, rfl⟩)
  exact (mem_annBal_iff.mp hi).2

/-- A row-basis matrix `A : Matrix (Fin m) (Fin k) F` of `annBal z` has full row rank `m`. -/
theorem IsRowBasisOfAnnBal.rank_eq {F : Type*} [Field F] {m k r : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {z : Fin k → (Fin r → F)} (hA : IsRowBasisOfAnnBal A z) :
    A.rank = m := by
  rw [← finrank_rowSpace_eq_rank, rowSpace_def, ← Set.finrank]
  simpa [Fintype.card_fin] using (linearIndependent_iff_card_eq_finrank_span.mp hA.1).symm

/-- For any row-basis matrix `A : Matrix (Fin m) (Fin k) F` of `annBal z`, `m ≤ k`. -/
theorem IsRowBasisOfAnnBal.le_cols {F : Type*} [Field F] {m k r : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {z : Fin k → (Fin r → F)} (hA : IsRowBasisOfAnnBal A z) :
    m ≤ k := by
  simpa [colRank_univ, hA.rank_eq] using colRank_le_card A Finset.univ

/-- The vector-space dimension of `annBal z` equals the row count `m` of any row-basis matrix `A`
of `annBal z`. -/
theorem IsRowBasisOfAnnBal.finrank_annBal_eq {F : Type*} [Field F] {m k r : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {z : Fin k → (Fin r → F)} (hA : IsRowBasisOfAnnBal A z) :
    Module.finrank F (annBal z) = m := by rw [← hA.2, finrank_rowSpace_eq_rank, hA.rank_eq]

/-- If `A : Matrix (Fin m) (Fin k) F` is a row-basis matrix of `annBal z`, then
`affineRankTuple z = k - m`. -/
theorem IsRowBasisOfAnnBal.affineRankTuple_eq {F : Type*} [Field F] {m k r : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {z : Fin k → (Fin r → F)} (hA : IsRowBasisOfAnnBal A z) :
    affineRankTuple z = k - m := by
  have hsum := affineRankTuple_add_finrank_annBal z
  rw [hA.finrank_annBal_eq] at hsum; omega

/-- Every tuple `z` is a generic solution to `A zᵀ = 0` for any row-basis matrix `A` of
`annBal z` (`main.tex`, lines 1077, 1087). -/
theorem IsRowBasisOfAnnBal.isGenericSolution_self {F : Type*} [Field F] {m k r : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {z : Fin k → (Fin r → F)} (hA : IsRowBasisOfAnnBal A z) :
    IsGenericSolution A z :=
  ⟨(rowSpace_le_annBal_iff_isSolution hA.isRowBalanced).mp hA.2.le, hA.2.symm⟩

/-- Every tuple `z : Fin k → (Fin r → F)` over a field admits a row-basis matrix
`A : Matrix (Fin m) (Fin k) F` of `annBal z`. -/
theorem exists_isRowBasisOfAnnBal {F : Type*} [Field F] {k r : ℕ} (z : Fin k → (Fin r → F)) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin k) F), IsRowBasisOfAnnBal A z := by
  let b := Module.finBasis F (annBal z)
  let A : Matrix (Fin (Module.finrank F (annBal z))) (Fin k) F :=
    Matrix.of fun i j ↦ (b i : Fin k → F) j
  have hA_eq : (A : Fin (Module.finrank F (annBal z)) → Fin k → F) =
      (annBal z).subtype ∘ b := rfl
  have hli : LinearIndependent F A :=
    hA_eq ▸ b.linearIndependent.map' (annBal z).subtype (annBal z).ker_subtype
  have hspan : rowSpace A = annBal z := by
    rw [rowSpace_def, hA_eq, Set.range_comp, ← Submodule.map_span, b.span_eq,
      Submodule.map_subtype_top]
  exact ⟨Module.finrank F (annBal z), A, hli, hspan⟩

/-! ### 3. Equivalence of Affine Copies and Generic Solutions (Lemma 7.2) -/

private def zeroPadLinearMap (F : Type*) [Semiring F] {r n : ℕ} :
    (Fin r → F) →ₗ[F] (Fin n → F) where
  toFun v j := if h : j.1 < r then v ⟨j.1, h⟩ else 0
  map_add' u v := by ext j; by_cases h : j.1 < r <;> simp [h]
  map_smul' c v := by ext j; by_cases h : j.1 < r <;> simp [h]

private lemma zeroPadLinearMap_injective (F : Type*) [Semiring F] {r n : ℕ} (hn : r ≤ n) :
    Function.Injective (zeroPadLinearMap F (r := r) (n := n)) := fun _ _ huv ↦ by
  ext i; simpa [zeroPadLinearMap, i.2] using congrFun huv (Fin.castLE hn i)

private def tupleLinComb {F : Type*} [CommRing F] {k d : ℕ} (y : Fin k → (Fin d → F)) :
    (Fin k → F) →ₗ[F] (Fin d → F) where
  toFun μ := ∑ j : Fin k, μ j • y j
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

private lemma tupleLinComb_single_one {F : Type*} [CommRing F] {k d : ℕ}
    (y : Fin k → (Fin d → F)) (i : Fin k) : tupleLinComb y (Pi.single i 1) = y i := by
  classical
  simp [tupleLinComb, Pi.single_apply]

private lemma ker_tupleLinComb_eq_of_annBal_eq {F : Type*} [CommRing F] {k r n : ℕ}
    {z' : Fin k → (Fin r → F)} {x' : Fin k → (Fin n → F)} (j₀ : Fin k)
    (hz₀ : z' j₀ = 0) (hx₀ : x' j₀ = 0) (hann : annBal z' = annBal x') :
    LinearMap.ker (tupleLinComb z') = LinearMap.ker (tupleLinComb x') := by
  classical
  ext μ
  let μ' : Fin k → F := Function.update μ j₀ (- ∑ i ∈ Finset.univ.erase j₀, μ i)
  have hsum_μ' : ∑ j : Fin k, μ' j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ μ' (Finset.mem_univ j₀)]
    have herase : ∑ i ∈ Finset.univ.erase j₀, μ' i = ∑ i ∈ Finset.univ.erase j₀, μ i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ μ
    rw [show μ' j₀ = - ∑ i ∈ Finset.univ.erase j₀, μ i from Function.update_self j₀ _ μ,
      herase, neg_add_cancel]
  have hker_iff : ∀ {d : ℕ} (y : Fin k → (Fin d → F)), y j₀ = 0 →
      (μ ∈ LinearMap.ker (tupleLinComb y) ↔ μ' ∈ annBal y) := by
    intro d y hy₀
    have hcomb : (∑ j : Fin k, μ' j • y j) = ∑ j : Fin k, μ j • y j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ μ' j • y j) (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ μ j • y j) (Finset.mem_univ j₀), hy₀,
        smul_zero, smul_zero, zero_add, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [μ']
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [LinearMap.mem_ker, tupleLinComb, LinearMap.coe_mk, AddHom.coe_mk, mem_annBal_iff, hcomb]
    exact ⟨fun h ↦ ⟨h, hsum_μ'⟩, fun h ↦ h.1⟩
  rw [hker_iff z' hz₀, hann, ← hker_iff x' hx₀]

private lemma exists_injective_linearMap_of_ker_eq {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (f : U →ₗ[F] V) (g : U →ₗ[F] W) (hker : LinearMap.ker f = LinearMap.ker g)
    (hdim : Module.finrank F V ≤ Module.finrank F W) :
    ∃ L : V →ₗ[F] W, Function.Injective L ∧ ∀ u : U, L (f u) = g u := by
  let e₀ : LinearMap.range f ≃ₗ[F] LinearMap.range g :=
    f.quotKerEquivRange.symm.trans
      (((LinearMap.ker f).quotEquivOfEq (LinearMap.ker g) hker).trans g.quotKerEquivRange)
  have he₀_apply : ∀ u : U, (e₀ ⟨f u, LinearMap.mem_range_self f u⟩ : W) = g u := fun u ↦ by
    have hmk : f.quotKerEquivRange (Submodule.Quotient.mk u) =
        ⟨f u, LinearMap.mem_range_self f u⟩ := Subtype.ext (f.quotKerEquivRange_apply_mk u)
    have hsymm : f.quotKerEquivRange.symm ⟨f u, LinearMap.mem_range_self f u⟩ =
        Submodule.Quotient.mk u := by rw [← hmk, LinearEquiv.symm_apply_apply]
    simp [e₀, hsymm]
  obtain ⟨C_V, hCV⟩ := Submodule.exists_isCompl (LinearMap.range f)
  obtain ⟨C_W, hCW⟩ := Submodule.exists_isCompl (LinearMap.range g)
  have hdim_V := Submodule.finrank_add_eq_of_isCompl hCV
  have hdim_W := Submodule.finrank_add_eq_of_isCompl hCW
  have hdim_range := e₀.finrank_eq
  have hC_le : Module.finrank F C_V ≤ Module.finrank F C_W := by omega
  let bV := Module.finBasis F C_V
  let bW := Module.finBasis F C_W
  let fC : C_V →ₗ[F] C_W := bV.constr F fun i ↦ bW (Fin.castLE hC_le i)
  have hfC_inj : Function.Injective fC := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ i, bV.repr c i • bW (Fin.castLE hC_le i) = 0 := by
      simpa [fC, map_sum, map_smul] using (congrArg fC (bV.sum_repr c)).trans hc
    have hli_W : LinearIndependent F (fun i ↦ bW (Fin.castLE hC_le i)) :=
      bW.linearIndependent.comp _ (Fin.castLE_injective hC_le)
    have hzero := Fintype.linearIndependent_iff.mp hli_W (bV.repr c) hsum
    exact bV.repr.injective (by ext i; simp [hzero i])
  let eV := (LinearMap.range f).prodEquivOfIsCompl C_V hCV
  let eW := (LinearMap.range g).prodEquivOfIsCompl C_W hCW
  let L : V →ₗ[F] W := eW.toLinearMap.comp ((e₀.toLinearMap.prodMap fC).comp eV.symm.toLinearMap)
  have hL_inj : Function.Injective L :=
    eW.injective.comp ((e₀.injective.prodMap hfC_inj).comp eV.symm.injective)
  refine ⟨L, hL_inj, fun u ↦ ?_⟩
  let su : LinearMap.range f := ⟨f u, LinearMap.mem_range_self f u⟩
  have hsymm_su : eV.symm (f u) = (su, 0) :=
    (LinearMap.range f).prodEquivOfIsCompl_symm_apply_left C_V hCV su
  change eW ((e₀.toLinearMap.prodMap fC) (eV.symm (f u))) = g u
  rw [hsymm_su]; simp [eW, su, he₀_apply u]

/-- Forward direction of Lemma 7.2 (valid for all `n`): every affine copy of `z` is a generic
solution to `A xᵀ = 0` when `A` is a row-basis matrix of `annBal z`. -/
theorem IsRowBasisOfAnnBal.isGenericSolution_of_isAffineCopy {F : Type*} [Field F]
    {m k r n : ℕ} {z : Fin k → (Fin r → F)} {A : Matrix (Fin m) (Fin k) F}
    (hA : IsRowBasisOfAnnBal A z) {x : Fin k → (Fin n → F)} (hx : IsAffineCopy z x) :
    IsGenericSolution A x := by
  rcases hx with ⟨L, a, hL, hx_eq⟩
  rw [funext hx_eq]
  exact (hA.isGenericSolution_self.comp_linearMap_of_injective hL).add_const hA.isRowBalanced a

/-- **Lemma 7.2** (`main.tex:1084-1103`): if the rows of `A` form a
basis of `annBal z` and `r ≤ n`, then `x : Fin k → (Fin n → F)` is an affine copy of
`z : Fin k → (Fin r → F)` if and only if `x` is a generic solution to `A xᵀ = 0`. -/
theorem isAffineCopy_iff_isGenericSolution {F : Type*} [Field F] {m k r n : ℕ}
    {z : Fin k → (Fin r → F)} {A : Matrix (Fin m) (Fin k) F}
    (hA : IsRowBasisOfAnnBal A z) (hn : r ≤ n) (x : Fin k → (Fin n → F)) :
    IsAffineCopy z x ↔ IsGenericSolution A x := by
  refine ⟨hA.isGenericSolution_of_isAffineCopy, fun hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨zeroPadLinearMap F, 0, zeroPadLinearMap_injective F hn, fun i ↦ Fin.elim0 i⟩
  · let j₀ : Fin k := ⟨k - 1, by omega⟩
    let z' : Fin k → (Fin r → F) := fun j ↦ z j + (- z j₀)
    let x' : Fin k → (Fin n → F) := fun j ↦ x j + (- x j₀)
    have hann_eq : annBal z' = annBal x' := by simp only [z', x', annBal_add_const, hx.2, hA.2]
    have hker := ker_tupleLinComb_eq_of_annBal_eq j₀ (add_neg_cancel _) (add_neg_cancel _) hann_eq
    have hdim : Module.finrank F (Fin r → F) ≤ Module.finrank F (Fin n → F) := by
      simpa [Module.finrank_fin_fun] using hn
    obtain ⟨L, hL_inj, hL_eq⟩ :=
      exists_injective_linearMap_of_ker_eq (tupleLinComb z') (tupleLinComb x') hker hdim
    refine ⟨L, x j₀ - L (z j₀), hL_inj, fun i ↦ ?_⟩
    have hi := hL_eq (Pi.single i 1)
    rw [tupleLinComb_single_one, tupleLinComb_single_one] at hi
    simp only [z', x', map_add, map_neg] at hi
    calc
      x i = (x i + -x j₀) + x j₀ := by abel
      _ = (L (z i) + -L (z j₀)) + x j₀ := by rw [← hi]
      _ = L (z i) + (x j₀ - L (z j₀)) := by abel

/-- Subset-containment form of Lemma 7.2: for `r ≤ n` and any row-basis matrix `A` of `annBal z`,
a subset `S ⊆ Fⁿ` contains an affine copy of `z` if and only if `S` contains a generic solution
to `A xᵀ = 0`. -/
theorem hasAffineCopyIn_iff_hasGenericSolutionIn {F : Type*} [Field F] {m k r n : ℕ}
    {z : Fin k → (Fin r → F)} {A : Matrix (Fin m) (Fin k) F}
    (hA : IsRowBasisOfAnnBal A z) (hn : r ≤ n) (S : Finset (Fin n → F)) :
    HasAffineCopyIn z S ↔ HasGenericSolutionIn A S := by
  simp only [hasAffineCopyIn_iff, hasGenericSolutionIn_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ isAffineCopy_iff_isGenericSolution hA hn x

/-- Exponential density transfer (`main.tex`, line 1110): if `A` is a temperate row-basis matrix
of `annBal z` over a finite field `F`, then subsets `S ⊆ Fⁿ` avoiding affine copies of `z` have
exponentially small density as `n → ∞`. -/
theorem exists_exp_bound_of_isRowBasisOfAnnBal_of_isTemperate {F : Type*} [Field F] [Fintype F]
    {m k r : ℕ} {z : Fin k → (Fin r → F)} {A : Matrix (Fin m) (Fin k) F}
    (hA : IsRowBasisOfAnnBal A z) (htemp : IsTemperate A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
      ¬ HasAffineCopyIn z S →
        (S.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  rcases htemp with ⟨δ, hδ, C, hC, n₀, hbound⟩
  refine ⟨δ, hδ, C, hC, max n₀ r, fun n hn S hno ↦ ?_⟩
  rw [hasAffineCopyIn_iff_hasGenericSolutionIn hA (le_trans (le_max_right n₀ r) hn) S] at hno
  exact hbound n (le_trans (le_max_left n₀ r) hn) S hno

/-! ### 4. Tameness of `annBal` Bases from Covering Affine-Independent Unions (Corollary C) -/

private noncomputable def homogMatrix {F : Type*} [Field F] {k d : ℕ}
    (z : Fin k → (Fin d → F)) : Matrix (Fin (d + 1)) (Fin k) F :=
  (((Matrix.of z)ᵀ).borderOnesRow).submatrix (finSuccEquiv d) id

private lemma rank_submatrix_equiv_left {F m₁ m₂ n : Type*} [Field F]
    [Finite m₁] [Finite m₂] [Fintype n] (e : m₁ ≃ m₂) (N : Matrix m₂ n F) :
    (N.submatrix e id).rank = N.rank := by
  have hrow : (N.submatrix e id).row = N.row ∘ e := rfl
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hrow, Set.range_comp,
    Equiv.range_eq_univ, Set.image_univ]

private lemma colRank_homogMatrix_eq_affineRankRestrict {F : Type*} [Field F] {k d : ℕ}
    (z : Fin k → (Fin d → F)) (U : Finset (Fin k)) :
    colRank (homogMatrix z) U = affineRankRestrict z U := by
  rw [colRank_eq_submatrix_rank, affineRankRestrict_def, affineRankTuple_def,
    Matrix.affineColRank_eq_rank_borderOnesRow]
  have hsub : (homogMatrix z).submatrix id ((↑) : U → Fin k) =
      (((Matrix.of fun u : U ↦ z u.1)ᵀ).borderOnesRow).submatrix (finSuccEquiv d) id := by
    ext r u; simp only [homogMatrix, Matrix.submatrix_apply, id_eq]
    cases finSuccEquiv d r <;> simp
  rw [hsub, rank_submatrix_equiv_left]

private lemma affineRankRestrict_eq_card_of_affineIndependent {F : Type*} [Field F] {k d : ℕ}
    {z : Fin k → (Fin d → F)} (hz_inj : Function.Injective z)
    {I : Finset (Fin k)} (hI : AffineIndependent F (fun j : I ↦ z j.1)) :
    affineRankRestrict z I = I.card := by
  classical
  have hle : affineRankRestrict z I ≤ I.card := affineRankRestrict_le_card z I
  by_contra hne
  have hlt : (I.image z).affineRank F < I.card := by
    rw [← affineRankRestrict_eq_affineRank_image]; omega
  have hcard_img : (I.image z).card = (I.card - 1) + 1 := by
    rw [Finset.card_image_of_injective I hz_inj]; omega
  have hnot_aff :=
    (Finset.affineRank_le_iff_forall_not_affineIndependent (F := F) (I.image z) (I.card - 1)).mp
      (by omega) (I.image z) (Finset.Subset.refl _) hcard_img
  let emb : (I.image z) ↪ I :=
    { toFun := fun p ↦ ⟨(Finset.mem_image.mp p.2).choose, (Finset.mem_image.mp p.2).choose_spec.1⟩
      inj' := fun p₁ p₂ hp ↦ Subtype.ext <|
        (Finset.mem_image.mp p₁.2).choose_spec.2.symm.trans
          ((congrArg (fun q : I ↦ z q.1) hp).trans (Finset.mem_image.mp p₂.2).choose_spec.2) }
  have hcomp : ((↑) : I.image z → (Fin d → F)) = (fun j : I ↦ z j.1) ∘ emb := by
    ext p c; exact congrFun (Finset.mem_image.mp p.2).choose_spec.2.symm c
  rw [hcomp] at hnot_aff
  exact hnot_aff (hI.comp_embedding emb)

private lemma exists_superset_affineRankRestrict_eq {F : Type*} [Field F] {k d : ℕ}
    {z : Fin k → (Fin d → F)} (hz_inj : Function.Injective z)
    {I : Finset (Fin k)} (hI : AffineIndependent F (fun j : I ↦ z j.1)) :
    ∃ J : Finset (Fin k), I ⊆ J ∧ J.card = affineRankTuple z ∧
      affineRankRestrict z J = affineRankTuple z := by
  have hI_col : colRank (homogMatrix z) I = I.card := by
    rw [colRank_homogMatrix_eq_affineRankRestrict]
    exact affineRankRestrict_eq_card_of_affineIndependent hz_inj hI
  obtain ⟨J, hIJ, hJ_basis⟩ :=
    exists_isColBasis_superset_of_colRank_eq_card (homogMatrix z) hI_col
  have hM_rank : (homogMatrix z).rank = affineRankTuple z := by
    rw [← colRank_univ, colRank_homogMatrix_eq_affineRankRestrict, affineRankRestrict_univ]
  rcases isColBasis_iff.mp hJ_basis with ⟨hJ_card, hJ_rk⟩
  rw [colRank_homogMatrix_eq_affineRankRestrict] at hJ_card hJ_rk
  rw [hM_rank] at hJ_rk
  exact ⟨J, hIJ, hJ_card.trans hJ_rk, hJ_rk⟩

/-- **Corollary C tameness reduction (index-finset form)** (`main.tex`, lines 232–234, 1107–1109):
if `z : Fin k → (Fin d → F)` is injective, `A` is a row-basis matrix of `annBal z`, and for every
`i : Fin k` the index set `Finset.univ` is the union of two subsets `I₁, I₂` both containing `i`
on which `z` is affinely independent, then `A` is tame. -/
theorem isTame_of_isRowBasisOfAnnBal_of_union_affineIndependent {F : Type*} [Field F]
    {m k d : ℕ} {z : Fin k → (Fin d → F)} (hz_inj : Function.Injective z)
    {A : Matrix (Fin m) (Fin k) F} (hA : IsRowBasisOfAnnBal A z)
    (hcov : ∀ i : Fin k, ∃ I₁ I₂ : Finset (Fin k),
      i ∈ I₁ ∧ i ∈ I₂ ∧ I₁ ∪ I₂ = Finset.univ ∧
        AffineIndependent F (fun j : I₁ ↦ z j.1) ∧
        AffineIndependent F (fun j : I₂ ↦ z j.1)) :
    IsTame A := by
  rw [isTame_iff_disjoint_colBases hA.rank_eq]
  intro i
  obtain ⟨I₁, I₂, hi₁, hi₂, huniv, haff₁, haff₂⟩ := hcov i
  have hm_le_k : m ≤ k := hA.le_cols
  have hz_rk : affineRankTuple z = k - m := hA.affineRankTuple_eq
  have mkBasis : ∀ {I : Finset (Fin k)}, i ∈ I → AffineIndependent F (fun j : I ↦ z j.1) →
      ∃ J : Finset (Fin k), I ⊆ J ∧ Finset.univ \ J ⊆ Finset.univ.erase i ∧
        IsColBasis A (Finset.univ \ J) := by
    intro I hi haff
    obtain ⟨J, hIJ, hJ_card, hJ_rk⟩ := exists_superset_affineRankRestrict_eq hz_inj haff
    have hB_card : (Finset.univ \ J).card = m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        hJ_card, hz_rk]
      omega
    have hB_basis : IsColBasis A (Finset.univ \ J) := by
      rw [isColBasis_iff_affineRankRestrict_compl A hA.isRowBalanced hA.rank_eq
        hA.isGenericSolution_self.1 hz_rk hB_card, sdiff_sdiff_eq_self (Finset.subset_univ J),
        hJ_rk, hz_rk]
    have hB_sub : Finset.univ \ J ⊆ Finset.univ.erase i := fun j hj ↦ by
      rw [Finset.mem_sdiff] at hj
      exact Finset.mem_erase.mpr ⟨fun hji ↦ hj.2 (hji ▸ hIJ hi), hj.1⟩
    exact ⟨J, hIJ, hB_sub, hB_basis⟩
  obtain ⟨J₁, hIJ₁, hB₁_sub, hB₁_basis⟩ := mkBasis hi₁ haff₁
  obtain ⟨J₂, hIJ₂, hB₂_sub, hB₂_basis⟩ := mkBasis hi₂ haff₂
  refine ⟨Finset.univ \ J₁, Finset.univ \ J₂, hB₁_sub, hB₂_sub, ?_, hB₁_basis, hB₂_basis⟩
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finset.mem_sdiff] at hj₁ hj₂
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ j) with hjI₁ | hjI₂
  · exact hj₁.2 (hIJ₁ hjI₁)
  · exact hj₂.2 (hIJ₂ hjI₂)

/-- **Corollary C tameness reduction (point-set form)** (`main.tex`, lines 232–234, 1107–1109):
if `z₁, ..., zₖ ∈ Fᵈ` are distinct (`Function.Injective z`), `A` is a row-basis matrix of
`annBal z`, and for every `i : Fin k` the point set `Set.range z = {z₁, ..., zₖ}` is the union of
two affinely independent subsets `P₁, P₂` both containing `z i`, then `A` is tame. -/
theorem isTame_of_isRowBasisOfAnnBal_of_set_union_affineIndependent {F : Type*} [Field F]
    {m k d : ℕ} {z : Fin k → (Fin d → F)} (hz_inj : Function.Injective z)
    {A : Matrix (Fin m) (Fin k) F} (hA : IsRowBasisOfAnnBal A z)
    (hcov : ∀ i : Fin k, ∃ P₁ P₂ : Set (Fin d → F),
      P₁ ∪ P₂ = Set.range z ∧ z i ∈ P₁ ∧ z i ∈ P₂ ∧
        AffineIndependent F ((↑) : P₁ → (Fin d → F)) ∧
        AffineIndependent F ((↑) : P₂ → (Fin d → F))) :
    IsTame A := by
  classical
  refine isTame_of_isRowBasisOfAnnBal_of_union_affineIndependent hz_inj hA fun i ↦ ?_
  obtain ⟨P₁, P₂, hunion, hzi₁, hzi₂, haff₁, haff₂⟩ := hcov i
  let I₁ : Finset (Fin k) := Finset.univ.filter fun j ↦ z j ∈ P₁
  let I₂ : Finset (Fin k) := Finset.univ.filter fun j ↦ z j ∈ P₂
  have huniv : I₁ ∪ I₂ = Finset.univ := by
    ext j
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hj_mem : z j ∈ P₁ ∪ P₂ := hunion.symm ▸ ⟨j, rfl⟩
    exact hj_mem
  let emb₁ : I₁ ↪ P₁ :=
    ⟨fun j ↦ ⟨z j.1, (Finset.mem_filter.mp j.2).2⟩,
      fun _ _ h ↦ Subtype.ext (hz_inj (congrArg Subtype.val h))⟩
  let emb₂ : I₂ ↪ P₂ :=
    ⟨fun j ↦ ⟨z j.1, (Finset.mem_filter.mp j.2).2⟩,
      fun _ _ h ↦ Subtype.ext (hz_inj (congrArg Subtype.val h))⟩
  refine ⟨I₁, I₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi₁⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi₂⟩, huniv,
    haff₁.comp_embedding emb₁, haff₂.comp_embedding emb₂⟩

end Papers.arxiv_2112_12620
