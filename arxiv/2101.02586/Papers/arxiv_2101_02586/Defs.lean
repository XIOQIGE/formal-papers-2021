module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Janos Nagy, Peter Pal
   Pach, "Sum-full sets are not zero-sum-free", arXiv:2101.02586 (v2),
   https://arxiv.org/abs/2101.02586. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SmallDavenport
public import PaperLib.Combinatorics.Additive.ZeroSumFree
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-!
# Sum-Full Sets, Zero-Sum-Free Sets, and Admissible Coefficient Matrices

Core definitions and foundational APIs for V. F. Lev, J. Nagy, and P. P. Pach,
*Sum-full sets are not zero-sum-free* (`main.tex`,
`arXiv:2101.02586v2`). Multiset zero-sum-freeness reuses the canonical
`Multiset.IsZeroSumFree` predicate from `PaperLib.Combinatorics.Additive.ZeroSumFree`, and
multiset product-one-freeness reuses `Multiset.IsProdOneFree` from
`PaperLib.Combinatorics.Additive.SmallDavenport`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2101_02586`:

* **Multiplicative and sum-full sets**: `IsMulFull`, `IsSumFull`, `isMulFull_def`,
  `isSumFull_def`, `isMulFull_iff`, `isSumFull_iff`, `isMulFull_iff_subset_mul_self`,
  `isSumFull_iff_subset_add_self`, `isMulFull_empty`, `isSumFull_empty`, `IsMulFull.image`,
  `IsSumFull.image`, `isMulFull_image_mulEquiv_iff`, `isSumFull_image_addEquiv_iff`,
  `isMulFull_range_iff`, `isSumFull_range_iff`, `isMulFull_coe_finset_iff`,
  `isSumFull_coe_finset_iff`.
* **One-product-free and zero-sum-free sets**: `IsOneProdFree`, `IsZeroSumFree`,
  `isOneProdFree_def`, `isZeroSumFree_def`, `isOneProdFree_iff`, `isZeroSumFree_iff`,
  `not_isOneProdFree_iff`, `not_isZeroSumFree_iff`, `isOneProdFree_empty`,
  `isZeroSumFree_empty`, `IsOneProdFree.mono`, `IsZeroSumFree.mono`,
  `IsOneProdFree.one_notMem`, `IsZeroSumFree.zero_notMem`, `IsOneProdFree.of_image`,
  `IsZeroSumFree.of_image`, `IsOneProdFree.of_image_of_injective`,
  `IsZeroSumFree.of_image_of_injective`, `IsOneProdFree.image_of_injective`,
  `IsZeroSumFree.image_of_injective`, `isOneProdFree_image_mulEquiv_iff`,
  `isZeroSumFree_image_addEquiv_iff`.
* **Multiset predicates and bridges**: `MultisetIsMulFull`, `MultisetIsSumFull`,
  `multisetIsMulFull_iff_set`, `multisetIsSumFull_iff_set`, `multisetIsMulFull_dedup_iff`,
  `multisetIsSumFull_dedup_iff`, `isMulFull_coe_toFinset_iff`, `isSumFull_coe_toFinset_iff`,
  `isZeroSumFree_support_of_multiset_isZeroSumFree`,
  `isOneProdFree_support_of_multiset_isProdOneFree`.
* **Admissible integer matrices**: `IsRowSumOneDiagGeNegOne`, `isRowSumOneDiagGeNegOne_def`,
  `isRowSumOneDiagGeNegOne_iff`, `IsRowSumOneDiagGeNegOne.diag_ge`,
  `IsRowSumOneDiagGeNegOne.offDiag_nonneg`, `IsRowSumOneDiagGeNegOne.row_sum`,
  `IsRowSumOneDiagGeNegOne.nonneg_of_ne`, `transpose_mulVec_indicator`.
-/

public section

namespace Papers.arxiv_2101_02586

/-! ### 1. Mul-full and sum-full sets -/

section IsMulFull

variable {M : Type*} [Mul M]

/-- A subset `A` of a multiplicative magma is *mul-full* if every `a ∈ A` can be written as
`b * c = a` with `b, c ∈ A`. -/
@[to_additive IsSumFull
  /-- A subset `A` of an additive magma is *sum-full* if every `a ∈ A` can be written as
  `b + c = a` with `b, c ∈ A`. -/]
def IsMulFull (A : Set M) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∃ b ∈ A, ∃ c ∈ A, b * c = a

/-- Definitional equality for `IsMulFull`. -/
@[to_additive isSumFull_def /-- Definitional equality for `IsSumFull`. -/]
theorem isMulFull_def (A : Set M) :
    IsMulFull A = ∀ ⦃a⦄, a ∈ A → ∃ b ∈ A, ∃ c ∈ A, b * c = a := by
  rfl

/-- Equivalence characterization of `IsMulFull`. -/
@[to_additive (attr := grind =) isSumFull_iff
  /-- Equivalence characterization of `IsSumFull`. -/]
theorem isMulFull_iff {A : Set M} :
    IsMulFull A ↔ ∀ ⦃a⦄, a ∈ A → ∃ b ∈ A, ∃ c ∈ A, b * c = a :=
  Iff.rfl

section Pointwise

open scoped Pointwise

/-- A subset `A` is mul-full if and only if `A ⊆ A * A`. -/
@[to_additive isSumFull_iff_subset_add_self
  /-- A subset `A` is sum-full if and only if `A ⊆ A + A`. -/]
theorem isMulFull_iff_subset_mul_self {A : Set M} : IsMulFull A ↔ A ⊆ A * A := by
  simp only [isMulFull_iff, Set.subset_def, Set.mem_mul]

end Pointwise

/-- The empty set is vacuously mul-full. -/
@[to_additive (attr := simp) isSumFull_empty
  /-- The empty set is vacuously sum-full. -/]
theorem isMulFull_empty : IsMulFull (∅ : Set M) := by
  simp [isMulFull_iff]

/-- The image of a mul-full set under a multiplicative homomorphism is mul-full. -/
@[to_additive
  /-- The image of a sum-full set under an additive homomorphism is sum-full. -/]
theorem IsMulFull.image {N : Type*} [Mul N] {A : Set M} (hA : IsMulFull A) (f : M →ₙ* N) :
    IsMulFull (f '' A) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := isMulFull_iff.mp hA ha
  exact ⟨f b, Set.mem_image_of_mem f hb, f c, Set.mem_image_of_mem f hc, (map_mul f b c).symm⟩

/-- The range of `g : ι → M` is mul-full if and only if every `g i` equals `g j * g k`. -/
@[to_additive isSumFull_range_iff
  /-- The range of `g : ι → M` is sum-full if and only if every `g i` equals `g j + g k`. -/]
theorem isMulFull_range_iff {ι : Sort*} {g : ι → M} :
    IsMulFull (Set.range g) ↔ ∀ i, ∃ j k, g j * g k = g i := by
  simp only [isMulFull_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, hjk⟩ := h i
    exact ⟨j, k, hjk⟩
  · obtain ⟨j, k, hjk⟩ := h i
    exact ⟨g j, ⟨j, rfl⟩, g k, ⟨k, rfl⟩, hjk⟩

/-- A multiplicative equivalence preserves mul-fullness of sets under image. -/
@[to_additive (attr := simp) isSumFull_image_addEquiv_iff
  /-- An additive equivalence preserves sum-fullness of sets under image. -/]
theorem isMulFull_image_mulEquiv_iff {N : Type*} [Mul N] (e : M ≃* N) {A : Set M} :
    IsMulFull (e '' A) ↔ IsMulFull A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e.toMulHom⟩
  simpa [Set.image_image] using h.image e.symm.toMulHom

/-- A coerced finite set `(S : Set M)` is mul-full if and only if every `a ∈ S` is a product
`b * c` with `b, c ∈ S`. -/
@[to_additive isSumFull_coe_finset_iff
  /-- A coerced finite set `(S : Set M)` is sum-full if and only if every `a ∈ S` is a sum
  `b + c` with `b, c ∈ S`. -/]
theorem isMulFull_coe_finset_iff {S : Finset M} :
    IsMulFull (S : Set M) ↔ ∀ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b * c = a := by
  simp only [isMulFull_iff, Finset.mem_coe]

end IsMulFull

/-! ### 2. One-product-free and zero-sum-free sets -/

section IsOneProdFree

variable {M : Type*} [CommMonoid M]

/-- A subset `A` of a commutative monoid is *one-product-free* if no nonempty finite subset of
`A` has product `1`. -/
@[to_additive
  /-- A subset `A` of an additive commutative monoid is *zero-sum-free* if no nonempty finite
  subset of `A` has sum `0`. -/]
def IsOneProdFree (A : Set M) : Prop :=
  ∀ S : Finset M, S.Nonempty → (S : Set M) ⊆ A → ∏ x ∈ S, x ≠ 1

/-- Definitional equality for `IsOneProdFree`. -/
@[to_additive /-- Definitional equality for `IsZeroSumFree`. -/]
theorem isOneProdFree_def (A : Set M) :
    IsOneProdFree A = ∀ S : Finset M, S.Nonempty → (S : Set M) ⊆ A → ∏ x ∈ S, x ≠ 1 := by
  rfl

/-- Equivalence characterization of `IsOneProdFree`. -/
@[to_additive (attr := grind =)
  /-- Equivalence characterization of `IsZeroSumFree`. -/]
theorem isOneProdFree_iff {A : Set M} :
    IsOneProdFree A ↔ ∀ S : Finset M, S.Nonempty → (S : Set M) ⊆ A → ∏ x ∈ S, x ≠ 1 :=
  Iff.rfl

/-- A set fails to be one-product-free iff it contains a nonempty finite subset with product `1`. -/
@[to_additive
  /-- A set fails to be zero-sum-free iff it contains a nonempty finite subset with sum `0`. -/]
theorem not_isOneProdFree_iff {A : Set M} :
    ¬ IsOneProdFree A ↔ ∃ S : Finset M, S.Nonempty ∧ (S : Set M) ⊆ A ∧ ∏ x ∈ S, x = 1 := by
  simp only [isOneProdFree_iff]
  push Not
  rfl

/-- The empty set is vacuously one-product-free. -/
@[to_additive (attr := simp)
  /-- The empty set is vacuously zero-sum-free. -/]
theorem isOneProdFree_empty : IsOneProdFree (∅ : Set M) :=
  fun _ ⟨_, hx⟩ hS ↦ False.elim (hS hx)

/-- Every subset of a one-product-free set is one-product-free. -/
@[to_additive
  /-- Every subset of a zero-sum-free set is zero-sum-free. -/]
theorem IsOneProdFree.mono {A B : Set M} (hB : IsOneProdFree B) (hAB : A ⊆ B) :
    IsOneProdFree A :=
  fun S hS hSA ↦ hB S hS (hSA.trans hAB)

/-- A one-product-free set cannot contain `1`. -/
@[to_additive
  /-- A zero-sum-free set cannot contain `0`. -/]
theorem IsOneProdFree.one_notMem {A : Set M} (hA : IsOneProdFree A) : (1 : M) ∉ A := by
  intro h1
  exact hA {1} (Finset.singleton_nonempty 1) (by simpa using h1) (Finset.prod_singleton _ 1)

/-- Pulling back one-product-freeness along a monoid homomorphism injective on `A`. -/
@[to_additive
  /-- Pulling back zero-sum-freeness along an additive monoid homomorphism injective on `A`. -/]
theorem IsOneProdFree.of_image {N : Type*} [CommMonoid N] {A : Set M} (φ : M →* N)
    (hφ : Set.InjOn φ A) (h : IsOneProdFree (φ '' A)) : IsOneProdFree A := by
  classical
  intro S hS hSA hprod
  refine h (S.image φ) (hS.image φ) ?_ ?_
  · rw [Finset.coe_image]
    exact Set.image_mono hSA
  · rw [Finset.prod_image (fun x hx y hy hxy ↦ hφ (hSA hx) (hSA hy) hxy)]
    simpa [map_prod] using congrArg φ hprod

/-- Pulling back one-product-freeness along an injective monoid homomorphism. -/
@[to_additive
  /-- Pulling back zero-sum-freeness along an injective additive monoid homomorphism. -/]
theorem IsOneProdFree.of_image_of_injective {N : Type*} [CommMonoid N] {A : Set M}
    (φ : M →* N) (hφ : Function.Injective φ) (h : IsOneProdFree (φ '' A)) : IsOneProdFree A :=
  h.of_image φ hφ.injOn

/-- Pushing forward one-product-freeness along an injective monoid homomorphism. -/
@[to_additive
  /-- Pushing forward zero-sum-freeness along an injective additive monoid homomorphism. -/]
theorem IsOneProdFree.image_of_injective {N : Type*} [CommMonoid N] {A : Set M}
    (hA : IsOneProdFree A) (φ : M →* N) (hφ : Function.Injective φ) : IsOneProdFree (φ '' A) := by
  intro T hT hTA hprod
  let S : Finset M := T.preimage φ hφ.injOn
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hT
    obtain ⟨x, _, rfl⟩ := hTA hy
    exact ⟨x, Finset.mem_preimage.mpr hy⟩
  have hSA : (S : Set M) ⊆ A := by
    intro x hx
    obtain ⟨x', _, hxx'⟩ := hTA (Finset.mem_preimage.mp hx)
    rwa [← hφ hxx']
  refine hA S hS_ne hSA (hφ ?_)
  have hpre : ∏ x ∈ S, id (φ x) = ∏ y ∈ T, id y := by
    refine Finset.prod_preimage (⇑φ) T hφ.injOn id fun y hy hnot ↦ ?_
    obtain ⟨x, _, rfl⟩ := hTA hy
    exact False.elim (hnot ⟨x, rfl⟩)
  rw [map_one, ← hprod]
  simpa [map_prod] using hpre

/-- A multiplicative equivalence preserves one-product-freeness of sets under image. -/
@[to_additive (attr := simp)
  /-- An additive equivalence preserves zero-sum-freeness of sets under image. -/]
theorem isOneProdFree_image_mulEquiv_iff {N : Type*} [CommMonoid N]
    (e : M ≃* N) {A : Set M} : IsOneProdFree (e '' A) ↔ IsOneProdFree A :=
  ⟨fun h ↦ h.of_image_of_injective e.toMonoidHom e.injective,
    fun h ↦ h.image_of_injective e.toMonoidHom e.injective⟩

end IsOneProdFree

/-! ### 3. Multiset predicates and canonical bridges -/

section MultisetPredicates

/-- A multiset `S` in a multiplicative magma is *mul-full* if every `a ∈ S` equals `b * c`
for some `b, c ∈ S`. -/
@[to_additive MultisetIsSumFull
  /-- A multiset `S` in an additive magma is *sum-full* if every `a ∈ S` equals `b + c`
  for some `b, c ∈ S`. -/]
def MultisetIsMulFull {M : Type*} [Mul M] (S : Multiset M) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∃ b ∈ S, ∃ c ∈ S, b * c = a

/-- Definitional equality for `MultisetIsMulFull`. -/
@[to_additive multisetIsSumFull_def /-- Definitional equality for `MultisetIsSumFull`. -/]
theorem multisetIsMulFull_def {M : Type*} [Mul M] (S : Multiset M) :
    MultisetIsMulFull S = ∀ ⦃a⦄, a ∈ S → ∃ b ∈ S, ∃ c ∈ S, b * c = a := by
  rfl

/-- Equivalence characterization of `MultisetIsMulFull`. -/
@[to_additive (attr := grind =) multisetIsSumFull_iff
  /-- Equivalence characterization of `MultisetIsSumFull`. -/]
theorem multisetIsMulFull_iff {M : Type*} [Mul M] {S : Multiset M} :
    MultisetIsMulFull S ↔ ∀ ⦃a⦄, a ∈ S → ∃ b ∈ S, ∃ c ∈ S, b * c = a :=
  Iff.rfl

/-- The empty multiset `0` is vacuously mul-full. -/
@[to_additive (attr := simp) multisetIsSumFull_zero
  /-- The empty multiset `0` is vacuously sum-full. -/]
theorem multisetIsMulFull_zero {M : Type*} [Mul M] : MultisetIsMulFull (0 : Multiset M) := by
  simp [multisetIsMulFull_iff]

/-- A multiset `S` is mul-full if and only if its support set `{x | x ∈ S}` is mul-full. -/
@[to_additive multisetIsSumFull_iff_set
  /-- A multiset `S` is sum-full if and only if its support set `{x | x ∈ S}` is sum-full. -/]
theorem multisetIsMulFull_iff_set {M : Type*} [Mul M] {S : Multiset M} :
    MultisetIsMulFull S ↔ IsMulFull {x | x ∈ S} :=
  Iff.rfl

/-- Removing duplicate elements from a multiset preserves mul-fullness. -/
@[to_additive multisetIsSumFull_dedup_iff
  /-- Removing duplicate elements from a multiset preserves sum-fullness. -/]
theorem multisetIsMulFull_dedup_iff {M : Type*} [Mul M] [DecidableEq M] {S : Multiset M} :
    MultisetIsMulFull S.dedup ↔ MultisetIsMulFull S := by
  simp only [multisetIsMulFull_iff, Multiset.mem_dedup]

/-- The support finset `(S.toFinset : Set M)` is mul-full iff `S` is mul-full. -/
@[to_additive isSumFull_coe_toFinset_iff
  /-- The support finset `(S.toFinset : Set M)` is sum-full iff `S` is sum-full. -/]
theorem isMulFull_coe_toFinset_iff {M : Type*} [Mul M] [DecidableEq M] {S : Multiset M} :
    IsMulFull (S.toFinset : Set M) ↔ MultisetIsMulFull S := by
  simp only [isMulFull_coe_finset_iff, multisetIsMulFull_iff, Multiset.mem_toFinset]

/-- The support set `{x | x ∈ S}` of a canonically zero-sum-free multiset
(`Multiset.IsZeroSumFree`) is zero-sum-free. -/
theorem isZeroSumFree_support_of_multiset_isZeroSumFree {M : Type*} [AddCommMonoid M]
    {S : Multiset M} (hS : S.IsZeroSumFree) : IsZeroSumFree {x | x ∈ S} := by
  intro T ⟨a, ha⟩ hTS hsum
  have hle : T.1 ≤ S := (Multiset.le_iff_subset T.nodup).mpr fun x hx ↦ hTS hx
  have hne : T.1 ≠ 0 := fun h0 ↦ by
    have ha' : a ∈ T.1 := ha
    simp [h0] at ha'
  exact hS T.1 hle hne (by simpa using hsum)

/-- The support set `{x | x ∈ S}` of a canonically one-product-free multiset
(`Multiset.IsProdOneFree`) is one-product-free. -/
theorem isOneProdFree_support_of_multiset_isProdOneFree {G : Type*} [CommMonoid G]
    {S : Multiset G} (hS : S.IsProdOneFree) : IsOneProdFree {x | x ∈ S} := by
  intro T ⟨a, ha⟩ hTS hprod
  have hle : T.1 ≤ S := (Multiset.le_iff_subset T.nodup).mpr fun x hx ↦ hTS hx
  have hne : T.1 ≠ 0 := fun h0 ↦ by
    have ha' : a ∈ T.1 := ha
    simp [h0] at ha'
  have hprod' : T.1.prod = 1 := by simpa using hprod
  exact (Multiset.isProdOneFree_iff_forall_subseq.mp hS T.1 hle hne)
    (Multiset.isProdOne_iff_prod_eq_one.mpr hprod')

end MultisetPredicates

/-! ### 4. Admissible integer coefficient matrices -/

section AdmissibleMatrices

open scoped Matrix

/-- An `n × n` integer matrix `M` satisfies `IsRowSumOneDiagGeNegOne` (belongs to $\mathcal{M}_n$)
when every diagonal entry is at least `-1`, every off-diagonal entry is nonnegative, and every
row sums to `1`. -/
def IsRowSumOneDiagGeNegOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, -1 ≤ M i i) ∧
  (∀ i j : Fin n, i ≠ j → 0 ≤ M i j) ∧
  (∀ i : Fin n, ∑ j : Fin n, M i j = 1)

/-- Definitional equality for `IsRowSumOneDiagGeNegOne`. -/
theorem isRowSumOneDiagGeNegOne_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsRowSumOneDiagGeNegOne M =
      ((∀ i : Fin n, -1 ≤ M i i) ∧
        (∀ i j : Fin n, i ≠ j → 0 ≤ M i j) ∧
        (∀ i : Fin n, ∑ j : Fin n, M i j = 1)) := by
  rfl

/-- Equivalence characterization of `IsRowSumOneDiagGeNegOne`. -/
@[grind =]
theorem isRowSumOneDiagGeNegOne_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    IsRowSumOneDiagGeNegOne M ↔
      (∀ i : Fin n, -1 ≤ M i i) ∧
      (∀ i j : Fin n, i ≠ j → 0 ≤ M i j) ∧
      (∀ i : Fin n, ∑ j : Fin n, M i j = 1) :=
  Iff.rfl

/-- Every diagonal entry of a matrix in $\mathcal{M}_n$ is at least `-1`. -/
theorem IsRowSumOneDiagGeNegOne.diag_ge {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) (i : Fin n) : -1 ≤ M i i :=
  hM.1 i

/-- Every off-diagonal entry of a matrix in $\mathcal{M}_n$ is nonnegative. -/
theorem IsRowSumOneDiagGeNegOne.offDiag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) (i j : Fin n) (hij : i ≠ j) : 0 ≤ M i j :=
  hM.2.1 i j hij

/-- Every row of a matrix in $\mathcal{M}_n$ sums to `1`. -/
theorem IsRowSumOneDiagGeNegOne.row_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) (i : Fin n) : ∑ j : Fin n, M i j = 1 :=
  hM.2.2 i

/-- Implicit-index accessor for nonnegativity of off-diagonal entries of `M ∈ ℳ_n`. -/
theorem IsRowSumOneDiagGeNegOne.nonneg_of_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) {i j : Fin n} (hij : i ≠ j) : 0 ≤ M i j :=
  hM.2.1 i j hij

/-- Multiplying `Mᵀ` on the right by the `{0, 1}` indicator vector of `I` computes, in entry `j`,
the sum of column `j` over the rows `i ∈ I`. -/
theorem transpose_mulVec_indicator {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (I : Finset (Fin n)) (j : Fin n) :
    (Mᵀ *ᵥ fun i ↦ if i ∈ I then (1 : ℤ) else 0) j = ∑ i ∈ I, M i j := by
  simp [Matrix.mulVec, dotProduct]

end AdmissibleMatrices

end Papers.arxiv_2101_02586

end
