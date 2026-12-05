module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Size of local finite
   field Kakeya sets", arXiv:2108.07652 (v1), https://arxiv.org/abs/2108.07652. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Local Finite Field Kakeya Sets: Definitions and Direction Equivalence

This module develops the foundational definitions and structural lemmas for local Kakeya sets in
`Fin n → F` over a field `F` (and finite fields), formalized under standard Lean axioms:

* **Affine lines**: `kakeyaLine x y` represents the line `{y + a • x | a : F}` in direction `x`
  through base point `y`, having cardinality `1` when `x = 0` and `Fintype.card F` when `x ≠ 0`.
* **Local Kakeya sets and minimum size**: `IsKakeyaSetWRTVec K x`, `IsKakeyaSetWRT K T`, and the
  minimum cardinality `minKakeyaSize T` of a subset `K ⊆ (Fin n → F)` containing an affine line in
  every direction belonging to `T`.
* **Scalar direction equivalence and projective direction count**: `VecEquiv x₁ x₂` (nonzero scalar
  multiples), equivalence classes `vecEquivClass x`, scale-closed sets `IsScaleClosed T`, the
  projective direction count `directionCount T`, and representative-subset extraction.
* **Greedy direction extraction, minimal union form, and pairwise line intersection**: extraction
  of `M` pairwise non-equivalent (and nonzero) directions from `T`, representation of any minimal
  local Kakeya set as a union of lines, and the at-most-one-point intersection bound for lines in
  non-equivalent directions.

## Main declarations

* `Papers.arxiv_2108_07652.kakeyaLine`: affine line `{z | ∃ a : F, y + a • x = z}` in `Fin n → F`.
* `Papers.arxiv_2108_07652.IsKakeyaSetWRTVec`: predicate that `K` contains a line in
  direction `x`.
* `Papers.arxiv_2108_07652.IsKakeyaSetWRT`: local Kakeya set predicate with respect to `T`.
* `Papers.arxiv_2108_07652.minKakeyaSize`: minimum cardinality `θ(T)` of a Kakeya set for `T`.
* `Papers.arxiv_2108_07652.VecEquiv`: nonzero scalar equivalence `x₁ = a • x₂` (`a ≠ 0`).
* `Papers.arxiv_2108_07652.vecEquivClass`: nonzero scalar equivalence class `{z | VecEquiv z x}`.
* `Papers.arxiv_2108_07652.IsScaleClosed`: closure of `T` under nonzero scalar multiplication.
* `Papers.arxiv_2108_07652.directionCount`: projective direction classes met by `T \ {0}`.
* `Papers.arxiv_2108_07652.exists_representatives_eq_directionCount`: selection of a pairwise
  non-equivalent set of nonzero representatives of size `directionCount T`.
* `Papers.arxiv_2108_07652.ncard_eq_directionCount_mul_of_isScaleClosed`: exact relation
  `T.ncard = directionCount T * (Fintype.card F - 1)` for scale-closed sets avoiding `0`.
* `Papers.arxiv_2108_07652.exists_subset_pairwise_not_vecEquiv` and
  `Papers.arxiv_2108_07652.exists_subset_ne_zero_pairwise_not_vecEquiv`: greedy extraction of `M`
  pairwise non-equivalent (and nonzero) vectors when `M * (Fintype.card F - 1) ≤ T.ncard`.
* `Papers.arxiv_2108_07652.exists_minimal_kakeyaSet_eq_biUnion`: minimal Kakeya sets realized as
  indexed unions of lines.
* `Papers.arxiv_2108_07652.ncard_inter_kakeyaLine_le_one_of_not_vecEquiv`: two lines with
  non-equivalent direction vectors intersect in at most one point.

## Source correspondence

* Affine line `L(x, y)` and local Kakeya set definitions (`` in
  `paper_1.tex`, `arXiv:2108.07652v1`): `kakeyaLine`,
  `IsKakeyaSetWRTVec`, `IsKakeyaSetWRT`, `minKakeyaSize`.
* Direction equivalence and Step 1 greedy extraction (``, lines 105–111): `VecEquiv`,
  `vecEquivClass`, `IsScaleClosed`, `directionCount`, `exists_representatives_eq_directionCount`,
  `exists_subset_pairwise_not_vecEquiv`, `exists_subset_ne_zero_pairwise_not_vecEquiv`.
* Minimal Kakeya set union representation (``, lines 112–116):
  `eq_biUnion_of_isKakeyaSetWRT_of_ncard_eq`, `exists_minimal_kakeyaSet_eq_biUnion`.
* Step 2 pairwise line intersection bound (lines 123–127):
  `subsingleton_inter_kakeyaLine_of_not_vecEquiv`,
  `ncard_inter_kakeyaLine_le_one_of_not_vecEquiv`.

## Formalization Notes

* In Step 1 (``), discarding at most `q - 1` scalar-equivalent vectors per step yields
  `M` pairwise non-equivalent vectors whenever `M * (q - 1) ≤ #T`; ensuring all `M` extracted
  vectors are *nonzero* (so their lines have cardinality `q` rather than `1`) requires `0 ∉ T` or
  `3 ≤ q` (over `𝔽₂` with `0 ∈ T`, `{0}` has size `1 = q - 1`). Furthermore, an arbitrary subset
  `T` whose size is a multiple of `q - 1` can meet strictly more than `#T / (q - 1)` direction
  classes unless `T` is scale-closed (`IsScaleClosed T` with `0 ∉ T`), which motivates tracking
  `directionCount T` alongside `IsScaleClosed T`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_07652

/-! ### Affine lines in `Fin n → F` -/

section AmbientCard

variable {F : Type*} [Fintype F] {n : ℕ}

private lemma ncard_univ_pi : (Set.univ : Set (Fin n → F)).ncard = Fintype.card F ^ n := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end AmbientCard

section KakeyaLine

variable {F : Type*} [Field F] {n : ℕ}

/-- The affine line `{y + a • x | a : F}` in `Fin n → F` with direction vector `x` passing through
base point `y`. -/
def kakeyaLine (x y : Fin n → F) : Set (Fin n → F) :=
  {z | ∃ a : F, y + a • x = z}

/-- Definitional unfolding of `kakeyaLine`. -/
theorem kakeyaLine_def (x y : Fin n → F) :
    kakeyaLine x y = {z | ∃ a : F, y + a • x = z} := by
  rfl

@[simp, grind =]
theorem mem_kakeyaLine_iff {x y z : Fin n → F} :
    z ∈ kakeyaLine x y ↔ ∃ a : F, y + a • x = z := by
  rfl

/-- Every affine line contains its base point (`a = 0`). -/
theorem self_mem_kakeyaLine (x y : Fin n → F) : y ∈ kakeyaLine x y :=
  ⟨0, by simp⟩

/-- Every point of the form `y + a • x` belongs to `kakeyaLine x y`. -/
theorem add_smul_mem_kakeyaLine (x y : Fin n → F) (a : F) :
    y + a • x ∈ kakeyaLine x y :=
  ⟨a, rfl⟩

/-- Every affine line `kakeyaLine x y` is nonempty. -/
theorem kakeyaLine_nonempty (x y : Fin n → F) : (kakeyaLine x y).Nonempty :=
  ⟨y, self_mem_kakeyaLine x y⟩

/-- Membership `z ∈ kakeyaLine x y` is symmetric in the base point `y` and point `z`. -/
theorem mem_kakeyaLine_comm {x y z : Fin n → F} :
    z ∈ kakeyaLine x y ↔ y ∈ kakeyaLine x z := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨-a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨-a, ?_⟩⟩
  · rw [← ha, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  · rw [← ha, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]

/-- The set of base points `y` whose line in direction `x` contains `z` is `kakeyaLine x z`. -/
theorem setOf_mem_kakeyaLine_right (x z : Fin n → F) :
    {y : Fin n → F | z ∈ kakeyaLine x y} = kakeyaLine x z := by
  ext y
  exact mem_kakeyaLine_comm

/-- Re-centering an affine line at any of its points leaves the line unchanged. -/
theorem kakeyaLine_eq_of_mem {x y z : Fin n → F} (hz : z ∈ kakeyaLine x y) :
    kakeyaLine x z = kakeyaLine x y := by
  obtain ⟨a, rfl⟩ := hz
  ext w
  simp only [mem_kakeyaLine_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨a + b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b - a, ?_⟩⟩
  · rw [add_smul, ← add_assoc, hb]
  · rw [add_assoc, ← add_smul, add_sub_cancel, hb]

/-- An affine line with zero direction vector degenerates to the singleton `{y}`. -/
theorem kakeyaLine_zero_left (y : Fin n → F) :
    kakeyaLine (0 : Fin n → F) y = {y} := by
  ext z
  simp [eq_comm]

/-- A degenerate affine line with zero direction vector has cardinality `1`. -/
theorem ncard_kakeyaLine_zero (y : Fin n → F) :
    (kakeyaLine (0 : Fin n → F) y).ncard = 1 := by
  rw [kakeyaLine_zero_left, Set.ncard_singleton]

/-- Scalar parameterization `a ↦ y + a • x` of an affine line is injective when `x ≠ 0`. -/
theorem add_smul_injective_of_ne_zero {x : Fin n → F} (hx : x ≠ 0) (y : Fin n → F) :
    Function.Injective (fun a : F ↦ y + a • x) := by
  intro a b hab
  have hsmul : a • x = b • x := add_left_cancel hab
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := Function.ne_iff.mp hx
  have hmul : a * x i = b * x i := congrFun hsmul i
  exact mul_right_cancel₀ hi hmul

end KakeyaLine

section KakeyaLineFintype

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Every affine line in a nonzero direction over a finite field `F` has cardinality
`Fintype.card F`. -/
theorem ncard_kakeyaLine_of_ne_zero {x : Fin n → F} (hx : x ≠ 0) (y : Fin n → F) :
    (kakeyaLine x y).ncard = Fintype.card F := by
  have hrange : Set.range (fun a : F ↦ y + a • x) = kakeyaLine x y := by
    ext z
    simp
  rw [← hrange, Set.ncard_range_of_injective (add_smul_injective_of_ne_zero hx y),
    Nat.card_eq_fintype_card]

/-- Every affine line over a finite field `F` has cardinality at most `Fintype.card F`. -/
theorem ncard_kakeyaLine_le (x y : Fin n → F) :
    (kakeyaLine x y).ncard ≤ Fintype.card F := by
  by_cases hx : x = 0
  · subst hx
    rw [ncard_kakeyaLine_zero]
    exact Fintype.card_pos
  · rw [ncard_kakeyaLine_of_ne_zero hx]

/-- Removing a point on a nonzero-direction affine line leaves `Fintype.card F - 1` points. -/
theorem ncard_kakeyaLine_sdiff_singleton_of_ne_zero {x y v : Fin n → F} (hx : x ≠ 0)
    (hv : v ∈ kakeyaLine x y) :
    (kakeyaLine x y \ {v}).ncard = Fintype.card F - 1 := by
  rw [Set.ncard_sdiff_singleton_of_mem hv, ncard_kakeyaLine_of_ne_zero hx]

end KakeyaLineFintype

/-! ### Local Kakeya sets and minimum size -/

section IsKakeyaSet

variable {F : Type*} [Field F] {n : ℕ}

/-- A set `K ⊆ (Fin n → F)` is a Kakeya set with respect to a single vector `x` if `K` contains an
affine line `kakeyaLine x y` in direction `x`. -/
def IsKakeyaSetWRTVec (K : Set (Fin n → F)) (x : Fin n → F) : Prop :=
  ∃ y : Fin n → F, kakeyaLine x y ⊆ K

/-- Definitional unfolding of `IsKakeyaSetWRTVec`. -/
theorem isKakeyaSetWRTVec_def (K : Set (Fin n → F)) (x : Fin n → F) :
    IsKakeyaSetWRTVec K x = ∃ y : Fin n → F, kakeyaLine x y ⊆ K := by
  rfl

@[simp low, grind =]
theorem isKakeyaSetWRTVec_iff {K : Set (Fin n → F)} {x : Fin n → F} :
    IsKakeyaSetWRTVec K x ↔ ∃ y : Fin n → F, kakeyaLine x y ⊆ K := by
  rfl

/-- Enlarging `K` preserves the Kakeya property with respect to `x`. -/
theorem IsKakeyaSetWRTVec.mono {K₁ K₂ : Set (Fin n → F)} {x : Fin n → F}
    (h : IsKakeyaSetWRTVec K₁ x) (hK : K₁ ⊆ K₂) :
    IsKakeyaSetWRTVec K₂ x := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy.trans hK⟩

/-- Every Kakeya set with respect to any vector `x` is nonempty. -/
theorem IsKakeyaSetWRTVec.nonempty {K : Set (Fin n → F)} {x : Fin n → F}
    (h : IsKakeyaSetWRTVec K x) : K.Nonempty := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy (self_mem_kakeyaLine x y)⟩

/-- Any affine line `kakeyaLine x y` is a Kakeya set with respect to its direction `x`. -/
theorem isKakeyaSetWRTVec_kakeyaLine (x y : Fin n → F) :
    IsKakeyaSetWRTVec (kakeyaLine x y) x :=
  ⟨y, Set.Subset.rfl⟩

/-- The full space `Set.univ` is a Kakeya set with respect to every vector `x`. -/
theorem isKakeyaSetWRTVec_univ (x : Fin n → F) :
    IsKakeyaSetWRTVec (Set.univ : Set (Fin n → F)) x :=
  ⟨0, Set.subset_univ _⟩

@[simp]
theorem isKakeyaSetWRTVec_zero_iff {K : Set (Fin n → F)} :
    IsKakeyaSetWRTVec K (0 : Fin n → F) ↔ K.Nonempty := by
  refine ⟨IsKakeyaSetWRTVec.nonempty, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  rw [kakeyaLine_zero_left]
  exact Set.singleton_subset_iff.mpr hy

/-- A set `K ⊆ (Fin n → F)` is a (local) Kakeya set with respect to a direction set `T` if `K`
contains an affine line in direction `x` for every `x ∈ T`. -/
def IsKakeyaSetWRT (K T : Set (Fin n → F)) : Prop :=
  ∀ x ∈ T, IsKakeyaSetWRTVec K x

/-- Definitional unfolding of `IsKakeyaSetWRT`. -/
theorem isKakeyaSetWRT_def (K T : Set (Fin n → F)) :
    IsKakeyaSetWRT K T = ∀ x ∈ T, IsKakeyaSetWRTVec K x := by
  rfl

@[simp low, grind =]
theorem isKakeyaSetWRT_iff {K T : Set (Fin n → F)} :
    IsKakeyaSetWRT K T ↔ ∀ x ∈ T, IsKakeyaSetWRTVec K x := by
  rfl

@[simp]
theorem isKakeyaSetWRT_empty (K : Set (Fin n → F)) :
    IsKakeyaSetWRT K (∅ : Set (Fin n → F)) := by
  simp [isKakeyaSetWRT_def]

@[simp]
theorem isKakeyaSetWRT_singleton_iff {K : Set (Fin n → F)} {x : Fin n → F} :
    IsKakeyaSetWRT K {x} ↔ IsKakeyaSetWRTVec K x := by
  simp [isKakeyaSetWRT_def]

@[simp]
theorem isKakeyaSetWRT_union_iff {K S T : Set (Fin n → F)} :
    IsKakeyaSetWRT K (S ∪ T) ↔ IsKakeyaSetWRT K S ∧ IsKakeyaSetWRT K T := by
  simp only [isKakeyaSetWRT_def, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨hS, hT⟩ x hx ↦ hx.elim (hS x) (hT x)⟩

/-- Monotonicity of `IsKakeyaSetWRT` in the ambient set `K`. -/
theorem IsKakeyaSetWRT.mono_left {K₁ K₂ T : Set (Fin n → F)}
    (h : IsKakeyaSetWRT K₁ T) (hK : K₁ ⊆ K₂) :
    IsKakeyaSetWRT K₂ T :=
  fun x hx ↦ (h x hx).mono hK

/-- Antitonicity of `IsKakeyaSetWRT` in the direction set `T`. -/
theorem IsKakeyaSetWRT.anti_right {K S T : Set (Fin n → F)}
    (h : IsKakeyaSetWRT K T) (hST : S ⊆ T) :
    IsKakeyaSetWRT K S :=
  fun x hx ↦ h x (hST hx)

/-- The full space `Set.univ` is a Kakeya set with respect to any direction set `T`. -/
theorem isKakeyaSetWRT_univ (T : Set (Fin n → F)) :
    IsKakeyaSetWRT (Set.univ : Set (Fin n → F)) T :=
  fun x _ ↦ isKakeyaSetWRTVec_univ x

/-- A Kakeya set with respect to a nonempty direction set `T` must be nonempty. -/
theorem IsKakeyaSetWRT.nonempty_of_nonempty {K T : Set (Fin n → F)}
    (h : IsKakeyaSetWRT K T) (hT : T.Nonempty) :
    K.Nonempty := by
  obtain ⟨x, hx⟩ := hT
  exact (h x hx).nonempty

/-- Adjoining `0` to a nonempty direction set `T` does not alter the Kakeya condition. -/
theorem isKakeyaSetWRT_insert_zero_iff {K T : Set (Fin n → F)} (hT : T.Nonempty) :
    IsKakeyaSetWRT K (insert (0 : Fin n → F) T) ↔ IsKakeyaSetWRT K T := by
  refine ⟨fun h ↦ h.anti_right (Set.subset_insert 0 T), fun h x hx ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxT
  · exact isKakeyaSetWRTVec_zero_iff.mpr (h.nonempty_of_nonempty hT)
  · exact h x hxT

end IsKakeyaSet

/-- The minimum cardinality `θ(T)` of a Kakeya set in `Fin n → F` with respect to `T`. -/
noncomputable def minKakeyaSize {F : Type*} [Field F] [Finite F] {n : ℕ}
    (T : Set (Fin n → F)) : ℕ :=
  sInf {k : ℕ | ∃ K : Set (Fin n → F), IsKakeyaSetWRT K T ∧ (Set.toFinite K).toFinset.card = k}

section MinKakeyaSizeFinite

variable {F : Type*} [Field F] [Finite F] {n : ℕ}

/-- Definitional unfolding of `minKakeyaSize`. -/
theorem minKakeyaSize_def (T : Set (Fin n → F)) :
    minKakeyaSize T = sInf {k : ℕ | ∃ K : Set (Fin n → F), IsKakeyaSetWRT K T ∧ K.ncard = k} := by
  simp_rw [minKakeyaSize, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- There always exists a Kakeya set `K` with respect to `T` achieving `minKakeyaSize T`. -/
theorem exists_isKakeyaSetWRT_ncard_eq_minKakeyaSize (T : Set (Fin n → F)) :
    ∃ K : Set (Fin n → F), IsKakeyaSetWRT K T ∧ K.ncard = minKakeyaSize T := by
  rw [minKakeyaSize_def]
  have hne : {k : ℕ | ∃ K : Set (Fin n → F), IsKakeyaSetWRT K T ∧ K.ncard = k}.Nonempty :=
    ⟨(Set.univ : Set (Fin n → F)).ncard, Set.univ, isKakeyaSetWRT_univ T, rfl⟩
  exact Nat.sInf_mem hne

/-- Every Kakeya set `K` with respect to `T` has cardinality at least `minKakeyaSize T`. -/
theorem minKakeyaSize_le_ncard_of_isKakeyaSetWRT {K T : Set (Fin n → F)}
    (h : IsKakeyaSetWRT K T) :
    minKakeyaSize T ≤ K.ncard := by
  rw [minKakeyaSize_def]
  exact Nat.sInf_le ⟨K, h, rfl⟩

/-- A natural number `m` is a lower bound for `minKakeyaSize T` if and only if `m ≤ K.ncard` for
every Kakeya set `K` with respect to `T`. -/
theorem le_minKakeyaSize_iff {T : Set (Fin n → F)} {m : ℕ} :
    m ≤ minKakeyaSize T ↔ ∀ K : Set (Fin n → F), IsKakeyaSetWRT K T → m ≤ K.ncard := by
  refine ⟨fun hm K hK ↦ hm.trans (minKakeyaSize_le_ncard_of_isKakeyaSetWRT hK), fun h ↦ ?_⟩
  obtain ⟨K, hK, hcard⟩ := exists_isKakeyaSetWRT_ncard_eq_minKakeyaSize T
  exact hcard ▸ h K hK

@[simp]
theorem minKakeyaSize_empty :
    minKakeyaSize (∅ : Set (Fin n → F)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (minKakeyaSize_le_ncard_of_isKakeyaSetWRT (isKakeyaSetWRT_empty ∅)).trans_eq
    (Set.ncard_empty _)

/-- Monotonicity of `minKakeyaSize` with respect to inclusion of direction sets. -/
theorem minKakeyaSize_mono {S T : Set (Fin n → F)} (hST : S ⊆ T) :
    minKakeyaSize S ≤ minKakeyaSize T := by
  obtain ⟨K, hK, hcard⟩ := exists_isKakeyaSetWRT_ncard_eq_minKakeyaSize T
  exact hcard ▸ minKakeyaSize_le_ncard_of_isKakeyaSetWRT (hK.anti_right hST)

/-- For any nonempty direction set `T`, every Kakeya set with respect to `T` is nonempty, so
`1 ≤ minKakeyaSize T`. -/
theorem minKakeyaSize_pos_of_nonempty {T : Set (Fin n → F)} (hT : T.Nonempty) :
    1 ≤ minKakeyaSize T := by
  rw [le_minKakeyaSize_iff]
  intro K hK
  exact (hK.nonempty_of_nonempty hT).ncard_pos

@[simp]
theorem minKakeyaSize_singleton_zero :
    minKakeyaSize {(0 : Fin n → F)} = 1 := by
  apply le_antisymm
  · have h0 : IsKakeyaSetWRT {(0 : Fin n → F)} {(0 : Fin n → F)} := by
      rw [isKakeyaSetWRT_singleton_iff, isKakeyaSetWRTVec_zero_iff]
      exact Set.singleton_nonempty 0
    exact (minKakeyaSize_le_ncard_of_isKakeyaSetWRT h0).trans_eq (Set.ncard_singleton 0)
  · exact minKakeyaSize_pos_of_nonempty (Set.singleton_nonempty 0)

/-- Adjoining `0` to a nonempty direction set `T` preserves `minKakeyaSize`. -/
theorem minKakeyaSize_insert_zero_of_nonempty {T : Set (Fin n → F)} (hT : T.Nonempty) :
    minKakeyaSize (insert (0 : Fin n → F) T) = minKakeyaSize T := by
  simp_rw [minKakeyaSize_def, isKakeyaSetWRT_insert_zero_iff hT]

/-- Any minimal-cardinality Kakeya set `K` with respect to `N` equals an indexed union
`⋃ x ∈ N, kakeyaLine x (y x)` of affine lines contained in `K`. -/
theorem eq_biUnion_of_isKakeyaSetWRT_of_ncard_eq {K N : Set (Fin n → F)}
    (hKN : IsKakeyaSetWRT K N) (hmin : K.ncard = minKakeyaSize N) :
    ∃ y : (Fin n → F) → (Fin n → F), K = ⋃ x ∈ N, kakeyaLine x (y x) := by
  classical
  let y : (Fin n → F) → (Fin n → F) := fun x ↦ if hx : x ∈ N then (hKN x hx).choose else 0
  have hy_sub : ∀ x ∈ N, kakeyaLine x (y x) ⊆ K := by
    intro x hx
    simp only [y, hx, ↓reduceDIte]
    exact (hKN x hx).choose_spec
  let U : Set (Fin n → F) := ⋃ x ∈ N, kakeyaLine x (y x)
  have hUK : U ⊆ K := Set.iUnion₂_subset hy_sub
  have hUN : IsKakeyaSetWRT U N := fun x hx ↦ ⟨y x, fun z hz ↦ Set.mem_biUnion hx hz⟩
  have hle : K.ncard ≤ U.ncard := by
    rw [hmin]
    exact minKakeyaSize_le_ncard_of_isKakeyaSetWRT hUN
  exact ⟨y, (Set.eq_of_subset_of_ncard_le hUK hle).symm⟩

/-- For any direction set `N`, there exist a minimal Kakeya set `K` with respect to `N` and base
points `y : (Fin n → F) → (Fin n → F)` such that `K.ncard = minKakeyaSize N` and
`K = ⋃ x ∈ N, kakeyaLine x (y x)`. -/
theorem exists_minimal_kakeyaSet_eq_biUnion (N : Set (Fin n → F)) :
    ∃ (K : Set (Fin n → F)) (y : (Fin n → F) → (Fin n → F)),
      IsKakeyaSetWRT K N ∧ K.ncard = minKakeyaSize N ∧ K = ⋃ x ∈ N, kakeyaLine x (y x) := by
  obtain ⟨K, hKN, hmin⟩ := exists_isKakeyaSetWRT_ncard_eq_minKakeyaSize N
  obtain ⟨y, hKeq⟩ := eq_biUnion_of_isKakeyaSetWRT_of_ncard_eq hKN hmin
  exact ⟨K, y, hKN, hmin, hKeq⟩

end MinKakeyaSizeFinite

section MinKakeyaSizeFintype

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- The minimum Kakeya set size is bounded above by the ambient cardinality `Fintype.card F ^ n`. -/
theorem minKakeyaSize_le_card_pow (T : Set (Fin n → F)) :
    minKakeyaSize T ≤ Fintype.card F ^ n :=
  (minKakeyaSize_le_ncard_of_isKakeyaSetWRT (isKakeyaSetWRT_univ T)).trans_eq ncard_univ_pi

/-- The minimum size of a Kakeya set with respect to a single nonzero vector is `Fintype.card F`. -/
theorem minKakeyaSize_singleton_of_ne_zero {x : Fin n → F} (hx : x ≠ 0) :
    minKakeyaSize {x} = Fintype.card F := by
  apply le_antisymm
  · have hline : IsKakeyaSetWRT (kakeyaLine x 0) {x} :=
      isKakeyaSetWRT_singleton_iff.mpr (isKakeyaSetWRTVec_kakeyaLine x 0)
    exact (minKakeyaSize_le_ncard_of_isKakeyaSetWRT hline).trans_eq
      (ncard_kakeyaLine_of_ne_zero hx 0)
  · rw [le_minKakeyaSize_iff]
    intro K hK
    obtain ⟨y, hy⟩ := isKakeyaSetWRT_singleton_iff.mp hK
    rw [← ncard_kakeyaLine_of_ne_zero hx y]
    exact Set.ncard_le_ncard hy

end MinKakeyaSizeFintype

/-! ### Nonzero scalar equivalence, scale-closed sets, and projective direction count -/

section VecEquiv

variable {F : Type*} [Field F] {n : ℕ}

/-- Two vectors `x₁, x₂ : Fin n → F` are scalar-equivalent if `x₁ = a • x₂` for some `a ≠ 0`. -/
def VecEquiv (x₁ x₂ : Fin n → F) : Prop :=
  ∃ a : F, a ≠ 0 ∧ x₁ = a • x₂

/-- Definitional unfolding of `VecEquiv`. -/
theorem vecEquiv_def (x₁ x₂ : Fin n → F) :
    VecEquiv x₁ x₂ = ∃ a : F, a ≠ 0 ∧ x₁ = a • x₂ := by
  rfl

@[simp low, grind =]
theorem vecEquiv_iff {x₁ x₂ : Fin n → F} :
    VecEquiv x₁ x₂ ↔ ∃ a : F, a ≠ 0 ∧ x₁ = a • x₂ := by
  rfl

/-- Reflexivity of `VecEquiv` (`a = 1`). -/
theorem vecEquiv_refl (x : Fin n → F) : VecEquiv x x :=
  ⟨1, one_ne_zero, (one_smul F x).symm⟩

/-- Symmetry of `VecEquiv` (`a⁻¹`). -/
theorem VecEquiv.symm {x₁ x₂ : Fin n → F} (h : VecEquiv x₁ x₂) : VecEquiv x₂ x₁ := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a⁻¹, inv_ne_zero ha, (inv_smul_smul₀ ha x₂).symm⟩

/-- Transitivity of `VecEquiv`. -/
theorem VecEquiv.trans {x₁ x₂ x₃ : Fin n → F}
    (h₁₂ : VecEquiv x₁ x₂) (h₂₃ : VecEquiv x₂ x₃) :
    VecEquiv x₁ x₃ := by
  obtain ⟨a, ha, rfl⟩ := h₁₂
  obtain ⟨b, hb, rfl⟩ := h₂₃
  exact ⟨a * b, mul_ne_zero ha hb, smul_smul a b x₃⟩

/-- The setoid on `Fin n → F` induced by nonzero scalar equivalence `VecEquiv`. -/
def vecEquivSetoid : Setoid (Fin n → F) :=
  ⟨VecEquiv, ⟨vecEquiv_refl, VecEquiv.symm, VecEquiv.trans⟩⟩

/-- Two vectors have equal `vecEquivSetoid` quotient classes iff they satisfy `VecEquiv`. -/
theorem quotient_mk_vecEquivSetoid_eq_iff {x₁ x₂ : Fin n → F} :
    Quotient.mk vecEquivSetoid x₁ = Quotient.mk vecEquivSetoid x₂ ↔ VecEquiv x₁ x₂ :=
  Quotient.eq

@[simp]
theorem vecEquiv_zero_right_iff {x : Fin n → F} :
    VecEquiv x (0 : Fin n → F) ↔ x = 0 := by
  refine ⟨fun ⟨_, _, hx⟩ ↦ by simpa using hx, ?_⟩
  rintro rfl
  exact vecEquiv_refl 0

@[simp]
theorem vecEquiv_zero_left_iff {x : Fin n → F} :
    VecEquiv (0 : Fin n → F) x ↔ x = 0 := by
  refine ⟨fun h ↦ vecEquiv_zero_right_iff.mp h.symm, ?_⟩
  rintro rfl
  exact vecEquiv_refl 0

/-- Scalar-equivalent vectors are simultaneously nonzero or zero. -/
theorem VecEquiv.ne_zero_iff {x₁ x₂ : Fin n → F} (h : VecEquiv x₁ x₂) :
    x₁ ≠ 0 ↔ x₂ ≠ 0 :=
  not_congr ⟨fun hx₁ ↦ vecEquiv_zero_left_iff.mp (hx₁ ▸ h),
    fun hx₂ ↦ vecEquiv_zero_right_iff.mp (hx₂ ▸ h)⟩

/-- Scalar-equivalent direction vectors span the same affine line through any base point `y`. -/
theorem VecEquiv.kakeyaLine_eq {x₁ x₂ : Fin n → F} (h : VecEquiv x₁ x₂) (y : Fin n → F) :
    kakeyaLine x₁ y = kakeyaLine x₂ y := by
  obtain ⟨a, ha, rfl⟩ := h
  ext z
  simp only [mem_kakeyaLine_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b * a, by rwa [mul_smul]⟩,
    fun ⟨b, hb⟩ ↦ ⟨b * a⁻¹, by rwa [mul_smul, inv_smul_smul₀ ha]⟩⟩

/-- Scalar-equivalent vectors impose identical single-direction Kakeya conditions on any set `K`. -/
theorem VecEquiv.isKakeyaSetWRTVec_iff {x₁ x₂ : Fin n → F} (h : VecEquiv x₁ x₂)
    {K : Set (Fin n → F)} :
    IsKakeyaSetWRTVec K x₁ ↔ IsKakeyaSetWRTVec K x₂ := by
  simp_rw [isKakeyaSetWRTVec_def, h.kakeyaLine_eq]

/-- The nonzero scalar equivalence class `{z | VecEquiv z x}` of `x : Fin n → F`. -/
def vecEquivClass (x : Fin n → F) : Set (Fin n → F) :=
  {z | VecEquiv z x}

/-- Definitional unfolding of `vecEquivClass`. -/
theorem vecEquivClass_def (x : Fin n → F) :
    vecEquivClass x = {z | VecEquiv z x} := by
  rfl

@[simp, grind =]
theorem mem_vecEquivClass_iff {x z : Fin n → F} :
    z ∈ vecEquivClass x ↔ VecEquiv z x := by
  rfl

/-- Every vector belongs to its own `vecEquivClass`. -/
theorem self_mem_vecEquivClass (x : Fin n → F) : x ∈ vecEquivClass x :=
  vecEquiv_refl x

/-- Two scalar equivalence classes coincide if and only if their generators satisfy `VecEquiv`. -/
theorem vecEquivClass_eq_iff {x y : Fin n → F} :
    vecEquivClass x = vecEquivClass y ↔ VecEquiv x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : x ∈ vecEquivClass x := self_mem_vecEquivClass x
    rwa [h, mem_vecEquivClass_iff] at hx
  · ext z
    exact ⟨fun hz ↦ hz.trans h, fun hz ↦ hz.trans h.symm⟩

/-- Equivalence classes of non-equivalent vectors are disjoint. -/
theorem disjoint_vecEquivClass_of_not_vecEquiv {x y : Fin n → F} (h : ¬ VecEquiv x y) :
    Disjoint (vecEquivClass x) (vecEquivClass y) :=
  Set.disjoint_left.mpr fun _ hzx hzy ↦ h (hzx.symm.trans hzy)

/-- The scalar equivalence class of `0` is the singleton `{0}`. -/
theorem vecEquivClass_zero : vecEquivClass (0 : Fin n → F) = {0} := by
  ext z
  simp

/-- The scalar equivalence class of `0` has cardinality `1`. -/
theorem ncard_vecEquivClass_zero :
    (vecEquivClass (0 : Fin n → F)).ncard = 1 := by
  rw [vecEquivClass_zero, Set.ncard_singleton]

/-- A subset `T ⊆ (Fin n → F)` is scale-closed if `a • x ∈ T` whenever `x ∈ T` and `a ≠ 0`. -/
def IsScaleClosed (T : Set (Fin n → F)) : Prop :=
  ∀ x ∈ T, ∀ a : F, a ≠ 0 → a • x ∈ T

/-- Definitional unfolding of `IsScaleClosed`. -/
theorem isScaleClosed_def (T : Set (Fin n → F)) :
    IsScaleClosed T = ∀ x ∈ T, ∀ a : F, a ≠ 0 → a • x ∈ T := by
  rfl

@[simp, grind =]
theorem isScaleClosed_iff {T : Set (Fin n → F)} :
    IsScaleClosed T ↔ ∀ x ∈ T, ∀ a : F, a ≠ 0 → a • x ∈ T := by
  rfl

/-- The empty set is scale-closed. -/
theorem isScaleClosed_empty : IsScaleClosed (∅ : Set (Fin n → F)) := by
  simp

/-- The full space `Set.univ` is scale-closed. -/
theorem isScaleClosed_univ : IsScaleClosed (Set.univ : Set (Fin n → F)) := by
  simp

/-- Removing `0` from a scale-closed set preserves scale-closure. -/
theorem IsScaleClosed.diff_singleton_zero {T : Set (Fin n → F)} (hT : IsScaleClosed T) :
    IsScaleClosed (T \ {(0 : Fin n → F)}) := by
  intro x hx a ha
  refine ⟨hT x hx.1 a ha, Set.mem_singleton_iff.not.mpr fun hax ↦ hx.2 ?_⟩
  rw [Set.mem_singleton_iff, ← inv_smul_smul₀ ha x, hax, smul_zero]

/-- The set of all nonzero vectors `Set.univ \ {0}` is scale-closed. -/
theorem isScaleClosed_univ_diff_zero :
    IsScaleClosed (Set.univ \ {(0 : Fin n → F)}) :=
  isScaleClosed_univ.diff_singleton_zero

/-- A scale-closed set contains the entire `vecEquivClass` of each of its elements. -/
theorem IsScaleClosed.vecEquivClass_subset {T : Set (Fin n → F)} (hT : IsScaleClosed T)
    {x : Fin n → F} (hx : x ∈ T) :
    vecEquivClass x ⊆ T := by
  rintro z ⟨a, ha, rfl⟩
  exact hT x hx a ha

/-- Replacing `T` by a subset `N ⊆ T \ {0}` that covers `T \ {0}` up to `VecEquiv` preserves
`IsKakeyaSetWRT` provided either `0 ∉ T` or `N` is nonempty. -/
theorem isKakeyaSetWRT_iff_of_representatives {K T N : Set (Fin n → F)}
    (hNT : N ⊆ T \ {0}) (hcov : ∀ x ∈ T \ {0}, ∃ z ∈ N, VecEquiv x z)
    (h0 : (0 : Fin n → F) ∉ T ∨ N.Nonempty) :
    IsKakeyaSetWRT K T ↔ IsKakeyaSetWRT K N := by
  refine ⟨fun hKT ↦ hKT.anti_right (hNT.trans Set.sdiff_subset), fun hKN x hxT ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rcases h0 with h0T | hNne
    · exact (h0T hxT).elim
    · exact isKakeyaSetWRTVec_zero_iff.mpr (hKN.nonempty_of_nonempty hNne)
  · obtain ⟨z, hzN, hxz⟩ := hcov x ⟨hxT, hx0⟩
    exact hxz.isKakeyaSetWRTVec_iff.mpr (hKN z hzN)

end VecEquiv

/-- The number of projective direction classes in `(Fin n → F) \ {0}` represented by `T`. -/
noncomputable def directionCount {F : Type*} [Field F] [Finite F] {n : ℕ}
    (T : Set (Fin n → F)) : ℕ :=
  (Set.toFinite (Quotient.mk (vecEquivSetoid (F := F) (n := n)) '' (T \ {0}))).toFinset.card

section DirectionCountFinite

variable {F : Type*} [Field F] [Finite F] {n : ℕ}

/-- Definitional unfolding of `directionCount`. -/
theorem directionCount_def (T : Set (Fin n → F)) :
    directionCount T = (Quotient.mk (vecEquivSetoid (F := F) (n := n)) '' (T \ {0})).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

@[simp]
theorem directionCount_empty :
    directionCount (∅ : Set (Fin n → F)) = 0 := by
  simp [directionCount_def]

@[simp]
theorem directionCount_singleton_zero :
    directionCount {(0 : Fin n → F)} = 0 := by
  simp [directionCount_def]

/-- Removing `0` from `T` does not change `directionCount T`. -/
theorem directionCount_diff_zero_eq (T : Set (Fin n → F)) :
    directionCount (T \ {(0 : Fin n → F)}) = directionCount T := by
  rw [directionCount_def, directionCount_def]
  congr 2
  ext x
  simp

/-- `directionCount T` is positive if and only if `T` contains at least one nonzero vector. -/
theorem directionCount_pos_iff {T : Set (Fin n → F)} :
    0 < directionCount T ↔ (T \ {(0 : Fin n → F)}).Nonempty := by
  rw [directionCount_def, Set.ncard_pos ((Set.toFinite (T \ {0})).image _), Set.image_nonempty]

/-- Monotonicity of `directionCount` under set inclusion. -/
theorem directionCount_mono {S T : Set (Fin n → F)} (hST : S ⊆ T) :
    directionCount S ≤ directionCount T := by
  rw [directionCount_def, directionCount_def]
  exact Set.ncard_le_ncard (Set.image_mono (fun _ hx ↦ ⟨hST hx.1, hx.2⟩))
    ((Set.toFinite (T \ {0})).image _)

/-- For a subset `N` of nonzero pairwise non-equivalent vectors, `directionCount N = N.ncard`. -/
theorem directionCount_eq_ncard_of_pairwise_not_vecEquiv {N : Set (Fin n → F)}
    (h0 : (0 : Fin n → F) ∉ N) (hPair : N.Pairwise (fun x y ↦ ¬ VecEquiv x y)) :
    directionCount N = N.ncard := by
  rw [directionCount_def, Set.sdiff_singleton_eq_self h0]
  refine Set.InjOn.ncard_image (fun x hx y hy hxy ↦ ?_)
  by_contra hne
  exact hPair hx hy hne (quotient_mk_vecEquivSetoid_eq_iff.mp hxy)

/-- Every direction set `T` admits a subset `N ⊆ T \ {0}` of pairwise non-equivalent nonzero
representatives of cardinality `directionCount T` covering `T \ {0}` up to `VecEquiv`. -/
theorem exists_representatives_eq_directionCount (T : Set (Fin n → F)) :
    ∃ N ⊆ T \ {(0 : Fin n → F)}, (0 : Fin n → F) ∉ N ∧
      N.Pairwise (fun x y ↦ ¬ VecEquiv x y) ∧
      N.ncard = directionCount T ∧
      ∀ x ∈ T \ {(0 : Fin n → F)}, ∃ z ∈ N, VecEquiv x z := by
  classical
  let q : (Fin n → F) → Quotient (vecEquivSetoid (F := F) (n := n)) := Quotient.mk vecEquivSetoid
  let Q : Set (Quotient (vecEquivSetoid (F := F) (n := n))) := q '' (T \ {0})
  let f : Q → Fin n → F := fun c ↦ c.2.choose
  have hf_mem : ∀ c : Q, f c ∈ T \ {0} := fun c ↦ c.2.choose_spec.1
  have hf_eq : ∀ c : Q, q (f c) = c.1 := fun c ↦ c.2.choose_spec.2
  let N : Set (Fin n → F) := Set.range f
  have hNT : N ⊆ T \ {0} := by
    rintro _ ⟨c, rfl⟩
    exact hf_mem c
  have h0N : (0 : Fin n → F) ∉ N := fun h0 ↦ (hNT h0).2 rfl
  have hPair : N.Pairwise (fun x y ↦ ¬ VecEquiv x y) := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne heq
    apply hne
    have hc : c₁ = c₂ := Subtype.ext <| by
      rw [← hf_eq c₁, ← hf_eq c₂]
      exact quotient_mk_vecEquivSetoid_eq_iff.mpr heq
    rw [hc]
  have hqN : q '' N = Q := by
    ext u
    simp only [N, Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine ⟨?_, fun hu ↦ ⟨⟨u, hu⟩, hf_eq ⟨u, hu⟩⟩⟩
    rintro ⟨c, rfl⟩
    rw [hf_eq c]
    exact c.2
  have hNcard : N.ncard = directionCount T := by
    rw [← directionCount_eq_ncard_of_pairwise_not_vecEquiv h0N hPair, directionCount_def,
      directionCount_def, Set.sdiff_singleton_eq_self h0N]
    exact congrArg Set.ncard hqN
  have hcov : ∀ x ∈ T \ {(0 : Fin n → F)}, ∃ z ∈ N, VecEquiv x z := by
    intro x hx
    let c : Q := ⟨q x, ⟨x, hx, rfl⟩⟩
    refine ⟨f c, ⟨c, rfl⟩, quotient_mk_vecEquivSetoid_eq_iff.mp ?_⟩
    exact (hf_eq c).symm
  exact ⟨N, hNT, h0N, hPair, hNcard, hcov⟩

/-- Replacing `T` by a representative subset `N ⊆ T \ {0}` covering `T \ {0}` up to `VecEquiv`
preserves `minKakeyaSize` whenever `0 ∉ T` or `N.Nonempty`. -/
theorem minKakeyaSize_eq_of_representatives {T N : Set (Fin n → F)}
    (hNT : N ⊆ T \ {0}) (hcov : ∀ x ∈ T \ {0}, ∃ z ∈ N, VecEquiv x z)
    (h0 : (0 : Fin n → F) ∉ T ∨ N.Nonempty) :
    minKakeyaSize T = minKakeyaSize N := by
  simp_rw [minKakeyaSize_def, isKakeyaSetWRT_iff_of_representatives hNT hcov h0]

end DirectionCountFinite

section DirectionCountFintype

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Every nonzero vector has exactly `Fintype.card F - 1` nonzero scalar multiples. -/
theorem ncard_vecEquivClass_of_ne_zero {x : Fin n → F} (hx : x ≠ 0) :
    (vecEquivClass x).ncard = Fintype.card F - 1 := by
  have himg : (fun a : F ↦ a • x) '' (Set.univ \ {(0 : F)}) = vecEquivClass x := by
    ext z
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      mem_vecEquivClass_iff, vecEquiv_iff]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax.symm⟩, fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax.symm⟩⟩
  have hinj : Function.Injective (fun a : F ↦ a • x) := by
    simpa using add_smul_injective_of_ne_zero hx 0
  rw [← himg, Set.ncard_image_of_injective _ hinj,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (0 : F)), Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Every scalar equivalence class in `Fin n → F` (including `{0}`) has cardinality at most
`Fintype.card F - 1`. -/
theorem ncard_vecEquivClass_le (x : Fin n → F) :
    (vecEquivClass x).ncard ≤ Fintype.card F - 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [ncard_vecEquivClass_zero]
    exact Nat.le_sub_one_of_lt Fintype.one_lt_card
  · rw [ncard_vecEquivClass_of_ne_zero hx]

private lemma finsum_const_nat {α : Type*} (s : Set α) (hs : s.Finite) (c : ℕ) :
    (∑ᶠ _ ∈ s, c) = s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, smul_eq_mul,
    Set.ncard_eq_toFinset_card s hs]

/-- For any set `T`, the number of nonzero vectors in `T` is at most
`directionCount T * (Fintype.card F - 1)`. -/
theorem ncard_sdiff_zero_le_directionCount_mul (T : Set (Fin n → F)) :
    (T \ {(0 : Fin n → F)}).ncard ≤ directionCount T * (Fintype.card F - 1) := by
  obtain ⟨N, _, h0N, _, hNcard, hcov⟩ := exists_representatives_eq_directionCount T
  have hsub : T \ {(0 : Fin n → F)} ⊆ ⋃ z ∈ N, vecEquivClass z := by
    intro x hx
    obtain ⟨z, hzN, hxz⟩ := hcov x hx
    exact Set.mem_biUnion hzN hxz
  calc
    (T \ {(0 : Fin n → F)}).ncard ≤ (⋃ z ∈ N, vecEquivClass z).ncard := Set.ncard_le_ncard hsub
    _ ≤ ∑ᶠ z ∈ N, (vecEquivClass z).ncard := N.toFinite.ncard_biUnion_le _
    _ = ∑ᶠ _ ∈ N, (Fintype.card F - 1) := by
      refine finsum_mem_congr rfl (fun z hzN ↦ ncard_vecEquivClass_of_ne_zero ?_)
      exact fun hz0 ↦ h0N (hz0 ▸ hzN)
    _ = directionCount T * (Fintype.card F - 1) := by
      rw [finsum_const_nat N N.toFinite, hNcard]

/-- A scale-closed subset `T` not containing `0` has cardinality
`directionCount T * (Fintype.card F - 1)`. -/
theorem ncard_eq_directionCount_mul_of_isScaleClosed {T : Set (Fin n → F)}
    (hT : IsScaleClosed T) (h0 : (0 : Fin n → F) ∉ T) :
    T.ncard = directionCount T * (Fintype.card F - 1) := by
  obtain ⟨N, hNT, h0N, hPair, hNcard, hcov⟩ := exists_representatives_eq_directionCount T
  have hTeq : T = ⋃ z ∈ N, vecEquivClass z := by
    apply Set.Subset.antisymm
    · intro x hxT
      obtain ⟨z, hzN, hxz⟩ := hcov x ⟨hxT, fun hx0 ↦ h0 (hx0 ▸ hxT)⟩
      exact Set.mem_biUnion hzN hxz
    · refine Set.iUnion₂_subset (fun z hzN ↦ hT.vecEquivClass_subset (hNT hzN).1)
  have hdisj : N.PairwiseDisjoint vecEquivClass :=
    fun x hx y hy hxy ↦ disjoint_vecEquivClass_of_not_vecEquiv (hPair hx hy hxy)
  have hcongr : (∑ᶠ z ∈ N, (vecEquivClass z).ncard) = ∑ᶠ _ ∈ N, (Fintype.card F - 1) :=
    finsum_mem_congr rfl (fun z hzN ↦ ncard_vecEquivClass_of_ne_zero (fun hz0 ↦ h0N (hz0 ▸ hzN)))
  calc
    T.ncard = (⋃ z ∈ N, vecEquivClass z).ncard := congrArg Set.ncard hTeq
    _ = ∑ᶠ z ∈ N, (vecEquivClass z).ncard :=
      N.toFinite.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj
    _ = ∑ᶠ _ ∈ N, (Fintype.card F - 1) := hcongr
    _ = directionCount T * (Fintype.card F - 1) := by
      rw [finsum_const_nat N N.toFinite, hNcard]

/-- The cardinality of a scale-closed subset `T` avoiding `0` is divisible by
`Fintype.card F - 1`. -/
theorem card_sub_one_dvd_ncard_of_isScaleClosed {T : Set (Fin n → F)}
    (hT : IsScaleClosed T) (h0 : (0 : Fin n → F) ∉ T) :
    (Fintype.card F - 1) ∣ T.ncard :=
  ⟨directionCount T, by
    rw [ncard_eq_directionCount_mul_of_isScaleClosed hT h0, mul_comm]⟩

/-- For a scale-closed subset `T` avoiding `0`,
`directionCount T = T.ncard / (Fintype.card F - 1)`. -/
theorem directionCount_eq_ncard_div_of_isScaleClosed {T : Set (Fin n → F)}
    (hT : IsScaleClosed T) (h0 : (0 : Fin n → F) ∉ T) :
    directionCount T = T.ncard / (Fintype.card F - 1) := by
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [ncard_eq_directionCount_mul_of_isScaleClosed hT h0, Nat.mul_div_cancel _ hpos]

/-- Product identity
`directionCount (Set.univ \ {0}) * (Fintype.card F - 1) = Fintype.card F ^ n - 1`
for the full nonzero space. -/
theorem directionCount_univ_diff_zero_mul :
    directionCount (Set.univ \ {(0 : Fin n → F)}) * (Fintype.card F - 1) =
      Fintype.card F ^ n - 1 := by
  have h0 : (0 : Fin n → F) ∉ (Set.univ \ {(0 : Fin n → F)}) := by simp
  rw [← ncard_eq_directionCount_mul_of_isScaleClosed isScaleClosed_univ_diff_zero h0,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (0 : Fin n → F)), ncard_univ_pi]

/-- Projective direction count `(Fintype.card F ^ n - 1) / (Fintype.card F - 1)` of the full
nonzero vector space `Set.univ \ {0}`. -/
theorem directionCount_univ_diff_zero :
    directionCount (Set.univ \ {(0 : Fin n → F)}) =
      (Fintype.card F ^ n - 1) / (Fintype.card F - 1) := by
  have h0 : (0 : Fin n → F) ∉ (Set.univ \ {(0 : Fin n → F)}) := by simp
  rw [directionCount_eq_ncard_div_of_isScaleClosed isScaleClosed_univ_diff_zero h0,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (0 : Fin n → F)), ncard_univ_pi]

/-! ### Greedy direction extraction, minimal union form, and pairwise line intersection -/

/-- Greedy extraction: if `M * (Fintype.card F - 1) ≤ T.ncard`, then `T` contains a subset `N` of
cardinality `M` whose elements are pairwise non-equivalent under `VecEquiv`. -/
theorem exists_subset_pairwise_not_vecEquiv {T : Set (Fin n → F)} {M : ℕ} :
    M * (Fintype.card F - 1) ≤ T.ncard →
      ∃ N ⊆ T, N.ncard = M ∧ N.Pairwise (fun x y ↦ ¬ VecEquiv x y) := by
  induction M generalizing T with
  | zero =>
    intro _
    exact ⟨∅, Set.empty_subset T, Set.ncard_empty _, Set.pairwise_empty _⟩
  | succ M ih =>
    intro hM
    have hq : 1 ≤ Fintype.card F - 1 := Nat.le_sub_one_of_lt Fintype.one_lt_card
    have hTpos : 0 < T.ncard := by
      have h1 : 1 ≤ (M + 1) * (Fintype.card F - 1) :=
        le_trans hq (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 hM)
    obtain ⟨x, hxT⟩ := Set.nonempty_of_ncard_ne_zero hTpos.ne'
    let T' : Set (Fin n → F) := T \ vecEquivClass x
    have hsplit : (T ∩ vecEquivClass x).ncard + T'.ncard = T.ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard T (vecEquivClass x)
    have hinter : (T ∩ vecEquivClass x).ncard ≤ Fintype.card F - 1 :=
      (Set.ncard_le_ncard Set.inter_subset_right).trans (ncard_vecEquivClass_le x)
    have hM' : M * (Fintype.card F - 1) ≤ T'.ncard := by
      have hsum : M * (Fintype.card F - 1) + (Fintype.card F - 1) ≤
          (Fintype.card F - 1) + T'.ncard := by
        calc
          M * (Fintype.card F - 1) + (Fintype.card F - 1)
            = (M + 1) * (Fintype.card F - 1) := by rw [Nat.succ_mul]
          _ ≤ T.ncard := hM
          _ = (T ∩ vecEquivClass x).ncard + T'.ncard := hsplit.symm
          _ ≤ (Fintype.card F - 1) + T'.ncard := Nat.add_le_add_right hinter _
      rw [Nat.add_comm (Fintype.card F - 1) T'.ncard] at hsum
      exact Nat.le_of_add_le_add_right hsum
    obtain ⟨N', hN'T', hN'card, hN'pair⟩ := ih hM'
    have hxN' : x ∉ N' := fun hx' ↦ (hN'T' hx').2 (self_mem_vecEquivClass x)
    refine ⟨insert x N', Set.insert_subset hxT (hN'T'.trans Set.sdiff_subset), ?_, ?_⟩
    · rw [Set.ncard_insert_of_notMem hxN', hN'card]
    · refine hN'pair.insert (fun y hy _ ↦ ?_)
      have hyx : ¬ VecEquiv y x := (hN'T' hy).2
      exact ⟨fun hxy ↦ hyx hxy.symm, hyx⟩

/-- If `M * (Fintype.card F - 1) ≤ T.ncard` and either `0 ∉ T` or `3 ≤ Fintype.card F`, then `T`
meets at least `M` nonzero projective direction classes (`M ≤ directionCount T`). -/
theorem le_directionCount_of_mul_le_ncard {T : Set (Fin n → F)} {M : ℕ}
    (hM : M * (Fintype.card F - 1) ≤ T.ncard)
    (h0 : (0 : Fin n → F) ∉ T ∨ 3 ≤ Fintype.card F) :
    M ≤ directionCount T := by
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hcov_le := ncard_sdiff_zero_le_directionCount_mul T
  rcases h0 with h0T | hq3
  · rw [Set.sdiff_singleton_eq_self h0T] at hcov_le
    exact Nat.le_of_mul_le_mul_right (hM.trans hcov_le) hpos
  · have hT_le : T.ncard ≤ directionCount T * (Fintype.card F - 1) + 1 := by
      calc
        T.ncard ≤ (insert (0 : Fin n → F) (T \ {(0 : Fin n → F)})).ncard := by
          refine Set.ncard_le_ncard (fun x hx ↦ ?_)
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · exact Or.inr ⟨hx, hx0⟩
        _ ≤ (T \ {(0 : Fin n → F)}).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ directionCount T * (Fintype.card F - 1) + 1 := Nat.add_le_add_right hcov_le 1
    by_contra! hlt
    have hsucc : directionCount T + 1 ≤ M := hlt
    have hq2 : 2 ≤ Fintype.card F - 1 := Nat.le_sub_of_add_le hq3
    have hmul : directionCount T * (Fintype.card F - 1) + 2 ≤ M * (Fintype.card F - 1) := by
      calc
        directionCount T * (Fintype.card F - 1) + 2
          ≤ directionCount T * (Fintype.card F - 1) + (Fintype.card F - 1) :=
            Nat.add_le_add_left hq2 _
        _ = (directionCount T + 1) * (Fintype.card F - 1) := (Nat.succ_mul _ _).symm
        _ ≤ M * (Fintype.card F - 1) := Nat.mul_le_mul_right _ hsucc
    exact Nat.not_succ_le_self _ ((hmul.trans hM).trans hT_le)

/-- Nonzero greedy extraction: if `M * (Fintype.card F - 1) ≤ T.ncard` and either `0 ∉ T` or
`3 ≤ Fintype.card F`, there exists `N ⊆ T` with `0 ∉ N`, `N.ncard = M`, and pairwise
non-equivalent elements. -/
theorem exists_subset_ne_zero_pairwise_not_vecEquiv {T : Set (Fin n → F)} {M : ℕ}
    (hM : M * (Fintype.card F - 1) ≤ T.ncard)
    (h0 : (0 : Fin n → F) ∉ T ∨ 3 ≤ Fintype.card F) :
    ∃ N ⊆ T, (0 : Fin n → F) ∉ N ∧ N.ncard = M ∧ N.Pairwise (fun x y ↦ ¬ VecEquiv x y) := by
  have hM_le : M ≤ directionCount T := le_directionCount_of_mul_le_ncard hM h0
  obtain ⟨R, hRT, h0R, hRpair, hRcard, -⟩ := exists_representatives_eq_directionCount T
  obtain ⟨N, hNR, hNcard⟩ := Set.exists_subset_card_eq (hRcard.symm ▸ hM_le)
  exact ⟨N, hNR.trans (hRT.trans Set.sdiff_subset), fun h0N ↦ h0R (hNR h0N),
    hNcard, hRpair.mono hNR⟩

end DirectionCountFintype

section LineIntersection

variable {F : Type*} [Field F] {n : ℕ}

/-- Two affine lines whose direction vectors are not scalar-equivalent intersect in at most one
point (`Set.Subsingleton`). -/
theorem subsingleton_inter_kakeyaLine_of_not_vecEquiv {x₁ x₂ : Fin n → F}
    (h : ¬ VecEquiv x₁ x₂) (y₁ y₂ : Fin n → F) :
    (kakeyaLine x₁ y₁ ∩ kakeyaLine x₂ y₂).Subsingleton := by
  rintro z₁ ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ z₂ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  by_contra hz
  have ha : a₁ ≠ a₂ := by
    intro heq
    apply hz
    rw [← ha₁, ← ha₂, heq]
  have hb : b₁ ≠ b₂ := by
    intro heq
    apply hz
    rw [← hb₁, ← hb₂, heq]
  have hsub : (a₁ - a₂) • x₁ = (b₁ - b₂) • x₂ := by
    calc
      (a₁ - a₂) • x₁ = (y₁ + a₁ • x₁) - (y₁ + a₂ • x₁) := by
        rw [sub_smul, add_sub_add_left_eq_sub]
      _ = z₁ - z₂ := by rw [ha₁, ha₂]
      _ = (y₂ + b₁ • x₂) - (y₂ + b₂ • x₂) := by rw [hb₁, hb₂]
      _ = (b₁ - b₂) • x₂ := by rw [sub_smul, add_sub_add_left_eq_sub]
  have ha_ne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  have hb_ne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
  apply h
  refine ⟨(a₁ - a₂)⁻¹ * (b₁ - b₂), mul_ne_zero (inv_ne_zero ha_ne) hb_ne, ?_⟩
  rw [mul_smul, ← hsub, inv_smul_smul₀ ha_ne]

/-- Two affine lines whose direction vectors are not scalar-equivalent have intersection
cardinality at most `1`. -/
theorem ncard_inter_kakeyaLine_le_one_of_not_vecEquiv {x₁ x₂ : Fin n → F}
    (h : ¬ VecEquiv x₁ x₂) (y₁ y₂ : Fin n → F) :
    (kakeyaLine x₁ y₁ ∩ kakeyaLine x₂ y₂).ncard ≤ 1 := by
  have hsub := subsingleton_inter_kakeyaLine_of_not_vecEquiv h y₁ y₂
  exact (Set.ncard_le_one hsub.finite).mpr (fun a ha b hb ↦ hsub ha hb)

/-- If two affine lines with non-equivalent directions both contain `v`, their intersection is
precisely `{v}`. -/
theorem inter_kakeyaLine_eq_singleton_of_not_vecEquiv {x₁ x₂ y₁ y₂ v : Fin n → F}
    (h : ¬ VecEquiv x₁ x₂) (hv₁ : v ∈ kakeyaLine x₁ y₁) (hv₂ : v ∈ kakeyaLine x₂ y₂) :
    kakeyaLine x₁ y₁ ∩ kakeyaLine x₂ y₂ = {v} := by
  have hsub := subsingleton_inter_kakeyaLine_of_not_vecEquiv h y₁ y₂
  exact Set.Subset.antisymm (fun z hz ↦ hsub hz ⟨hv₁, hv₂⟩)
    (Set.singleton_subset_iff.mpr ⟨hv₁, hv₂⟩)

/-- Puncturing two affine lines with non-equivalent directions at a common point `v` makes them
disjoint. -/
theorem disjoint_kakeyaLine_sdiff_singleton_of_not_vecEquiv {x₁ x₂ y₁ y₂ v : Fin n → F}
    (h : ¬ VecEquiv x₁ x₂) (hv₁ : v ∈ kakeyaLine x₁ y₁) (hv₂ : v ∈ kakeyaLine x₂ y₂) :
    Disjoint (kakeyaLine x₁ y₁ \ {v}) (kakeyaLine x₂ y₂ \ {v}) := by
  refine Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦ ?_)
  have hmem : z ∈ kakeyaLine x₁ y₁ ∩ kakeyaLine x₂ y₂ := ⟨hz₁.1, hz₂.1⟩
  rw [inter_kakeyaLine_eq_singleton_of_not_vecEquiv h hv₁ hv₂] at hmem
  exact hz₁.2 hmem

end LineIntersection

end Papers.arxiv_2108_07652

end
