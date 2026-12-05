module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas F. Holmsen, "On a transversal theorem of Montejano and Karasev" (published as "Some New
Results on Geometric Transversals", Discrete & Computational Geometry, 2023), arXiv:2112.07907,
https://arxiv.org/abs/2112.07907, DOI https://doi.org/10.1007/s00454-023-00573-2. Original
paper copyright (c) 2021-2023 Andreas F. Holmsen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Core Definitions: Colorful Intersection Property and Affine Transversals

This module formalizes the two foundational definitions from the introduction of Andreas F. Holmsen,
*On a transversal theorem of Montejano and Karasev* (published as *Some New Results on Geometric
Transversals*, `arXiv:2112.07907`): the **colorful intersection property** for finite collections
of set families and the existence of a **$k$-dimensional affine transversal** ($k$-transversal) to a
family of sets in a real vector space.

## Main declarations

- `Papers.arxiv_2112_07907.HasColorfulIntersection`,
  `Papers.arxiv_2112_07907.HasColorfulIntersectionSet`: indexed and set-valued formulations of the
  colorful intersection property, with `_def`, `@[simp, grind =] _iff`,
  `hasColorfulIntersection_iff_set`, `nonempty`, `mono`, `affineEquiv`, and `linearEquiv` APIs.
- `Papers.arxiv_2112_07907.HasAffineTransversal`,
  `Papers.arxiv_2112_07907.HasAffineTransversalSet`: indexed and set-valued formulations of
  admitting a $k$-dimensional affine transversal (`AffineSubspace ℝ E` with nonempty carrier,
  finite-dimensional direction of `Module.finrank` equal to `k`), with `_def`,
  `@[simp, grind =] _iff`, `hasAffineTransversal_iff_finrank`,
  `hasAffineTransversalSet_iff_finrank`, `hasAffineTransversal_iff_set`, `nonempty_mem`, `mono`,
  `affineEquiv`, and `linearEquiv` APIs.
- `Papers.arxiv_2112_07907.exists_hasColorfulIntersection_witness`,
  `Papers.arxiv_2112_07907.exists_not_hasColorfulIntersection_witness`,
  `Papers.arxiv_2112_07907.exists_hasAffineTransversal_witness`,
  `Papers.arxiv_2112_07907.exists_not_hasAffineTransversal_witness`: nontrivial positive and
  negative benchmark witnesses on `Fin 2 → ℝ`.

## Source correspondence

Source: `main.tex`, Section 1 (`\section{Introduction}`):

- Line 95 (colorful intersection property): `Papers.arxiv_2112_07907.HasColorfulIntersection`,
  `Papers.arxiv_2112_07907.HasColorfulIntersectionSet`.
- Line 112 ($k$-transversal / $k$-dimensional affine flat intersecting every member of a family):
  `Papers.arxiv_2112_07907.HasAffineTransversal`,
  `Papers.arxiv_2112_07907.HasAffineTransversalSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_07907

/-! ### Colorful intersection property -/

/-- An indexed collection of `n` set families `F i : ι i → Set E` satisfies the **colorful
intersection property** if every rainbow selection `choice : ∀ i, ι i` has nonempty total
intersection `⋂ i, F i (choice i)`. -/
def HasColorfulIntersection {E : Type*} {n : ℕ} {ι : Fin n → Type*}
    (F : ∀ i, ι i → Set E) : Prop :=
  ∀ choice : (∀ i, ι i), (⋂ i, F i (choice i)).Nonempty

/-- Definitional unfolding of `HasColorfulIntersection`. -/
theorem hasColorfulIntersection_def {E : Type*} {n : ℕ} {ι : Fin n → Type*}
    (F : ∀ i, ι i → Set E) :
    HasColorfulIntersection F = ∀ choice : (∀ i, ι i), (⋂ i, F i (choice i)).Nonempty :=
  rfl

/-- Characterization of `HasColorfulIntersection` as nonemptiness of every rainbow
intersection. -/
@[simp, grind =]
theorem hasColorfulIntersection_iff {E : Type*} {n : ℕ} {ι : Fin n → Type*}
    {F : ∀ i, ι i → Set E} :
    HasColorfulIntersection F ↔ ∀ choice : (∀ i, ι i), (⋂ i, F i (choice i)).Nonempty :=
  Iff.rfl

/-- If `n` nonempty indexed families satisfy `HasColorfulIntersection`, then every member
set `F i j` is nonempty. -/
theorem HasColorfulIntersection.nonempty {E : Type*} {n : ℕ} {ι : Fin n → Type*}
    {F : ∀ i, ι i → Set E} [∀ i, Nonempty (ι i)] (hF : HasColorfulIntersection F)
    (i : Fin n) (j : ι i) : (F i j).Nonempty := by
  let choice : ∀ k, ι k := fun k ↦ if hki : k = i then hki ▸ j else Classical.arbitrary (ι k)
  obtain ⟨x, hx⟩ := hasColorfulIntersection_iff.mp hF choice
  refine ⟨x, ?_⟩
  have hxi : x ∈ F i (choice i) := Set.mem_iInter.mp hx i
  simpa [choice] using hxi

/-- Monotonicity of `HasColorfulIntersection` under pointwise set inclusion. -/
theorem HasColorfulIntersection.mono {E : Type*} {n : ℕ} {ι : Fin n → Type*}
    {F G : ∀ i, ι i → Set E} (hF : HasColorfulIntersection F) (hsub : ∀ i j, F i j ⊆ G i j) :
    HasColorfulIntersection G := by
  intro choice
  obtain ⟨x, hx⟩ := hasColorfulIntersection_iff.mp hF choice
  exact ⟨x, Set.mem_iInter.mpr fun i ↦ hsub i (choice i) (Set.mem_iInter.mp hx i)⟩

/-- `HasColorfulIntersection` is preserved under affine equivalences. -/
theorem HasColorfulIntersection.affineEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {n : ℕ} {ι : Fin n → Type*} {F : ∀ i, ι i → Set E}
    (hF : HasColorfulIntersection F) (e : E ≃ᵃ[ℝ] E') :
    HasColorfulIntersection (fun i j ↦ e '' F i j) := by
  intro choice
  obtain ⟨x, hx⟩ := hasColorfulIntersection_iff.mp hF choice
  exact ⟨e x, Set.mem_iInter.mpr fun i ↦ ⟨x, Set.mem_iInter.mp hx i, rfl⟩⟩

/-- `HasColorfulIntersection` is preserved under linear equivalences. -/
theorem HasColorfulIntersection.linearEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {n : ℕ} {ι : Fin n → Type*} {F : ∀ i, ι i → Set E}
    (hF : HasColorfulIntersection F) (e : E ≃ₗ[ℝ] E') :
    HasColorfulIntersection (fun i j ↦ e '' F i j) := by
  simpa using hF.affineEquiv e.toAffineEquiv

/-- A collection of `n` families of subsets `F : Fin n → Set (Set E)` satisfies the **colorful
intersection property** if every rainbow selection `choice : Fin n → Set E` with `choice i ∈ F i`
for all `i` has nonempty total intersection `⋂ i, choice i`. -/
def HasColorfulIntersectionSet {E : Type*} {n : ℕ} (F : Fin n → Set (Set E)) : Prop :=
  ∀ choice : Fin n → Set E, (∀ i, choice i ∈ F i) → (⋂ i, choice i).Nonempty

/-- Definitional unfolding of `HasColorfulIntersectionSet`. -/
theorem hasColorfulIntersectionSet_def {E : Type*} {n : ℕ} (F : Fin n → Set (Set E)) :
    HasColorfulIntersectionSet F =
      ∀ choice : Fin n → Set E, (∀ i, choice i ∈ F i) → (⋂ i, choice i).Nonempty :=
  rfl

/-- Characterization of `HasColorfulIntersectionSet` as nonemptiness of every rainbow
intersection. -/
@[simp, grind =]
theorem hasColorfulIntersectionSet_iff {E : Type*} {n : ℕ} {F : Fin n → Set (Set E)} :
    HasColorfulIntersectionSet F ↔
      ∀ choice : Fin n → Set E, (∀ i, choice i ∈ F i) → (⋂ i, choice i).Nonempty :=
  Iff.rfl

/-- Equivalence between indexed `HasColorfulIntersection` and set-valued
`HasColorfulIntersectionSet` on the range families. -/
theorem hasColorfulIntersection_iff_set {E : Type*} {n : ℕ} {ι : Fin n → Type*}
    {F : ∀ i, ι i → Set E} :
    HasColorfulIntersection F ↔ HasColorfulIntersectionSet (fun i ↦ Set.range (F i)) := by
  constructor
  · intro hF choice hchoice
    choose g hg using hchoice
    obtain ⟨x, hx⟩ := hasColorfulIntersection_iff.mp hF g
    refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [← hg i]
    exact Set.mem_iInter.mp hx i
  · intro hF choice
    exact hasColorfulIntersectionSet_iff.mp hF (fun i ↦ F i (choice i))
      (fun i ↦ Set.mem_range_self (choice i))

/-- If `n` nonempty families of subsets satisfy `HasColorfulIntersectionSet`, then every
member set `S ∈ F i` is nonempty. -/
theorem HasColorfulIntersectionSet.nonempty {E : Type*} {n : ℕ} {F : Fin n → Set (Set E)}
    (hF : HasColorfulIntersectionSet F) (hne : ∀ k, (F k).Nonempty)
    {i : Fin n} {S : Set E} (hS : S ∈ F i) : S.Nonempty := by
  classical
  let choice : Fin n → Set E := fun k ↦ if k = i then S else (hne k).some
  have hchoice : ∀ k, choice k ∈ F k := fun k ↦ by
    by_cases hk : k = i
    · simp [choice, hk, hS]
    · simp [choice, hk, (hne k).some_mem]
  obtain ⟨x, hx⟩ := hasColorfulIntersectionSet_iff.mp hF choice hchoice
  refine ⟨x, ?_⟩
  have hxi : x ∈ choice i := Set.mem_iInter.mp hx i
  simpa [choice] using hxi

/-- Monotonicity of `HasColorfulIntersectionSet` under passing to subfamilies
`∀ i, G i ⊆ F i`. -/
theorem HasColorfulIntersectionSet.mono {E : Type*} {n : ℕ} {F G : Fin n → Set (Set E)}
    (hF : HasColorfulIntersectionSet F) (hsub : ∀ i, G i ⊆ F i) :
    HasColorfulIntersectionSet G :=
  fun choice hchoice ↦ hasColorfulIntersectionSet_iff.mp hF choice fun i ↦ hsub i (hchoice i)

/-- `HasColorfulIntersectionSet` is preserved under affine equivalences. -/
theorem HasColorfulIntersectionSet.affineEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {n : ℕ} {F : Fin n → Set (Set E)}
    (hF : HasColorfulIntersectionSet F) (e : E ≃ᵃ[ℝ] E') :
    HasColorfulIntersectionSet (fun i ↦ (fun S ↦ e '' S) '' F i) := by
  classical
  intro choice hchoice
  choose g hgmem hgim using hchoice
  obtain ⟨x, hx⟩ := hasColorfulIntersectionSet_iff.mp hF g hgmem
  refine ⟨e x, Set.mem_iInter.mpr fun i ↦ ?_⟩
  rw [← hgim i]
  exact ⟨x, Set.mem_iInter.mp hx i, rfl⟩

/-- `HasColorfulIntersectionSet` is preserved under linear equivalences. -/
theorem HasColorfulIntersectionSet.linearEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {n : ℕ} {F : Fin n → Set (Set E)}
    (hF : HasColorfulIntersectionSet F) (e : E ≃ₗ[ℝ] E') :
    HasColorfulIntersectionSet (fun i ↦ (fun S ↦ e '' S) '' F i) := by
  simpa using hF.affineEquiv e.toAffineEquiv

/-! ### Affine k-transversals -/

/-- An indexed family of sets `F : ι → Set E` in a real vector space `E` admits a
**`k`-dimensional affine transversal** if there exists a nonempty affine subspace
`A : AffineSubspace ℝ E` with finite-dimensional direction of `Module.finrank` equal to `k`
intersecting every `F j`. Requiring `FiniteDimensional ℝ A.direction` guards against
infinite-dimensional subspaces where `Module.finrank` returns `0`. -/
def HasAffineTransversal {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (F : ι → Set E) : Prop :=
  ∃ A : AffineSubspace ℝ E,
    (A : Set E).Nonempty ∧ FiniteDimensional ℝ A.direction ∧
      Module.finrank ℝ A.direction = k ∧ ∀ j : ι, ((A : Set E) ∩ F j).Nonempty

/-- Definitional unfolding of `HasAffineTransversal`. -/
theorem hasAffineTransversal_def {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (F : ι → Set E) :
    HasAffineTransversal k F =
      (∃ A : AffineSubspace ℝ E,
        (A : Set E).Nonempty ∧ FiniteDimensional ℝ A.direction ∧
          Module.finrank ℝ A.direction = k ∧ ∀ j : ι, ((A : Set E) ∩ F j).Nonempty) :=
  rfl

/-- Characterization of `HasAffineTransversal`. -/
@[simp, grind =]
theorem hasAffineTransversal_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {F : ι → Set E} :
    HasAffineTransversal k F ↔
      ∃ A : AffineSubspace ℝ E,
        (A : Set E).Nonempty ∧ FiniteDimensional ℝ A.direction ∧
          Module.finrank ℝ A.direction = k ∧ ∀ j : ι, ((A : Set E) ∩ F j).Nonempty :=
  Iff.rfl

/-- In a finite-dimensional real vector space `E`, `HasAffineTransversal` simplifies by
omitting the automatic `FiniteDimensional ℝ A.direction` condition. -/
theorem hasAffineTransversal_iff_finrank {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {F : ι → Set E} :
    HasAffineTransversal k F ↔
      ∃ A : AffineSubspace ℝ E,
        (A : Set E).Nonempty ∧ Module.finrank ℝ A.direction = k ∧
          ∀ j : ι, ((A : Set E) ∩ F j).Nonempty := by
  constructor
  · rintro ⟨A, hAne, _, hdim, hinter⟩
    exact ⟨A, hAne, hdim, hinter⟩
  · rintro ⟨A, hAne, hdim, hinter⟩
    exact ⟨A, hAne, inferInstance, hdim, hinter⟩

/-- If an indexed family `F` admits an affine transversal, then every member set `F j` is
nonempty. -/
theorem HasAffineTransversal.nonempty_mem {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {F : ι → Set E} (hF : HasAffineTransversal k F) (j : ι) : (F j).Nonempty := by
  obtain ⟨_, _, _, _, hinter⟩ := hasAffineTransversal_iff.mp hF
  exact (hinter j).mono Set.inter_subset_right

/-- Monotonicity of `HasAffineTransversal` under pointwise set inclusion. -/
theorem HasAffineTransversal.mono {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {F G : ι → Set E} (hF : HasAffineTransversal k F) (hsub : ∀ j, F j ⊆ G j) :
    HasAffineTransversal k G := by
  obtain ⟨A, hAne, hfin, hdim, hinter⟩ := hasAffineTransversal_iff.mp hF
  exact ⟨A, hAne, hfin, hdim, fun j ↦ (hinter j).mono (Set.inter_subset_inter_right _ (hsub j))⟩

/-- `HasAffineTransversal` is preserved under affine equivalences. -/
theorem HasAffineTransversal.affineEquiv {E E' ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {k : ℕ} {F : ι → Set E}
    (hF : HasAffineTransversal k F) (e : E ≃ᵃ[ℝ] E') :
    HasAffineTransversal k (fun j ↦ e '' F j) := by
  obtain ⟨A, hAne, hfin, hdim, hinter⟩ := hasAffineTransversal_iff.mp hF
  refine ⟨A.map e.toAffineMap, ?_, ?_, ?_, fun j ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hAne
    exact ⟨e p, AffineSubspace.mem_map_of_mem e.toAffineMap hp⟩
  · rw [AffineSubspace.map_direction]
    infer_instance
  · rw [AffineSubspace.map_direction, e.coe_linear, LinearEquiv.finrank_map_eq, hdim]
  · obtain ⟨p, hpA, hpF⟩ := hinter j
    exact ⟨e p, AffineSubspace.mem_map_of_mem e.toAffineMap hpA, ⟨p, hpF, rfl⟩⟩

/-- `HasAffineTransversal` is preserved under linear equivalences. -/
theorem HasAffineTransversal.linearEquiv {E E' ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {k : ℕ} {F : ι → Set E}
    (hF : HasAffineTransversal k F) (e : E ≃ₗ[ℝ] E') :
    HasAffineTransversal k (fun j ↦ e '' F j) := by
  simpa using hF.affineEquiv e.toAffineEquiv

/-- A family of sets `F : Set (Set E)` in a real vector space `E` admits a
**`k`-dimensional affine transversal** if there exists a nonempty affine subspace
`A : AffineSubspace ℝ E` with finite-dimensional direction of `Module.finrank` equal to `k`
intersecting every `S ∈ F`. Requiring `FiniteDimensional ℝ A.direction` guards against
infinite-dimensional subspaces where `Module.finrank` returns `0`. -/
def HasAffineTransversalSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (F : Set (Set E)) : Prop :=
  ∃ A : AffineSubspace ℝ E,
    (A : Set E).Nonempty ∧ FiniteDimensional ℝ A.direction ∧
      Module.finrank ℝ A.direction = k ∧ ∀ S ∈ F, ((A : Set E) ∩ S).Nonempty

/-- Definitional unfolding of `HasAffineTransversalSet`. -/
theorem hasAffineTransversalSet_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (F : Set (Set E)) :
    HasAffineTransversalSet k F =
      (∃ A : AffineSubspace ℝ E,
        (A : Set E).Nonempty ∧ FiniteDimensional ℝ A.direction ∧
          Module.finrank ℝ A.direction = k ∧ ∀ S ∈ F, ((A : Set E) ∩ S).Nonempty) :=
  rfl

/-- Characterization of `HasAffineTransversalSet`. -/
@[simp, grind =]
theorem hasAffineTransversalSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {F : Set (Set E)} :
    HasAffineTransversalSet k F ↔
      ∃ A : AffineSubspace ℝ E,
        (A : Set E).Nonempty ∧ FiniteDimensional ℝ A.direction ∧
          Module.finrank ℝ A.direction = k ∧ ∀ S ∈ F, ((A : Set E) ∩ S).Nonempty :=
  Iff.rfl

/-- Equivalence between indexed `HasAffineTransversal` and set-valued
`HasAffineTransversalSet` on `Set.range F`. -/
theorem hasAffineTransversal_iff_set {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {F : ι → Set E} :
    HasAffineTransversal k F ↔ HasAffineTransversalSet k (Set.range F) := by
  simp

/-- Monotonicity of `HasAffineTransversalSet` under passing to subfamilies `G ⊆ F`. -/
theorem HasAffineTransversalSet.mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {F G : Set (Set E)} (hF : HasAffineTransversalSet k F) (hsub : G ⊆ F) :
    HasAffineTransversalSet k G := by
  obtain ⟨A, hAne, hfin, hdim, hinter⟩ := hasAffineTransversalSet_iff.mp hF
  exact ⟨A, hAne, hfin, hdim, fun S hS ↦ hinter S (hsub hS)⟩

/-- `HasAffineTransversalSet` is preserved under affine equivalences. -/
theorem HasAffineTransversalSet.affineEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {k : ℕ} {F : Set (Set E)}
    (hF : HasAffineTransversalSet k F) (e : E ≃ᵃ[ℝ] E') :
    HasAffineTransversalSet k ((fun S ↦ e '' S) '' F) := by
  obtain ⟨A, hAne, hfin, hdim, hinter⟩ := hasAffineTransversalSet_iff.mp hF
  refine ⟨A.map e.toAffineMap, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hAne
    exact ⟨e p, AffineSubspace.mem_map_of_mem e.toAffineMap hp⟩
  · rw [AffineSubspace.map_direction]
    infer_instance
  · rw [AffineSubspace.map_direction, e.coe_linear, LinearEquiv.finrank_map_eq, hdim]
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨p, hpA, hpS⟩ := hinter S hS
    exact ⟨e p, AffineSubspace.mem_map_of_mem e.toAffineMap hpA, ⟨p, hpS, rfl⟩⟩

/-- `HasAffineTransversalSet` is preserved under linear equivalences. -/
theorem HasAffineTransversalSet.linearEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {k : ℕ} {F : Set (Set E)}
    (hF : HasAffineTransversalSet k F) (e : E ≃ₗ[ℝ] E') :
    HasAffineTransversalSet k ((fun S ↦ e '' S) '' F) := by
  simpa using hF.affineEquiv e.toAffineEquiv

/-- In a finite-dimensional real vector space `E`, `HasAffineTransversalSet` simplifies by
omitting the automatic `FiniteDimensional ℝ A.direction` condition. -/
theorem hasAffineTransversalSet_iff_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {F : Set (Set E)} :
    HasAffineTransversalSet k F ↔
      ∃ A : AffineSubspace ℝ E,
        (A : Set E).Nonempty ∧ Module.finrank ℝ A.direction = k ∧
          ∀ S ∈ F, ((A : Set E) ∩ S).Nonempty := by
  constructor
  · rintro ⟨A, hAne, _, hdim, hinter⟩
    exact ⟨A, hAne, hdim, hinter⟩
  · rintro ⟨A, hAne, hdim, hinter⟩
    exact ⟨A, hAne, inferInstance, hdim, hinter⟩

/-- If a family `F : Set (Set E)` admits an affine transversal, then every member set `S ∈ F` is
nonempty. -/
theorem HasAffineTransversalSet.nonempty_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {F : Set (Set E)} (hF : HasAffineTransversalSet k F) {S : Set E} (hS : S ∈ F) :
    S.Nonempty := by
  obtain ⟨_, _, _, _, hinter⟩ := hasAffineTransversalSet_iff.mp hF
  exact (hinter S hS).mono Set.inter_subset_right

/-! ### Benchmark witnesses on `Fin 2 → ℝ` -/

/-- Positive benchmark witness on `Fin 2 → ℝ`: two families of parallel coordinate lines in `ℝ²`
(where each family consists of two disjoint lines) satisfy `HasColorfulIntersection`. -/
theorem exists_hasColorfulIntersection_witness :
    ∃ F : Fin 2 → Fin 2 → Set (Fin 2 → ℝ),
      (∀ i, Disjoint (F i 0) (F i 1)) ∧ HasColorfulIntersection F := by
  let F : Fin 2 → Fin 2 → Set (Fin 2 → ℝ) := fun i j ↦ {x : Fin 2 → ℝ | x i = (j : ℝ)}
  refine ⟨F, fun i ↦ Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_, fun choice ↦ ?_⟩
  · have h0 : x i = ((0 : Fin 2) : ℝ) := hx0
    have h1 : x i = ((1 : Fin 2) : ℝ) := hx1
    norm_num at h0 h1
    linarith
  · refine ⟨fun i ↦ (choice i : ℝ), Set.mem_iInter.mpr fun i ↦ ?_⟩
    simp [F]

/-- Negative benchmark witness on `Fin 2 → ℝ`: two pairs of nonempty lines in `ℝ²` that share a
common intersection in one rainbow choice fail `HasColorfulIntersection`. -/
theorem exists_not_hasColorfulIntersection_witness :
    ∃ F : Fin 2 → Fin 2 → Set (Fin 2 → ℝ),
      (∀ i j, (F i j).Nonempty) ∧ ¬ HasColorfulIntersection F := by
  let F : Fin 2 → Fin 2 → Set (Fin 2 → ℝ) := fun i j ↦
    if i = 0 then {x : Fin 2 → ℝ | x 0 = (j : ℝ)}
    else {x : Fin 2 → ℝ | x 0 = if j = 0 then 0 else 2}
  refine ⟨F, fun i j ↦ ?_, fun hF ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact ⟨fun _ ↦ 0, by simp [F]⟩
    · exact ⟨fun _ ↦ 1, by simp [F]⟩
    · exact ⟨fun _ ↦ 0, by simp [F]⟩
    · exact ⟨fun _ ↦ 2, by simp [F]⟩
  · obtain ⟨x, hx⟩ := hasColorfulIntersection_iff.mp hF (fun i ↦ if i = 0 then 0 else 1)
    have hx0 : x ∈ F 0 0 := by simpa using Set.mem_iInter.mp hx 0
    have hx1 : x ∈ F 1 1 := by simpa using Set.mem_iInter.mp hx 1
    simp only [F, Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq, one_ne_zero] at hx0 hx1
    norm_num at hx0 hx1
    linarith

/-- Positive benchmark witness on `Fin 2 → ℝ`: three pairwise disjoint singletons along the
horizontal axis admit a `1`-dimensional affine transversal. -/
theorem exists_hasAffineTransversal_witness :
    ∃ F : Fin 3 → Set (Fin 2 → ℝ),
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ HasAffineTransversal 1 F := by
  let pt : Fin 3 → Fin 2 → ℝ := fun i j ↦ if j = 0 then (i : ℝ) else 0
  let F : Fin 3 → Set (Fin 2 → ℝ) := fun i ↦ {pt i}
  refine ⟨F, fun i j hij ↦ Set.disjoint_singleton.mpr fun hEq ↦ hij ?_, ?_⟩
  · have h0 := congrFun hEq 0
    simp only [pt, ↓reduceIte] at h0
    exact Fin.ext (Nat.cast_injective h0)
  · let e0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let A : AffineSubspace ℝ (Fin 2 → ℝ) := (Submodule.span ℝ {e0}).toAffineSubspace
    have he0_ne : e0 ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp [e0] at h0
    refine ⟨A, ⟨0, Submodule.zero_mem _⟩, ?_, ?_, fun i ↦ ?_⟩
    · rw [Submodule.toAffineSubspace_direction]
      infer_instance
    · rw [Submodule.toAffineSubspace_direction, finrank_span_singleton he0_ne]
    · refine ⟨pt i, ?_, rfl⟩
      change pt i ∈ Submodule.span ℝ {e0}
      have hpt : pt i = (i : ℝ) • e0 := by
        ext j
        fin_cases j <;> simp [pt, e0]
      rw [hpt]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))

/-- Negative benchmark witness on `Fin 2 → ℝ`: three non-collinear singletons in `ℝ²` do not
admit any `1`-dimensional affine transversal. -/
theorem exists_not_hasAffineTransversal_witness :
    ∃ F : Fin 3 → Set (Fin 2 → ℝ),
      (∀ i, (F i).Nonempty) ∧ ¬ HasAffineTransversal 1 F := by
  let p0 : Fin 2 → ℝ := 0
  let p1 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let p2 : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  let F : Fin 3 → Set (Fin 2 → ℝ) := fun i ↦
    match i with
    | 0 => {p0}
    | 1 => {p1}
    | 2 => {p2}
  refine ⟨F, fun i ↦ ?_, fun hF ↦ ?_⟩
  · fin_cases i <;> exact ⟨_, rfl⟩
  · obtain ⟨A, _, _, hdim, hinter⟩ := hasAffineTransversal_iff.mp hF
    have hp0 : p0 ∈ A := by
      obtain ⟨x, hxA, hxF⟩ := hinter 0
      simpa [F] using hxF ▸ hxA
    have hp1 : p1 ∈ A := by
      obtain ⟨x, hxA, hxF⟩ := hinter 1
      simpa [F] using hxF ▸ hxA
    have hp2 : p2 ∈ A := by
      obtain ⟨x, hxA, hxF⟩ := hinter 2
      simpa [F] using hxF ▸ hxA
    have hdir1 : p1 ∈ A.direction := by
      simpa [p0] using AffineSubspace.vsub_mem_direction hp1 hp0
    have hdir2 : p2 ∈ A.direction := by
      simpa [p0] using AffineSubspace.vsub_mem_direction hp2 hp0
    have htop : A.direction = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x = x 0 • p1 + x 1 • p2 := by
        ext j
        fin_cases j <;> simp [p1, p2]
      rw [hx]
      exact A.direction.add_mem (A.direction.smul_mem _ hdir1) (A.direction.smul_mem _ hdir2)
    have hfin : Module.finrank ℝ A.direction = 2 := by
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega

end Papers.arxiv_2112_07907
