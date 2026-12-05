module

public import PaperLib.GroupTheory.FiniteAbelian.GeneratingDiameter
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BimodularVertexCone
public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import PaperLib.Optimization.IntegerProgramming.VertexCone
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Core Definitions for Henk–Kuhlmann–Weismantel (`arXiv:2110.02893`)

Core objects, lattice constructions, width functionals, pyramids, spindles, and Hilbert-basis
predicates for "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases"
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) on canonical `Mathlib` and `PaperLib`
carriers.

## Main declarations

- `polyhedron`, `intPolyhedron`, `IsLatticeFreePolyhedron`: half-space polyhedron
  `P(A, b) = {x | A *ᵥ x ≤ b}` and its lattice-freeness condition `Disjoint P (intPoints (Fin n))`.
- `singleWidth`, `directionalWidth`, `latticeWidth`, `IsFacetRow`, `facetNormals`, `facetWidth`:
  directional width `w^z(P)`, lattice width `w^X(P)` / `w(P)`, facet-defining rows, and facet
  width `w^F(P)`.
- `intLattice`, `rhsLattice`, `rowIntLattice`, `dualLattice`, `IsLatticeBasis`, `latticeDet`:
  standard integer lattice `ℤ^n ⊆ ℝ^n`, RHS lattice `Λ = {x | A *ᵥ x ∈ ℤ^m} = (Aᵀ ℤ^m)*`, dual
  lattice `Γ*`, lattice bases `B`, and lattice determinants `|det B|`.
- `pyramid`, `IsPyramid`, `IsFullDimPyramid`, `IsSimplexPyramid`: pyramids `P(A, a, b, b_a)`
  with apex `v` and dual facet normal `-a ∈ C(A)* ∩ ℤ^n`.
- `spindle`, `IsTrivialHilbertElem`, `IsNontrivialHilbertElem`: spindles
  `S(y) = {x | 0 ≤ A x ≤ A y}` and trivial vs. nontrivial Hilbert basis elements.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Polyhedra and lattice-freeness -/

section Polyhedra

/-- The real half-space polyhedron `P(A, b) := {x : Fin n → ℝ | A *ᵥ x ≤ b}` cut out by a real
matrix `A` and right-hand side `b`. -/
def polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  A.halfspacePolyhedron b

/-- Definitional unfolding of `polyhedron`. -/
lemma polyhedron_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedron A b = A.halfspacePolyhedron b := by rfl

/-- Membership in `polyhedron A b` holds iff `A *ᵥ x ≤ b`. -/
@[simp]
lemma mem_polyhedron_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} : x ∈ polyhedron A b ↔ A *ᵥ x ≤ b := by rfl

/-- An integer-matrix polyhedron `polyhedron (A.map Int.cast) (fun i ↦ (b i : ℝ))` with integer
right-hand side. -/
def intPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  polyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))

/-- Definitional unfolding of `intPolyhedron`. -/
lemma intPolyhedron_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    intPolyhedron A b = polyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) := by rfl

/-- Membership in `intPolyhedron A b`. -/
@[simp]
lemma mem_intPolyhedron_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x : Fin n → ℝ} :
    x ∈ intPolyhedron A b ↔ ∀ i : Fin m, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ (b i : ℝ) := by
  rfl

/-- A set `P ⊆ (Fin n → ℝ)` is lattice-free (in the sense of the paper) if `P ∩ ℤ^n = ∅`. -/
def IsLatticeFreePolyhedron {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  Disjoint P (intPoints (Fin n))

/-- Definitional unfolding of `IsLatticeFreePolyhedron`. -/
lemma isLatticeFreePolyhedron_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsLatticeFreePolyhedron P = Disjoint P (intPoints (Fin n)) := by rfl

/-- Characterization of `IsLatticeFreePolyhedron`. -/
@[simp]
lemma isLatticeFreePolyhedron_iff {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsLatticeFreePolyhedron P ↔ ∀ x ∈ P, x ∉ intPoints (Fin n) :=
  Set.disjoint_left

/-- Every `polyhedron A b` is convex. -/
theorem convex_polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedron A b) :=
  A.convex_halfspacePolyhedron b

/-- Every `polyhedron A b` is closed. -/
theorem isClosed_polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedron A b) :=
  A.isClosed_halfspacePolyhedron b

end Polyhedra

/-! ### Directional width, lattice width, facet normals, and facet width -/

section Width

/-- Width `w^z(P) := sup_{x ∈ P} z ⬝ᵥ x - inf_{y ∈ P} z ⬝ᵥ y` of `P` in direction `z`. -/
noncomputable def singleWidth {n : ℕ} (z : Fin n → ℝ) (P : Set (Fin n → ℝ)) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ z ⬝ᵥ x) '' P) - sInf ((fun y : Fin n → ℝ ↦ z ⬝ᵥ y) '' P)

/-- Definitional unfolding of `singleWidth`. -/
lemma singleWidth_def {n : ℕ} (z : Fin n → ℝ) (P : Set (Fin n → ℝ)) :
    singleWidth z P =
      sSup ((fun x : Fin n → ℝ ↦ z ⬝ᵥ x) '' P) - sInf ((fun y : Fin n → ℝ ↦ z ⬝ᵥ y) '' P) := by
  rfl

/-- Characterization of `singleWidth` via difference of supremum and infimum over `P`. -/
@[simp]
lemma singleWidth_apply {n : ℕ} (z : Fin n → ℝ) (P : Set (Fin n → ℝ)) :
    singleWidth z P =
      sSup ((fun x : Fin n → ℝ ↦ z ⬝ᵥ x) '' P) - sInf ((fun y : Fin n → ℝ ↦ z ⬝ᵥ y) '' P) := by
  rfl

/-- Width `w^X(P) := inf_{z ∈ X} w^z(P)` of `P` over a direction set `X ⊆ (Fin n → ℤ)`. -/
noncomputable def directionalWidth {n : ℕ} (X : Set (Fin n → ℤ)) (P : Set (Fin n → ℝ)) : ℝ :=
  sInf ((fun z : Fin n → ℤ ↦ singleWidth (fun i ↦ (z i : ℝ)) P) '' X)

/-- Definitional unfolding of `directionalWidth`. -/
lemma directionalWidth_def {n : ℕ} (X : Set (Fin n → ℤ)) (P : Set (Fin n → ℝ)) :
    directionalWidth X P =
      sInf ((fun z : Fin n → ℤ ↦ singleWidth (fun i ↦ (z i : ℝ)) P) '' X) := by rfl

/-- The full lattice width `w(P) := w^{ℤ^n \ {0}}(P)`. -/
noncomputable def latticeWidth {n : ℕ} (P : Set (Fin n → ℝ)) : ℝ :=
  directionalWidth {z : Fin n → ℤ | z ≠ 0} P

/-- Definitional unfolding of `latticeWidth`. -/
lemma latticeWidth_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    latticeWidth P = directionalWidth {z : Fin n → ℤ | z ≠ 0} P := by rfl

/-- Predicate expressing that row `i` of `A` defines a facet of `polyhedron (A.map Int.cast) b`
with `A i ≠ 0`, nonempty active face, and `(n - 1)`-dimensional active face on `P`. -/
def IsFacetRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (i : Fin m) : Prop :=
  A i ≠ 0 ∧
    {x ∈ polyhedron (A.map (Int.cast : ℤ → ℝ)) b |
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = b i}.Nonempty ∧
    Module.finrank ℝ (affineSpan ℝ {x ∈ polyhedron (A.map (Int.cast : ℤ → ℝ)) b |
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = b i}).direction + 1 = n

/-- Definitional unfolding of `IsFacetRow`. -/
lemma isFacetRow_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (i : Fin m) :
    IsFacetRow A b i = (A i ≠ 0 ∧
      {x ∈ polyhedron (A.map (Int.cast : ℤ → ℝ)) b |
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = b i}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ polyhedron (A.map (Int.cast : ℤ → ℝ)) b |
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = b i}).direction + 1 = n) := by rfl

/-- Characterization of `IsFacetRow`. -/
@[simp]
lemma isFacetRow_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} {i : Fin m} :
    IsFacetRow A b i ↔ A i ≠ 0 ∧
      {x ∈ polyhedron (A.map (Int.cast : ℤ → ℝ)) b |
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = b i}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ polyhedron (A.map (Int.cast : ℤ → ℝ)) b |
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = b i}).direction + 1 = n := by rfl

/-- The set `F` of facet normal rows `{A i | i : Fin m, IsFacetRow A b i}` of `polyhedron A b`. -/
def facetNormals {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    Set (Fin n → ℤ) :=
  {z : Fin n → ℤ | ∃ i : Fin m, IsFacetRow A b i ∧ z = A i}

/-- Definitional unfolding of `facetNormals`. -/
lemma facetNormals_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    facetNormals A b = {z : Fin n → ℤ | ∃ i : Fin m, IsFacetRow A b i ∧ z = A i} := by rfl

/-- Membership in `facetNormals A b`. -/
@[simp]
lemma mem_facetNormals_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ}
    {z : Fin n → ℤ} : z ∈ facetNormals A b ↔ ∃ i : Fin m, IsFacetRow A b i ∧ z = A i := Iff.rfl

/-- Every vector in `facetNormals A b` is nonzero. -/
theorem ne_zero_of_mem_facetNormals {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ}
    {z : Fin n → ℤ} (hz : z ∈ facetNormals A b) : z ≠ 0 := by
  obtain ⟨i, hi, rfl⟩ := hz; exact hi.1

/-- Facet width `w^F(A, b) := directionalWidth (facetNormals A b) (polyhedron A b)`. -/
noncomputable def facetWidth {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) : ℝ :=
  directionalWidth (facetNormals A b) (polyhedron (A.map (Int.cast : ℤ → ℝ)) b)

/-- Definitional unfolding of `facetWidth`. -/
lemma facetWidth_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    facetWidth A b =
      directionalWidth (facetNormals A b) (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) := by rfl

/-- For a closed bounded nonempty polyhedron `P`, `singleWidth z P` is nonnegative and attained
at extreme points maximizing and minimizing `z ⬝ᵥ x`. -/
theorem singleWidth_nonneg_and_exists_extremePoints {n : ℕ} {P : Set (Fin n → ℝ)}
    (hclosed : IsClosed P) (hbdd : Bornology.IsBounded P) (hne : P.Nonempty)
    (z : Fin n → ℝ) :
    0 ≤ singleWidth z P ∧
      ∃ v ∈ Set.extremePoints ℝ P, ∃ w ∈ Set.extremePoints ℝ P,
        (∀ x ∈ P, z ⬝ᵥ x ≤ z ⬝ᵥ v) ∧ (∀ x ∈ P, z ⬝ᵥ w ≤ z ⬝ᵥ x) ∧
        singleWidth z P = z ⬝ᵥ (v - w) := by
  have hcomp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ z ⬝ᵥ x
  have hcont : Continuous φ := by
    change Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, z i * x i); fun_prop
  obtain ⟨x_max, hx_max_P, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨x_min, hx_min_P, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hsup : sSup (φ '' P) = z ⬝ᵥ x_max :=
    le_antisymm (csSup_le (hne.image φ) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
      (le_csSup ⟨z ⬝ᵥ x_max, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩ ⟨x_max, hx_max_P, rfl⟩)
  have hinf : sInf (φ '' P) = z ⬝ᵥ x_min :=
    le_antisymm (csInf_le ⟨z ⬝ᵥ x_min, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
      ⟨x_min, hx_min_P, rfl⟩)
      (le_csInf (hne.image φ) (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx))
  have hsingle_eq : singleWidth z P = z ⬝ᵥ x_max - z ⬝ᵥ x_min := by
    rw [singleWidth_apply, hsup, hinf]
  have hsingle_nn : 0 ≤ singleWidth z P := by
    rw [hsingle_eq]; have hle : z ⬝ᵥ x_min ≤ z ⬝ᵥ x_max := hmax hx_min_P; linarith
  let Pmax := {x ∈ P | z ⬝ᵥ x = z ⬝ᵥ x_max}
  have hPmax_ext : IsExtreme ℝ P Pmax := by
    refine ⟨Set.sep_subset _ _, fun x₁ hx₁ x₂ hx₂ x hx hopen ↦ ?_⟩
    rcases hopen with ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : z ⬝ᵥ x₁ ≤ z ⬝ᵥ x_max := hmax hx₁
    have h2 : z ⬝ᵥ x₂ ≤ z ⬝ᵥ x_max := hmax hx₂
    have hcalc : a * (z ⬝ᵥ x₁) + b * (z ⬝ᵥ x₂) = z ⬝ᵥ x_max := by
      have hdot : z ⬝ᵥ (a • x₁ + b • x₂) = a * (z ⬝ᵥ x₁) + b * (z ⬝ᵥ x₂) := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [hx.2]
    refine ⟨hx₁, by_contra fun hne1 ↦ ?_⟩
    have hlt : z ⬝ᵥ x₁ < z ⬝ᵥ x_max := lt_of_le_of_ne h1 hne1
    have ha_lt : a * (z ⬝ᵥ x₁) < a * (z ⬝ᵥ x_max) := mul_lt_mul_of_pos_left hlt ha
    have hb_le : b * (z ⬝ᵥ x₂) ≤ b * (z ⬝ᵥ x_max) := mul_le_mul_of_nonneg_left h2 hb.le
    linarith [show a * (z ⬝ᵥ x_max) + b * (z ⬝ᵥ x_max) = z ⬝ᵥ x_max by
      rw [← add_mul, hab, one_mul]]
  have hPmax_comp : IsCompact Pmax :=
    hcomp.of_isClosed_subset (hclosed.inter (isClosed_eq hcont continuous_const))
      (Set.sep_subset _ _)
  obtain ⟨v, hv_Pmax⟩ := hPmax_comp.extremePoints_nonempty ⟨x_max, hx_max_P, rfl⟩
  have hv_P : v ∈ Set.extremePoints ℝ P := hPmax_ext.extremePoints_subset_extremePoints hv_Pmax
  let Pmin := {x ∈ P | z ⬝ᵥ x = z ⬝ᵥ x_min}
  have hPmin_ext : IsExtreme ℝ P Pmin := by
    refine ⟨Set.sep_subset _ _, fun x₁ hx₁ x₂ hx₂ x hx hopen ↦ ?_⟩
    rcases hopen with ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : z ⬝ᵥ x_min ≤ z ⬝ᵥ x₁ := hmin hx₁
    have h2 : z ⬝ᵥ x_min ≤ z ⬝ᵥ x₂ := hmin hx₂
    have hcalc : a * (z ⬝ᵥ x₁) + b * (z ⬝ᵥ x₂) = z ⬝ᵥ x_min := by
      have hdot : z ⬝ᵥ (a • x₁ + b • x₂) = a * (z ⬝ᵥ x₁) + b * (z ⬝ᵥ x₂) := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [hx.2]
    refine ⟨hx₁, by_contra fun hne1 ↦ ?_⟩
    have hlt : z ⬝ᵥ x_min < z ⬝ᵥ x₁ := lt_of_le_of_ne h1 (Ne.symm hne1)
    have ha_lt : a * (z ⬝ᵥ x_min) < a * (z ⬝ᵥ x₁) := mul_lt_mul_of_pos_left hlt ha
    have hb_le : b * (z ⬝ᵥ x_min) ≤ b * (z ⬝ᵥ x₂) := mul_le_mul_of_nonneg_left h2 hb.le
    linarith [show a * (z ⬝ᵥ x_min) + b * (z ⬝ᵥ x_min) = z ⬝ᵥ x_min by
      rw [← add_mul, hab, one_mul]]
  have hPmin_comp : IsCompact Pmin :=
    hcomp.of_isClosed_subset (hclosed.inter (isClosed_eq hcont continuous_const))
      (Set.sep_subset _ _)
  obtain ⟨w, hw_Pmin⟩ := hPmin_comp.extremePoints_nonempty ⟨x_min, hx_min_P, rfl⟩
  have hw_P : w ∈ Set.extremePoints ℝ P := hPmin_ext.extremePoints_subset_extremePoints hw_Pmin
  refine ⟨hsingle_nn, v, hv_P, w, hw_P, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · exact (hmax hx).trans_eq hv_Pmax.1.2.symm
  · exact hw_Pmin.1.2.trans_le (hmin hx)
  · rw [hsingle_eq, ← hv_Pmax.1.2, ← hw_Pmin.1.2, dotProduct_sub]

/-- For a closed bounded nonempty polyhedron `P`, `directionalWidth X P` is bounded below by
`0` whenever `X` is nonempty, and satisfies monotonicity `w^X(P) ≤ w^z(P)` for every `z ∈ X`. -/
theorem directionalWidth_le_singleWidth {n : ℕ} {X : Set (Fin n → ℤ)} {P : Set (Fin n → ℝ)}
    (hclosed : IsClosed P) (hbdd : Bornology.IsBounded P) (hne : P.Nonempty)
    {z : Fin n → ℤ} (hz : z ∈ X) :
    directionalWidth X P ≤ singleWidth (fun i ↦ (z i : ℝ)) P := by
  refine csInf_le ⟨0, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨y, _, rfl⟩
  exact (singleWidth_nonneg_and_exists_extremePoints hclosed hbdd hne _).1

/-- For `X ⊆ Y` nonempty, `directionalWidth Y P ≤ directionalWidth X P`. -/
theorem directionalWidth_anti {n : ℕ} {X Y : Set (Fin n → ℤ)} {P : Set (Fin n → ℝ)}
    (hclosed : IsClosed P) (hbdd : Bornology.IsBounded P) (hne : P.Nonempty)
    (hX : X.Nonempty) (hXY : X ⊆ Y) :
    directionalWidth Y P ≤ directionalWidth X P := by
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact directionalWidth_le_singleWidth hclosed hbdd hne (hXY hz)

/-- Nonnegativity of `directionalWidth X P` on a nonempty closed bounded polyhedron `P`. -/
theorem directionalWidth_nonneg {n : ℕ} {X : Set (Fin n → ℤ)} {P : Set (Fin n → ℝ)}
    (hclosed : IsClosed P) (hbdd : Bornology.IsBounded P) (hne : P.Nonempty) :
    0 ≤ directionalWidth X P := by
  rw [directionalWidth_def]
  apply Real.sInf_nonneg
  rintro _ ⟨z, _, rfl⟩
  exact (singleWidth_nonneg_and_exists_extremePoints hclosed hbdd hne _).1

/-- Trivial width chain `w(P) ≤ w^F(A, b) ≤ w^a(P)` whenever `a ∈ facetNormals A b`. -/
theorem latticeWidth_le_facetWidth_le_singleWidth {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (polyhedron (A.map (Int.cast : ℤ → ℝ)) b))
    (hne : (polyhedron (A.map (Int.cast : ℤ → ℝ)) b).Nonempty)
    {a : Fin n → ℤ} (ha : a ∈ facetNormals A b) :
    latticeWidth (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) ≤ facetWidth A b ∧
      facetWidth A b ≤
        singleWidth (fun i ↦ (a i : ℝ)) (polyhedron (A.map (Int.cast : ℤ → ℝ)) b) := by
  refine ⟨?_, directionalWidth_le_singleWidth (isClosed_polyhedron _ _) hbdd hne ha⟩
  exact directionalWidth_anti (isClosed_polyhedron _ _) hbdd hne ⟨a, ha⟩
    fun z hz ↦ ne_zero_of_mem_facetNormals hz

/-- Attainment of `latticeWidth P` on a full-dimensional closed bounded convex set in `n ≥ 1`
(every direction outside a finite box has width exceeding an initial upper bound). -/
theorem exists_attain_latticeWidth {n : ℕ} [NeZero n] {P : Set (Fin n → ℝ)}
    (hclosed : IsClosed P) (hbdd : Bornology.IsBounded P) (hint : (interior P).Nonempty) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ singleWidth (fun i ↦ (z i : ℝ)) P = latticeWidth P := by
  have hne : P.Nonempty := hint.mono interior_subset
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let e0 : Fin n → ℤ := Pi.single 0 1
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [e0] at this
  set W0 : ℝ := singleWidth (fun i ↦ (e0 i : ℝ)) P
  have hW0_nn : 0 ≤ W0 := (singleWidth_nonneg_and_exists_extremePoints hclosed hbdd hne _).1
  obtain ⟨K, hK_pos, hK_gt⟩ : ∃ K : ℕ, 0 < K ∧ W0 < (K : ℝ) * (r / 2) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (W0 / (r / 2))
    exact ⟨max K 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), by
      have hdiv := (div_lt_iff₀ (half_pos hr_pos)).mp (lt_of_lt_of_le hK
        (Nat.cast_le (α := ℝ).mpr (le_max_left K 1)))
      linarith⟩
  let S : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun z ↦ z ≠ 0
  have he0_S : e0 ∈ S := Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (by
      by_cases hj : j = 0 <;> simp [e0, hj]; omega), he0_ne⟩
  obtain ⟨z_min, hz_min_S, hz_min⟩ :=
    S.exists_min_image (fun z ↦ singleWidth (fun i ↦ (z i : ℝ)) P) ⟨e0, he0_S⟩
  have hz_min_ne : z_min ≠ 0 := (Finset.mem_filter.mp hz_min_S).2
  have hball_bound : ∀ z : Fin n → ℤ, z ∉ S → z ≠ 0 →
      W0 < singleWidth (fun i ↦ (z i : ℝ)) P := fun z hz_not hz_ne ↦ by
    have hex : ∃ j₀ : Fin n, (K : ℤ) < |z j₀| := by
      by_contra! hall
      refine hz_not (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_Icc.mpr (abs_le.mp (hall j)), hz_ne⟩)
    obtain ⟨j₀, hj₀⟩ := hex
    let zR : Fin n → ℝ := fun i ↦ (z i : ℝ)
    let sg : ℝ := if 0 ≤ zR j₀ then 1 else -1
    let δ : Fin n → ℝ := Pi.single j₀ ((r / 2) * sg)
    have hδ_norm : ‖δ‖ < r := lt_of_le_of_lt
      ((pi_norm_le_iff_of_nonneg (half_pos hr_pos).le).mpr fun j ↦ by
        by_cases hj : j = j₀
        · subst hj
          dsimp [δ, sg]
          rw [Pi.single_eq_same]
          split_ifs <;> simp [abs_of_pos (half_pos hr_pos)]
        · simp [δ, hj, (half_pos hr_pos).le]) (by linarith)
    have hp : x₀ + δ ∈ P := hr_ball (by rw [Metric.mem_ball, dist_eq_norm]; simpa using hδ_norm)
    have hm : x₀ - δ ∈ P := hr_ball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hδ_norm)
    obtain ⟨_, v, _, w, _, hvmax, hwmin, hsw⟩ :=
      singleWidth_nonneg_and_exists_extremePoints hclosed hbdd hne zR
    have hdot_p : zR ⬝ᵥ (x₀ + δ) = zR ⬝ᵥ x₀ + (r / 2) * |zR j₀| := by
      rw [dotProduct_add]
      have hd : zR ⬝ᵥ δ = (r / 2) * |zR j₀| := by
        simp only [δ, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        dsimp [sg]; split_ifs with hnn
        · rw [abs_of_nonneg hnn]; ring
        · rw [abs_of_neg (lt_of_not_ge hnn)]; ring
      linarith
    have hdot_m : zR ⬝ᵥ (x₀ - δ) = zR ⬝ᵥ x₀ - (r / 2) * |zR j₀| := by
      rw [dotProduct_sub]
      have hd : zR ⬝ᵥ δ = (r / 2) * |zR j₀| := by
        simp only [δ, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        dsimp [sg]; split_ifs with hnn
        · rw [abs_of_nonneg hnn]; ring
        · rw [abs_of_neg (lt_of_not_ge hnn)]; ring
      linarith
    have hle_diff : r * |zR j₀| ≤ singleWidth zR P := by
      have hp' := hvmax _ hp; have hm' := hwmin _ hm
      have hvw : singleWidth zR P = zR ⬝ᵥ v - zR ⬝ᵥ w := by
        rw [hsw, dotProduct_sub]
      linarith
    have hzR_ge : ((K : ℤ) : ℝ) ≤ |zR j₀| := by
      rw [show |zR j₀| = ((|z j₀| : ℤ) : ℝ) by simp [zR]]
      exact Int.cast_le.mpr (le_of_lt hj₀)
    have hzR_pos : (0 : ℝ) < |zR j₀| := lt_of_lt_of_le (by positivity) hzR_ge
    have hhalf_lt : (K : ℝ) * (r / 2) < r * |zR j₀| := by
      have h1 : (K : ℝ) * (r / 2) ≤ |zR j₀| * (r / 2) := by
        gcongr; simpa using hzR_ge
      nlinarith
    linarith
  have hlat_eq : latticeWidth P = singleWidth (fun i ↦ (z_min i : ℝ)) P := by
    refine le_antisymm
      (directionalWidth_le_singleWidth hclosed hbdd hne hz_min_ne)
      (le_csInf ⟨singleWidth (fun i ↦ (e0 i : ℝ)) P, ⟨e0, he0_ne, rfl⟩⟩ ?_)
    rintro _ ⟨z, hz_ne, rfl⟩
    by_cases hzS : z ∈ S
    · exact hz_min z hzS
    · exact ((hz_min e0 he0_S).trans (le_of_lt (hball_bound z hzS hz_ne)))
  exact ⟨z_min, hz_min_ne, hlat_eq.symm⟩

end Width

/-! ### Lattices, RHS lattice, dual lattice, lattice bases, and pyramids -/

section LatticesAndPyramids

/-- Standard integer lattice `ℤ^n ⊆ (Fin n → ℝ)`. -/
def intLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) := Optimization.intLatticeReal (Fin n)

/-- Definitional unfolding of `intLattice`. -/
lemma intLattice_def (n : ℕ) : intLattice n = Optimization.intLatticeReal (Fin n) := by rfl

/-- Membership in `intLattice n` iff `x ∈ intPoints (Fin n)`. -/
@[simp]
lemma mem_intLattice_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ intLattice n ↔ x ∈ intPoints (Fin n) :=
  Optimization.mem_intLatticeReal_iff

/-- The lattice `Λ(A) := {x : Fin n → ℝ | ∃ y : Fin m → ℤ, (A.map Int.cast) *ᵥ x = y}`
of vectors with integral right-hand sides `A x ∈ ℤ^m`. -/
def rhsLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : AddSubgroup (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ∈ intPoints (Fin m)}
  zero_mem' := by simp [Matrix.mulVec_zero, zero_mem_intPoints]
  add_mem' hx hy := by
    change (A.map (Int.cast : ℤ → ℝ)) *ᵥ (_ + _) ∈ intPoints (Fin m)
    rw [Matrix.mulVec_add]; exact add_mem_intPoints hx hy
  neg_mem' hx := by
    change (A.map (Int.cast : ℤ → ℝ)) *ᵥ (-_) ∈ intPoints (Fin m)
    rw [Matrix.mulVec_neg]; exact neg_mem_intPoints hx

/-- Definitional unfolding of `rhsLattice`. -/
lemma rhsLattice_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (rhsLattice A : Set (Fin n → ℝ)) =
      {x : Fin n → ℝ | (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ∈ intPoints (Fin m)} := by rfl

/-- Membership in `rhsLattice A`. -/
@[simp]
lemma mem_rhsLattice_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {x : Fin n → ℝ} :
    x ∈ rhsLattice A ↔ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ∈ intPoints (Fin m) := by rfl

/-- The row integer lattice `Aᵀ ℤ^m ⊆ (Fin n → ℝ)`. -/
def rowIntLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : AddSubgroup (Fin n → ℝ) :=
  AddSubgroup.closure (Set.range fun i : Fin m ↦ fun j : Fin n ↦ (A i j : ℝ))

/-- Definitional unfolding of `rowIntLattice`. -/
lemma rowIntLattice_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    rowIntLattice A =
      AddSubgroup.closure (Set.range fun i : Fin m ↦ fun j : Fin n ↦ (A i j : ℝ)) := by rfl

/-- Dual lattice `Γ* := {x : Fin n → ℝ | ∀ y ∈ Γ, y ⬝ᵥ x ∈ ℤ}` of an additive subgroup
`Γ ≤ (Fin n → ℝ)`. -/
def dualLattice {n : ℕ} (Γ : AddSubgroup (Fin n → ℝ)) : AddSubgroup (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | ∀ y ∈ Γ, ∃ k : ℤ, (k : ℝ) = y ⬝ᵥ x}
  zero_mem' y _ := ⟨0, by simp⟩
  add_mem' hx hy y hyΓ := by
    obtain ⟨kx, hkx⟩ := hx y hyΓ; obtain ⟨ky, hky⟩ := hy y hyΓ
    exact ⟨kx + ky, by rw [dotProduct_add, Int.cast_add, hkx, hky]⟩
  neg_mem' hx y hyΓ := by
    obtain ⟨kx, hkx⟩ := hx y hyΓ
    exact ⟨-kx, by rw [dotProduct_neg, Int.cast_neg, hkx]⟩

/-- Definitional unfolding of `dualLattice`. -/
lemma dualLattice_def {n : ℕ} (Γ : AddSubgroup (Fin n → ℝ)) :
    (dualLattice Γ : Set (Fin n → ℝ)) =
      {x : Fin n → ℝ | ∀ y ∈ Γ, ∃ k : ℤ, (k : ℝ) = y ⬝ᵥ x} := by rfl

/-- Membership in `dualLattice Γ`. -/
@[simp]
lemma mem_dualLattice_iff {n : ℕ} {Γ : AddSubgroup (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ dualLattice Γ ↔ ∀ y ∈ Γ, ∃ k : ℤ, (k : ℝ) = y ⬝ᵥ x := by rfl

/-- Equation (10) of the paper: `rhsLattice A = dualLattice (rowIntLattice A)`. -/
theorem rhsLattice_eq_dualLattice_rowIntLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    rhsLattice A = dualLattice (rowIntLattice A) := by
  ext x; rw [mem_rhsLattice_iff, mem_dualLattice_iff]; refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
  · induction hy using AddSubgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨i, rfl⟩
      obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx i
      exact ⟨z, by simpa [Matrix.mulVec, dotProduct] using hz⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨k1, hk1⟩; rcases ih2 with ⟨k2, hk2⟩
      exact ⟨k1 + k2, by rw [add_dotProduct, Int.cast_add, hk1, hk2]⟩
    | neg _ _ ih => rcases ih with ⟨k, hk⟩; exact ⟨-k, by rw [neg_dotProduct, Int.cast_neg, hk]⟩
  · refine mem_intPoints_iff.mpr fun i ↦ ?_
    obtain ⟨k, hk⟩ := hx (fun j ↦ (A i j : ℝ)) (AddSubgroup.subset_closure ⟨i, rfl⟩)
    exact ⟨k, by simpa [Matrix.mulVec, dotProduct] using hk⟩

/-- Every integer vector belongs to `rhsLattice A`. -/
theorem intLattice_le_rhsLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intLattice n ≤ rhsLattice A := by
  intro x hx
  rw [mem_intLattice_iff, intPoints_def] at hx
  obtain ⟨z, rfl⟩ := hx
  refine mem_intPoints_iff.mpr fun i ↦ ⟨(A *ᵥ z) i, ?_⟩
  simp [Matrix.mulVec, dotProduct, Pi.intCastAddMonoidHom_apply]

/-- A matrix `B : Matrix (Fin n) (Fin n) ℝ` is a lattice basis of `Γ ≤ (Fin n → ℝ)` if `B` is
invertible (`B.det ≠ 0`) and `Γ` equals the integer span `{B *ᵥ z | z : Fin n → ℤ}` of its
columns. -/
def IsLatticeBasis {n : ℕ} (Γ : AddSubgroup (Fin n → ℝ)) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  B.det ≠ 0 ∧ (Γ : Set (Fin n → ℝ)) = Set.range fun z : Fin n → ℤ ↦ B *ᵥ fun j ↦ (z j : ℝ)

/-- Definitional unfolding of `IsLatticeBasis`. -/
lemma isLatticeBasis_def {n : ℕ} (Γ : AddSubgroup (Fin n → ℝ)) (B : Matrix (Fin n) (Fin n) ℝ) :
    IsLatticeBasis Γ B =
      (B.det ≠ 0 ∧
        (Γ : Set (Fin n → ℝ)) = Set.range fun z : Fin n → ℤ ↦ B *ᵥ fun j ↦ (z j : ℝ)) := by
  rfl

/-- Determinant `|det B|` of a lattice basis `B`. -/
noncomputable def latticeDet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ := |B.det|

/-- Definitional unfolding of `latticeDet`. -/
lemma latticeDet_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : latticeDet B = |B.det| := by rfl

/-- The pyramid `P(A, a, b, b_a) := {x | A *ᵥ x ≤ b ∧ a ⬝ᵥ x ≤ b_a}` defined via block
concatenation `Fin.snoc`. -/
def pyramid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin m → ℤ) (b_a : ℤ) : Set (Fin n → ℝ) :=
  intPolyhedron (Matrix.of (Fin.snoc A a)) (Fin.snoc b b_a)

/-- Definitional unfolding of `pyramid`. -/
lemma pyramid_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin m → ℤ) (b_a : ℤ) :
    pyramid A a b b_a = intPolyhedron (Matrix.of (Fin.snoc A a)) (Fin.snoc b b_a) := by rfl

/-- Membership characterization for `pyramid A a b b_a`. -/
@[simp]
lemma mem_pyramid_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ}
    {b : Fin m → ℤ} {b_a : ℤ} {x : Fin n → ℝ} :
    x ∈ pyramid A a b b_a ↔
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)) ∧
        (fun j ↦ (a j : ℝ)) ⬝ᵥ x ≤ (b_a : ℝ) := by
  rw [pyramid_def, mem_intPolyhedron_iff]
  have hrow : ∀ j : Fin m, Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a j.castSucc = A j := fun j ↦
    Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℤ) a A j
  have hlast : Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a (Fin.last m) = a :=
    Fin.snoc_last (α := fun _ ↦ Fin n → ℤ) a A
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hA, ha⟩ i ↦ ?_⟩
  · have hi := h i.castSucc
    simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
    simpa [hrow i] using hi
  · have hm := h (Fin.last m)
    simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hm ⊢
    simpa [hlast] using hm
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, hlast,
        Fin.snoc_last (α := fun _ ↦ ℤ) b_a b] using ha
    · simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, hrow j,
        Fin.snoc_castSucc (α := fun _ ↦ ℤ) b_a b j] using hA j

/-- Standing conditions for a pyramid `P(A, a, b, b_a)` with apex `v` (Section 1):
`m ≥ n`, `rank A = n`, `A *ᵥ v = b`, `-a ∈ C(A)* \ {0}`, and `b_a > a ⬝ᵥ v`. Note that `P(A, a,
b, b_a)` may be unbounded (`-a` on the boundary of `C(A)* \ {0}`), as noted at line 197. -/
def IsPyramid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin m → ℤ) (b_a : ℤ) (v : Fin n → ℝ) : Prop :=
  m ≥ n ∧ (A.map (Int.cast : ℤ → ℝ)).rank = n ∧
    (A.map (Int.cast : ℤ → ℝ)) *ᵥ v = (fun i ↦ (b i : ℝ)) ∧
    a ≠ 0 ∧ (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone ∧
    (fun j ↦ (a j : ℝ)) ⬝ᵥ v < (b_a : ℝ)

/-- Definitional unfolding of `IsPyramid`. -/
lemma isPyramid_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin m → ℤ) (b_a : ℤ) (v : Fin n → ℝ) :
    IsPyramid A a b b_a v = (m ≥ n ∧ (A.map (Int.cast : ℤ → ℝ)).rank = n ∧
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ v = (fun i ↦ (b i : ℝ)) ∧
      a ≠ 0 ∧ (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone ∧
      (fun j ↦ (a j : ℝ)) ⬝ᵥ v < (b_a : ℝ)) := by rfl

/-- Bounded (full-dimensional dual-interior) pyramid condition `-a ∈ interior C(A)*`. -/
def IsFullDimPyramid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin m → ℤ) (b_a : ℤ) (v : Fin n → ℝ) : Prop :=
  IsPyramid A a b b_a v ∧
    (fun j ↦ -(a j : ℝ)) ∈ interior (Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone)

/-- Definitional unfolding of `IsFullDimPyramid`. -/
lemma isFullDimPyramid_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin m → ℤ) (b_a : ℤ) (v : Fin n → ℝ) :
    IsFullDimPyramid A a b b_a v = (IsPyramid A a b b_a v ∧
      (fun j ↦ -(a j : ℝ)) ∈ interior (Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone)) := by
  rfl

/-- Simplex pyramid condition: `m = n` with `IsFullDimPyramid`. -/
def IsSimplexPyramid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin n → ℤ) (b_a : ℤ) (v : Fin n → ℝ) : Prop :=
  IsFullDimPyramid A a b b_a v

/-- Definitional unfolding of `IsSimplexPyramid`. -/
lemma isSimplexPyramid_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ)
    (b : Fin n → ℤ) (b_a : ℤ) (v : Fin n → ℝ) :
    IsSimplexPyramid A a b b_a v = IsFullDimPyramid A a b b_a v := by rfl

end LatticesAndPyramids

/-! ### Spindles and trivial vs. nontrivial Hilbert basis elements -/

section SpindlesAndHilbert

/-- The spindle `S(y) := {x : Fin n → ℝ | 0 ≤ A x ≤ A y}` for `A` and `y ∈ C(A)` (Section 3.1). -/
def spindle {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    0 ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ y}

/-- Definitional unfolding of `spindle`. -/
lemma spindle_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ) :
    spindle A y =
      {x : Fin n → ℝ |
        0 ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
          (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ y} := by rfl

/-- Membership characterization for `spindle A y`. -/
@[simp]
lemma mem_spindle_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {y x : Fin n → ℝ} :
    x ∈ spindle A y ↔
      0 ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
        (A.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ y := by rfl

/-- Every spindle `spindle A y` is convex. -/
theorem convex_spindle {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ) :
    Convex ℝ (spindle A y) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_spindle_iff, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  refine ⟨add_nonneg (smul_nonneg ha hx₁.1) (smul_nonneg hb hx₂.1), ?_⟩
  have h1 := smul_le_smul_of_nonneg_left hx₁.2 ha
  have h2 := smul_le_smul_of_nonneg_left hx₂.2 hb
  have hcomb : a • ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) + b • ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) =
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ y := by
    rw [← add_smul, hab, one_smul]
  exact hcomb ▸ add_le_add h1 h2

/-- Symmetry of the spindle under `x ↦ y - x`. -/
theorem sub_mem_spindle_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {y x : Fin n → ℝ} :
    y - x ∈ spindle A y ↔ x ∈ spindle A y := by
  simp only [mem_spindle_iff, Matrix.mulVec_sub, sub_nonneg, sub_le_self_iff]
  exact And.comm

/-- Characterization (12) of the paper: `h` is a Hilbert basis element of `(C(A), Λ)` iff
`h ≠ 0`, `h ∈ C(A) ∩ Λ`, and `spindle A h ∩ Λ = {0, h}`. -/
theorem isHilbertBasisElem_iff_spindle_inter_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {Λ : AddSubgroup (Fin n → ℝ)} {h : Fin n → ℝ} :
    Optimization.IsHilbertBasisElem (A.map (Int.cast : ℤ → ℝ)).nonnegCone Λ h ↔
      h ≠ 0 ∧ h ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone ∧ h ∈ Λ ∧
        spindle A h ∩ (Λ : Set (Fin n → ℝ)) = {0, h} := by
  rw [Optimization.isHilbertBasisElem_iff]
  refine ⟨fun ⟨hh0, hhC, hhΛ, hirr⟩ ↦ ⟨hh0, hhC, hhΛ, ?_⟩, fun ⟨hh0, hhC, hhΛ, heq⟩ ↦ ?_⟩
  · have hhC' : 0 ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ h := Matrix.mem_nonnegCone_iff.mp hhC
    refine Set.Subset.antisymm (fun x ⟨hx_sp, hxΛ⟩ ↦ ?_) ?_
    · have hsubC : h - x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
        rw [Matrix.mem_nonnegCone_iff, Matrix.mulVec_sub, sub_nonneg]; exact hx_sp.2
      have hxC : x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone :=
        Matrix.mem_nonnegCone_iff.mpr hx_sp.1
      rcases hirr x (h - x) hxC hxΛ hsubC (Λ.sub_mem hhΛ hxΛ) (add_sub_cancel x h).symm with
        rfl | h0
      · simp
      · right; exact (sub_eq_zero.mp h0).symm
    · rintro x (rfl | rfl)
      · exact ⟨⟨by simp [Matrix.mulVec_zero], by simp [Matrix.mulVec_zero, hhC']⟩, Λ.zero_mem⟩
      · exact ⟨⟨hhC', le_rfl⟩, hhΛ⟩
  · refine ⟨hh0, hhC, hhΛ, fun z₁ z₂ hz₁C hz₁Λ hz₂C hz₂Λ hsum ↦ ?_⟩
    have hz₁_sp : z₁ ∈ spindle A h := by
      refine ⟨Matrix.mem_nonnegCone_iff.mp hz₁C, ?_⟩
      have hsub : (A.map (Int.cast : ℤ → ℝ)) *ᵥ h - (A.map (Int.cast : ℤ → ℝ)) *ᵥ z₁ =
          (A.map (Int.cast : ℤ → ℝ)) *ᵥ z₂ := by
        rw [← Matrix.mulVec_sub, hsum, add_sub_cancel_left]
      rw [← sub_nonneg, hsub]
      exact Matrix.mem_nonnegCone_iff.mp hz₂C
    have hz₁_mem : z₁ ∈ ({0, h} : Set (Fin n → ℝ)) := heq ▸ ⟨hz₁_sp, hz₁Λ⟩
    rcases Set.mem_insert_iff.mp hz₁_mem with rfl | h_eq
    · exact Or.inl rfl
    · right; have hz₁h : z₁ = h := Set.mem_singleton_iff.mp h_eq
      rw [hz₁h] at hsum
      exact add_left_cancel (show h + z₂ = h + 0 by rw [← hsum, add_zero])

/-- Predicate: `h` is a **trivial** Hilbert basis element of `C(A)` if `h` lies on an extremal ray
of `C(A)` (`IsExtremalRayGen`). -/
def IsTrivialHilbertElem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (h : Fin n → ℝ) : Prop :=
  (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen h

/-- Definitional unfolding of `IsTrivialHilbertElem`. -/
lemma isTrivialHilbertElem_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (h : Fin n → ℝ) :
    IsTrivialHilbertElem A h =
      (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen h := by rfl

/-- Predicate: `h` is a **nontrivial** Hilbert basis element of `(C(A), Λ)` if `h` is a Hilbert
basis element that does not lie on an extremal ray. -/
def IsNontrivialHilbertElem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (Λ : AddSubgroup (Fin n → ℝ)) (h : Fin n → ℝ) : Prop :=
  Optimization.IsHilbertBasisElem (A.map (Int.cast : ℤ → ℝ)).nonnegCone Λ h ∧
    ¬ IsTrivialHilbertElem A h

/-- Definitional unfolding of `IsNontrivialHilbertElem`. -/
lemma isNontrivialHilbertElem_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (Λ : AddSubgroup (Fin n → ℝ)) (h : Fin n → ℝ) :
    IsNontrivialHilbertElem A Λ h =
      (Optimization.IsHilbertBasisElem (A.map (Int.cast : ℤ → ℝ)).nonnegCone Λ h ∧
        ¬ IsTrivialHilbertElem A h) := by rfl

end SpindlesAndHilbert

end Papers.arxiv_2110_02893
