module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Hyperplane Arrangements in General Position

This module formalizes affine hyperplane arrangements in Euclidean space
`EuclideanSpace ℝ (Fin d)`, centrality, general position, linear-independence characterizations,
and stability under replacing a hyperplane normal by adding linear combinations of lower-level or
other hyperplane normals.

## Main declarations

* `Papers.arxiv_2111_10489.hyperplaneSet`, `Papers.arxiv_2111_10489.hyperplaneSubspace`:
  affine hyperplane sets and bundled `AffineSubspace`s
  `{x : EuclideanSpace ℝ (Fin d) | inner ℝ a x = b}`, with direction identifications
  `direction_hyperplaneSubspace_of_mem` and `direction_iInf_hyperplaneSubspace_of_mem`.
* `Papers.arxiv_2111_10489.IsCentralArrangement`,
  `Papers.arxiv_2111_10489.IsInGeneralPosition`: centrality and general position for finite
  hyperplane arrangements in `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2111_10489.isCentralArrangement_and_isInGeneralPosition_iff_linearIndependent`,
  `Papers.arxiv_2111_10489.isInGeneralPosition_of_mem_iInter_of_linearIndependent`,
  `Papers.arxiv_2111_10489.linearIndependent_of_isCentralArrangement_of_isInGeneralPosition`,
  `Papers.arxiv_2111_10489.card_le_of_isCentralArrangement_of_isInGeneralPosition`,
  `Papers.arxiv_2111_10489.isInGeneralPosition_finTwo_properties`: equivalence between general
  position and linear independence of normal vectors for central arrangements, together with the
  planar characterization.
* `Papers.arxiv_2111_10489.isInGeneralPosition_snoc_add_sum`,
  `Papers.arxiv_2111_10489.isInGeneralPosition_snoc_add_sum_dim`,
  `Papers.arxiv_2111_10489.isInGeneralPosition_replace_add_sum`,
  `Papers.arxiv_2111_10489.linearIndependent_of_graded_sub_mem_span`,
  `Papers.arxiv_2111_10489.isInGeneralPosition_of_graded_sub_mem_span`: preservation of
  centrality and general position under adding linear combinations of other (or strictly
  lower-level) hyperplane equations.

## Source correspondence

Corresponds to `embedded.tex` (`arXiv:2111.10489v1`), Section 3.2,
lines 178–191 (``, planar general-position discussion, and the
central arrangement machinery used for ``).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_10489

open scoped InnerProductSpace RealInnerProductSpace

section Hyperplanes

/-- The affine hyperplane `{x ∈ ℝ^d | ⟪a, x⟫ = b}` in `EuclideanSpace ℝ (Fin d)`. -/
def hyperplaneSet {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | inner ℝ a x = b}

/-- Definitional unfolding of `hyperplaneSet`. -/
theorem hyperplaneSet_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    hyperplaneSet a b = {x | inner ℝ a x = b} := rfl

@[simp, grind =]
theorem mem_hyperplaneSet_iff {d : ℕ} {a x : EuclideanSpace ℝ (Fin d)} {b : ℝ} :
    x ∈ hyperplaneSet a b ↔ inner ℝ a x = b := Iff.rfl

/-- Membership in `hyperplaneSet a b` expressed in terms of the Euclidean dot product. -/
theorem mem_hyperplaneSet_iff_dotProduct {d : ℕ} {a x : EuclideanSpace ℝ (Fin d)} {b : ℝ} :
    x ∈ hyperplaneSet a b ↔ a.ofLp ⬝ᵥ x.ofLp = b := by
  rw [mem_hyperplaneSet_iff, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- The affine hyperplane `{x ∈ ℝ^d | ⟪a, x⟫ = b}` bundled as an `AffineSubspace`. -/
noncomputable def hyperplaneSubspace {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := hyperplaneSet a b
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    rw [mem_hyperplaneSet_iff] at hp₁ hp₂ hp₃ ⊢
    change inner ℝ a (c • (p₁ - p₂) + p₃) = b
    rw [inner_add_right, inner_smul_right, inner_sub_right, hp₁, hp₂, hp₃]
    ring

/-- Definitional unfolding of the carrier of `hyperplaneSubspace`. -/
theorem hyperplaneSubspace_carrier_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (hyperplaneSubspace a b).carrier = hyperplaneSet a b := rfl

@[simp, grind =]
theorem coe_hyperplaneSubspace {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (hyperplaneSubspace a b : Set (EuclideanSpace ℝ (Fin d))) = hyperplaneSet a b := rfl

@[simp, grind =]
theorem mem_hyperplaneSubspace_iff {d : ℕ} {a x : EuclideanSpace ℝ (Fin d)} {b : ℝ} :
    x ∈ hyperplaneSubspace a b ↔ inner ℝ a x = b := Iff.rfl

/-- Whenever `hyperplaneSet a b` contains a point `x₀`, the direction of `hyperplaneSubspace a b`
is the orthogonal complement `(Submodule.span ℝ {a})ᗮ`. -/
theorem direction_hyperplaneSubspace_of_mem {d : ℕ} {a x₀ : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hx₀ : x₀ ∈ hyperplaneSet a b) :
    (hyperplaneSubspace a b).direction = (Submodule.span ℝ ({a} : Set _))ᗮ := by
  ext v
  have hx₀' : x₀ ∈ hyperplaneSubspace a b := hx₀
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx₀', mem_hyperplaneSubspace_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  change inner ℝ a (v + x₀) = b ↔ inner ℝ a v = 0
  rw [inner_add_right, mem_hyperplaneSet_iff.mp hx₀]
  constructor <;> intro h <;> linarith

/-- Whenever a finite intersection of hyperplanes contains a point `x₀`, the direction of the
corresponding infimum of affine subspaces equals the orthogonal complement of the span of their
normal vectors. -/
theorem direction_iInf_hyperplaneSubspace_of_mem {d : ℕ} {ι : Type*}
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ} {J : Finset ι}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ ⋂ i ∈ J, hyperplaneSet (a i) (b i)) :
    (⨅ i ∈ J, hyperplaneSubspace (a i) (b i)).direction =
      (Submodule.span ℝ (a '' (J : Set ι)))ᗮ := by
  have hx₀_mem : ∀ i ∈ J, x₀ ∈ hyperplaneSet (a i) (b i) := by
    simpa only [Set.mem_iInter] using hx₀
  have hmem_inf : x₀ ∈ ⨅ i ∈ J, hyperplaneSubspace (a i) (b i) := by
    rw [AffineSubspace.mem_iInf_iff]
    intro i
    rw [AffineSubspace.mem_iInf_iff]
    intro hi
    exact hx₀_mem i hi
  rw [AffineSubspace.direction_iInf_of_mem_iInf _ x₀ hmem_inf]
  have hstep : ∀ i : ι,
      (⨅ (_ : i ∈ J), hyperplaneSubspace (a i) (b i)).direction =
        ⨅ (_ : i ∈ J), (hyperplaneSubspace (a i) (b i)).direction := by
    intro i
    by_cases hi : i ∈ J
    · exact AffineSubspace.direction_iInf_of_mem _ x₀ (fun _ ↦ hx₀_mem i hi)
    · simp [hi]
  simp_rw [hstep]
  ext v
  simp only [Submodule.mem_iInf, Submodule.mem_orthogonal]
  constructor
  · intro hv u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, hi, rfl⟩
      have hdir : (hyperplaneSubspace (a i) (b i)).direction =
          (Submodule.span ℝ ({a i} : Set _))ᗮ :=
        direction_hyperplaneSubspace_of_mem (hx₀_mem i hi)
      have hvi : v ∈ (Submodule.span ℝ ({a i} : Set _))ᗮ := hdir ▸ hv i hi
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvi)
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx
      rw [inner_smul_left, hx, mul_zero]
  · intro hv i hi
    rw [direction_hyperplaneSubspace_of_mem (hx₀_mem i hi),
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hv (a i) (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- A family of affine hyperplanes in `EuclideanSpace ℝ (Fin d)` is a central arrangement if all
hyperplanes share at least one common point. -/
def IsCentralArrangement {d : ℕ} {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ) :
    Prop :=
  (⋂ i : ι, hyperplaneSet (a i) (b i)).Nonempty

/-- Definitional unfolding of `IsCentralArrangement`. -/
theorem isCentralArrangement_def {d : ℕ} {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin d))
    (b : ι → ℝ) :
    IsCentralArrangement a b ↔ (⋂ i : ι, hyperplaneSet (a i) (b i)).Nonempty := Iff.rfl

@[simp, grind =]
theorem isCentralArrangement_iff {d : ℕ} {ι : Type*} {a : ι → EuclideanSpace ℝ (Fin d)}
    {b : ι → ℝ} :
    IsCentralArrangement a b ↔
      ∃ x₀ : EuclideanSpace ℝ (Fin d), ∀ i : ι, inner ℝ (a i) x₀ = b i := by
  simp only [IsCentralArrangement, Set.Nonempty, Set.mem_iInter, mem_hyperplaneSet_iff]

/-- A family of affine hyperplanes in `EuclideanSpace ℝ (Fin d)` is in general position if every
finite subset `J` with `|J| ≤ d` has a nonempty intersection of direction dimension `d - |J|`, and
every finite subset `J` with `|J| > d` has empty intersection. -/
def IsInGeneralPosition {d : ℕ} {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin d))
    (b : ι → ℝ) : Prop :=
  ∀ J : Finset ι,
    (J.card ≤ d →
      (⋂ i ∈ J, hyperplaneSet (a i) (b i)).Nonempty ∧
        Module.finrank ℝ (⨅ i ∈ J, hyperplaneSubspace (a i) (b i)).direction = d - J.card) ∧
    (d < J.card → (⋂ i ∈ J, hyperplaneSet (a i) (b i)) = ∅)

/-- Definitional unfolding of `IsInGeneralPosition`. -/
theorem isInGeneralPosition_def {d : ℕ} {ι : Type*}
    (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ) :
    IsInGeneralPosition a b ↔
      ∀ J : Finset ι,
        (J.card ≤ d →
          (⋂ i ∈ J, hyperplaneSet (a i) (b i)).Nonempty ∧
            Module.finrank ℝ (⨅ i ∈ J, hyperplaneSubspace (a i) (b i)).direction = d - J.card) ∧
        (d < J.card → (⋂ i ∈ J, hyperplaneSet (a i) (b i)) = ∅) := Iff.rfl

@[simp, grind =]
theorem isInGeneralPosition_iff {d : ℕ} {ι : Type*}
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ} :
    IsInGeneralPosition a b ↔
      ∀ J : Finset ι,
        (J.card ≤ d →
          (⋂ i ∈ J, hyperplaneSet (a i) (b i)).Nonempty ∧
            Module.finrank ℝ (⨅ i ∈ J, hyperplaneSubspace (a i) (b i)).direction = d - J.card) ∧
        (d < J.card → (⋂ i ∈ J, hyperplaneSet (a i) (b i)) = ∅) := Iff.rfl

end Hyperplanes

section LinearIndependence

private lemma finrank_orthogonal_span_image {d : ℕ} {ι : Type*}
    (a : ι → EuclideanSpace ℝ (Fin d)) (J : Finset ι) :
    Module.finrank ℝ (Submodule.span ℝ (a '' (J : Set ι))) +
      Module.finrank ℝ (Submodule.span ℝ (a '' (J : Set ι)))ᗮ = d := by
  have h := (Submodule.span ℝ (a '' (J : Set ι))).finrank_add_finrank_orthogonal
  rwa [finrank_euclideanSpace_fin] at h

/-- If a finite family of affine hyperplanes meets at a common point `x₀` and has linearly
independent normal vectors, then the family is in general position. -/
theorem isInGeneralPosition_of_mem_iInter_of_linearIndependent {d : ℕ} {ι : Type*} [Finite ι]
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i : ι, x₀ ∈ hyperplaneSet (a i) (b i)) (hli : LinearIndependent ℝ a) :
    IsInGeneralPosition a b := by
  have : Fintype ι := Fintype.ofFinite ι
  have hcard_le : Fintype.card ι ≤ d := by
    have h := hli.fintype_card_le_finrank
    rwa [finrank_euclideanSpace_fin] at h
  intro J
  constructor
  · intro _
    have hx₀J : x₀ ∈ ⋂ i ∈ J, hyperplaneSet (a i) (b i) := by
      simp only [Set.mem_iInter]
      intro i _
      exact hx₀ i
    refine ⟨⟨x₀, hx₀J⟩, ?_⟩
    rw [direction_iInf_hyperplaneSubspace_of_mem hx₀J]
    have hliJ : LinearIndependent ℝ (fun i : J ↦ a i.1) :=
      hli.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun i : J ↦ a i.1) = a '' (J : Set ι) := by
      ext v
      simp
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (a '' (J : Set ι))) = J.card := by
      rw [← hrange, finrank_span_eq_card hliJ, Fintype.card_coe]
    have hadd := finrank_orthogonal_span_image a J
    omega
  · intro hlt
    have hle : J.card ≤ Fintype.card ι := J.card_le_univ
    omega

/-- If a finite central arrangement of hyperplanes is in general position, then its normal vectors
are linearly independent. -/
theorem linearIndependent_of_isCentralArrangement_of_isInGeneralPosition {d : ℕ} {ι : Type*}
    [Finite ι] {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ}
    (hcent : IsCentralArrangement a b) (hgp : IsInGeneralPosition a b) :
    LinearIndependent ℝ a := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := hcent
  have hx₀_univ : x₀ ∈ ⋂ i ∈ (Finset.univ : Finset ι), hyperplaneSet (a i) (b i) := by
    simpa only [Set.mem_iInter, Finset.mem_univ, forall_true_left] using hx₀
  have hcard_le : Fintype.card ι ≤ d := by
    by_contra hgt
    have hlt : d < (Finset.univ : Finset ι).card := by
      simpa only [Finset.card_univ] using Nat.lt_of_not_ge hgt
    have hempty := (hgp Finset.univ).2 hlt
    rw [hempty] at hx₀_univ
    exact hx₀_univ
  have hdim := ((hgp Finset.univ).1 (by simpa only [Finset.card_univ] using hcard_le)).2
  rw [direction_iInf_hyperplaneSubspace_of_mem hx₀_univ, Finset.card_univ] at hdim
  have hadd := finrank_orthogonal_span_image a Finset.univ
  have hspan_card : Module.finrank ℝ (Submodule.span ℝ (Set.range a)) = Fintype.card ι := by
    have himg : a '' ((Finset.univ : Finset ι) : Set ι) = Set.range a := by simp
    rw [himg] at hadd hdim
    omega
  exact linearIndependent_iff_card_eq_finrank_span.mpr hspan_card.symm

/-- For a finite central hyperplane arrangement in `EuclideanSpace ℝ (Fin d)`, general position is
equivalent to linear independence of the normal vectors. -/
theorem isCentralArrangement_and_isInGeneralPosition_iff_linearIndependent {d : ℕ} {ι : Type*}
    [Finite ι] {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ} :
    IsCentralArrangement a b ∧ IsInGeneralPosition a b ↔
      IsCentralArrangement a b ∧ LinearIndependent ℝ a := by
  constructor
  · rintro ⟨hcent, hgp⟩
    exact ⟨hcent, linearIndependent_of_isCentralArrangement_of_isInGeneralPosition hcent hgp⟩
  · rintro ⟨hcent, hli⟩
    obtain ⟨x₀, hx₀⟩ := hcent
    refine ⟨⟨x₀, hx₀⟩,
      isInGeneralPosition_of_mem_iInter_of_linearIndependent (x₀ := x₀) ?_ hli⟩
    simpa only [Set.mem_iInter] using hx₀

/-- A finite central hyperplane arrangement in general position in `EuclideanSpace ℝ (Fin d)` has
at most `d` hyperplanes. -/
theorem card_le_of_isCentralArrangement_of_isInGeneralPosition {d : ℕ} {ι : Type*} [Fintype ι]
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ}
    (hcent : IsCentralArrangement a b) (hgp : IsInGeneralPosition a b) :
    Fintype.card ι ≤ d := by
  have hli := linearIndependent_of_isCentralArrangement_of_isInGeneralPosition hcent hgp
  have h := hli.fintype_card_le_finrank
  rwa [finrank_euclideanSpace_fin] at h

/-- Planar benchmark in `ℝ²`: if a family of lines in `EuclideanSpace ℝ (Fin 2)` is in general
position, then (i) every normal vector is nonzero, (ii) any two distinct lines intersect with
linearly independent normals (neither parallel nor coincident), and (iii) no three distinct lines
are concurrent. -/
theorem isInGeneralPosition_finTwo_properties {ι : Type*}
    {a : ι → EuclideanSpace ℝ (Fin 2)} {b : ι → ℝ} (hgp : IsInGeneralPosition a b) :
    (∀ i : ι, a i ≠ 0) ∧
    (∀ {i j : ι}, i ≠ j →
      (hyperplaneSet (a i) (b i) ∩ hyperplaneSet (a j) (b j)).Nonempty ∧
        LinearIndependent ℝ ![a i, a j]) ∧
    (∀ {i j k : ι}, i ≠ j → i ≠ k → j ≠ k →
      hyperplaneSet (a i) (b i) ∩ hyperplaneSet (a j) (b j) ∩ hyperplaneSet (a k) (b k) = ∅) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h1 := (hgp {i}).1 (by simp)
    obtain ⟨x₀, hx₀⟩ := h1.1
    have hdim := h1.2
    rw [direction_iInf_hyperplaneSubspace_of_mem hx₀, Finset.card_singleton] at hdim
    have hadd := finrank_orthogonal_span_image a {i}
    intro hzero
    have hspan_zero :
        Module.finrank ℝ (Submodule.span ℝ (a '' (({i} : Finset ι) : Set ι))) = 0 := by
      simp [hzero]
    omega
  · intro i j hij
    have hcard : ({i, j} : Finset ι).card = 2 := Finset.card_pair hij
    have h2 := (hgp {i, j}).1 (by omega)
    obtain ⟨x₀, hx₀⟩ := h2.1
    have hinter_eq : (⋂ t ∈ ({i, j} : Finset ι), hyperplaneSet (a t) (b t)) =
        hyperplaneSet (a i) (b i) ∩ hyperplaneSet (a j) (b j) := by
      ext x
      simp
    refine ⟨hinter_eq ▸ ⟨x₀, hx₀⟩, ?_⟩
    have hdim := h2.2
    rw [direction_iInf_hyperplaneSubspace_of_mem hx₀, hcard] at hdim
    have hadd := finrank_orthogonal_span_image a {i, j}
    have hspan_dim :
        Module.finrank ℝ (Submodule.span ℝ (a '' (({i, j} : Finset ι) : Set ι))) = 2 := by
      omega
    have hrange : Set.range (![a i, a j] : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
        a '' (({i, j} : Finset ι) : Set ι) := by
      ext v
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨j, Or.inr rfl, rfl⟩
      · rintro ⟨t, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [linearIndependent_iff_card_eq_finrank_span, hrange]
    change Fintype.card (Fin 2) =
      Module.finrank ℝ (Submodule.span ℝ (a '' (({i, j} : Finset ι) : Set ι)))
    rw [hspan_dim, Fintype.card_fin]
  · intro i j k hij hik hjk
    have hcard : ({i, j, k} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
      simp [hij, hik]
    have hempty := (hgp {i, j, k}).2 (by omega)
    ext x
    constructor
    · intro hx
      have hx' : x ∈ ⋂ t ∈ ({i, j, k} : Finset ι), hyperplaneSet (a t) (b t) := by
        simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton]
        rintro t (rfl | rfl | rfl)
        · exact hx.1.1
        · exact hx.1.2
        · exact hx.2
      rw [hempty] at hx'
      exact hx'
    · intro hx
      exact False.elim hx

end LinearIndependence

section GeneralPositionInvariance

private lemma linearIndependent_replace_add_sum {d : ℕ} {ι : Type*} [Finite ι]
    {a a' : ι → EuclideanSpace ℝ (Fin d)} {i₀ : ι} {A : Finset ι} {w : ι → ℝ}
    (hli : LinearIndependent ℝ a) (hi₀ : i₀ ∉ A)
    (hother : ∀ i : ι, i ≠ i₀ → a' i = a i)
    (hat : a' i₀ = a i₀ + ∑ j ∈ A, w j • a j) :
    LinearIndependent ℝ a' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  let c' : ι → ℝ := fun j ↦ c j + if j ∈ A then c i₀ * w j else 0
  have hsum : ∑ j : ι, c' j • a j = 0 := by
    have hsplit : ∑ j : ι, c j • a' j =
        c i₀ • a' i₀ + ∑ j ∈ Finset.univ.erase i₀, c j • a' j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j • a' j) (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, c j • a' j =
        ∑ j ∈ Finset.univ.erase i₀, c j • a j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hother j (Finset.ne_of_mem_erase hj)]
    have hcomb : ∑ j : ι, c j • a' j =
        ∑ j : ι, c j • a j + ∑ j ∈ A, (c i₀ * w j) • a j := by
      rw [hsplit, hrest, hat, smul_add, Finset.smul_sum]
      simp_rw [smul_smul]
      rw [add_right_comm, Finset.add_sum_erase Finset.univ (fun j ↦ c j • a j) (Finset.mem_univ i₀)]
    have hite : ∑ j : ι, (if j ∈ A then c i₀ * w j else 0) • a j =
        ∑ j ∈ A, (c i₀ * w j) • a j := by
      simp_rw [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    calc
      ∑ j : ι, c' j • a j
          = ∑ j : ι, (c j • a j + (if j ∈ A then c i₀ * w j else 0) • a j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [c', add_smul]
      _ = ∑ j : ι, c j • a j + ∑ j : ι, (if j ∈ A then c i₀ * w j else 0) • a j := by
            rw [Finset.sum_add_distrib]
      _ = ∑ j : ι, c j • a j + ∑ j ∈ A, (c i₀ * w j) • a j := by rw [hite]
      _ = ∑ j : ι, c j • a' j := hcomb.symm
      _ = 0 := hc
  have hc'_zero : ∀ j : ι, c' j = 0 := hli c' hsum
  have hci₀ : c i₀ = 0 := by
    simpa [c', hi₀] using hc'_zero i₀
  intro j
  simpa [c', hci₀] using hc'_zero j

/-- Single-index general-position invariance: given a central arrangement `(a, b)` in general
position and an index `i₀ ∉ A`, replacing the `i₀`-th hyperplane equation by adding a linear
combination `∑ j ∈ A, w j • (a j, b j)` preserves both centrality and general position. -/
theorem isInGeneralPosition_replace_add_sum {d : ℕ} {ι : Type*} [Finite ι]
    {a a' : ι → EuclideanSpace ℝ (Fin d)} {b b' : ι → ℝ} {i₀ : ι} {A : Finset ι} {w : ι → ℝ}
    (hcent : IsCentralArrangement a b) (hgp : IsInGeneralPosition a b) (hi₀ : i₀ ∉ A)
    (hother : ∀ i : ι, i ≠ i₀ → a' i = a i ∧ b' i = b i)
    (hat : a' i₀ = a i₀ + ∑ j ∈ A, w j • a j)
    (hbat : b' i₀ = b i₀ + ∑ j ∈ A, w j * b j) :
    IsCentralArrangement a' b' ∧ IsInGeneralPosition a' b' := by
  obtain ⟨x₀, hx₀⟩ := isCentralArrangement_iff.mp hcent
  have hli := linearIndependent_of_isCentralArrangement_of_isInGeneralPosition hcent hgp
  have hli' : LinearIndependent ℝ a' :=
    linearIndependent_replace_add_sum hli hi₀ (fun i hi ↦ (hother i hi).1) hat
  have hx₀' : ∀ i : ι, x₀ ∈ hyperplaneSet (a' i) (b' i) := by
    intro i
    rw [mem_hyperplaneSet_iff]
    by_cases hi : i = i₀
    · subst hi
      rw [hat, hbat, inner_add_left, sum_inner, hx₀ i]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, hx₀ j]
    · rw [(hother i hi).1, (hother i hi).2]
      exact hx₀ i
  have hcent' : IsCentralArrangement a' b' :=
    isCentralArrangement_iff.mpr ⟨x₀, fun i ↦ mem_hyperplaneSet_iff.mp (hx₀' i)⟩
  exact ⟨hcent', isInGeneralPosition_of_mem_iInter_of_linearIndependent hx₀' hli'⟩

/-- Adding a linear combination of the first `n` hyperplane equations to the last hyperplane in a
central general-position arrangement of `n + 1` hyperplanes in `EuclideanSpace ℝ (Fin d)`
preserves both centrality and general position. -/
theorem isInGeneralPosition_snoc_add_sum {d n : ℕ}
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {b : Fin (n + 1) → ℝ}
    (hcent : IsCentralArrangement a b) (hgp : IsInGeneralPosition a b)
    (A : Finset (Fin n)) (w : Fin n → ℝ) :
    IsCentralArrangement
        (Fin.snoc (Fin.init a) (a (Fin.last n) + ∑ i ∈ A, w i • a i.castSucc))
        (Fin.snoc (Fin.init b) (b (Fin.last n) + ∑ i ∈ A, w i * b i.castSucc)) ∧
      IsInGeneralPosition
        (Fin.snoc (Fin.init a) (a (Fin.last n) + ∑ i ∈ A, w i • a i.castSucc))
        (Fin.snoc (Fin.init b) (b (Fin.last n) + ∑ i ∈ A, w i * b i.castSucc)) := by
  let a' : Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.snoc (Fin.init a) (a (Fin.last n) + ∑ i ∈ A, w i • a i.castSucc)
  let b' : Fin (n + 1) → ℝ :=
    Fin.snoc (Fin.init b) (b (Fin.last n) + ∑ i ∈ A, w i * b i.castSucc)
  let A' : Finset (Fin (n + 1)) := A.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let w' : Fin (n + 1) → ℝ := Fin.snoc w 0
  have hlast_notMem : Fin.last n ∉ A' := by
    simp only [A', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro i _
    exact Fin.castSucc_ne_last i
  have hother : ∀ i : Fin (n + 1), i ≠ Fin.last n → a' i = a i ∧ b' i = b i := by
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp [a', b', Fin.init]
  have hat : a' (Fin.last n) = a (Fin.last n) + ∑ j ∈ A', w' j • a j := by
    simp only [a', A', w', Fin.snoc_last, Finset.sum_map, Function.Embedding.coeFn_mk,
      Fin.snoc_castSucc]
  have hbat : b' (Fin.last n) = b (Fin.last n) + ∑ j ∈ A', w' j * b j := by
    simp only [b', A', w', Fin.snoc_last, Finset.sum_map, Function.Embedding.coeFn_mk,
      Fin.snoc_castSucc]
  exact isInGeneralPosition_replace_add_sum hcent hgp hlast_notMem hother hat hbat

/-- Ambient-dimension specialization (`d = n + 1`) of `isInGeneralPosition_snoc_add_sum`: for a
central arrangement of `n + 1` hyperplanes in `EuclideanSpace ℝ (Fin (n + 1))` in general
position, replacing the last hyperplane by adding any linear combination of a subset of the
preceding hyperplanes preserves centrality and general position. -/
theorem isInGeneralPosition_snoc_add_sum_dim {n : ℕ}
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))} {b : Fin (n + 1) → ℝ}
    (hcent : IsCentralArrangement a b) (hgp : IsInGeneralPosition a b)
    (A : Finset (Fin n)) (w : Fin n → ℝ) :
    IsCentralArrangement
        (Fin.snoc (Fin.init a) (a (Fin.last n) + ∑ i ∈ A, w i • a i.castSucc))
        (Fin.snoc (Fin.init b) (b (Fin.last n) + ∑ i ∈ A, w i * b i.castSucc)) ∧
      IsInGeneralPosition
        (Fin.snoc (Fin.init a) (a (Fin.last n) + ∑ i ∈ A, w i • a i.castSucc))
        (Fin.snoc (Fin.init b) (b (Fin.last n) + ∑ i ∈ A, w i * b i.castSucc)) :=
  isInGeneralPosition_snoc_add_sum hcent hgp A w

/-- Graded unitriangular preservation of linear independence: if `a : ι → EuclideanSpace ℝ (Fin d)`
is linearly independent and `a' i - a i` lies in the span of `{a j | level j < level i}` for each
`i`, then `a'` is also linearly independent. -/
theorem linearIndependent_of_graded_sub_mem_span {d : ℕ} {ι : Type*} [Finite ι]
    (level : ι → ℕ) {a a' : ι → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ a)
    (hdiff : ∀ i : ι, a' i - a i ∈ Submodule.span ℝ {v | ∃ j : ι, level j < level i ∧ v = a j}) :
    LinearIndependent ℝ a' := by
  have : Fintype ι := Fintype.ofFinite ι
  have hspan_eq : ∀ k : ℕ,
      Submodule.span ℝ {v | ∃ i : ι, level i < k ∧ v = a i} =
        Submodule.span ℝ {v | ∃ i : ι, level i < k ∧ v = a' i} := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        have hlt : ∀ j : ι, level j < level i → level j < k := fun j hj ↦ by omega
        have hsub : Submodule.span ℝ {v | ∃ j : ι, level j < level i ∧ v = a j} ≤
            Submodule.span ℝ {v | ∃ j : ι, level j < k ∧ v = a j} :=
          Submodule.span_mono (fun _ ⟨j, hj, hv⟩ ↦ ⟨j, hlt j hj, hv⟩)
        have hmono : Submodule.span ℝ {v | ∃ j : ι, level j < k ∧ v = a' j} ≤
            Submodule.span ℝ {v | ∃ j : ι, level j < k + 1 ∧ v = a' j} :=
          Submodule.span_mono (fun _ ⟨j, hj, hv⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hv⟩)
        have hd : a' i - a i ∈ Submodule.span ℝ {v | ∃ j : ι, level j < k + 1 ∧ v = a' j} :=
          hmono (ih ▸ hsub (hdiff i))
        have ha' : a' i ∈ Submodule.span ℝ {v | ∃ j : ι, level j < k + 1 ∧ v = a' j} :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        have hsum : a' i - (a' i - a i) = a i := by abel
        exact hsum ▸ Submodule.sub_mem _ ha' hd
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        have hlt : ∀ j : ι, level j < level i → level j < k + 1 := fun j hj ↦ by omega
        have hsub : Submodule.span ℝ {v | ∃ j : ι, level j < level i ∧ v = a j} ≤
            Submodule.span ℝ {v | ∃ j : ι, level j < k + 1 ∧ v = a j} :=
          Submodule.span_mono (fun _ ⟨j, hj, hv⟩ ↦ ⟨j, hlt j hj, hv⟩)
        have hd : a' i - a i ∈ Submodule.span ℝ {v | ∃ j : ι, level j < k + 1 ∧ v = a j} :=
          hsub (hdiff i)
        have ha : a i ∈ Submodule.span ℝ {v | ∃ j : ι, level j < k + 1 ∧ v = a j} :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        have hsum : a i + (a' i - a i) = a' i := by abel
        exact hsum ▸ Submodule.add_mem _ ha hd
  let K : ℕ := Finset.univ.sup level + 1
  have hltK : ∀ i : ι, level i < K := fun i ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := level) (Finset.mem_univ i))
  have hrange_a : Set.range a = {v | ∃ i : ι, level i < K ∧ v = a i} := by
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, hltK i, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  have hrange_a' : Set.range a' = {v | ∃ i : ι, level i < K ∧ v = a' i} := by
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, hltK i, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  have hspan_range : Submodule.span ℝ (Set.range a) = Submodule.span ℝ (Set.range a') := by
    rw [hrange_a, hrange_a', hspan_eq K]
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card ι = Module.finrank ℝ (Submodule.span ℝ (Set.range a'))
  rw [← hspan_range, finrank_span_eq_card hli]

/-- Graded unitriangular preservation of general position for central arrangements sharing a common
point `x₀`: if `(a, b)` is in general position, both arrangements pass through `x₀`, and each
difference `a' i - a i` lies in the span of strictly lower-level normal vectors `a j`, then
`(a', b')` is also in general position. -/
theorem isInGeneralPosition_of_graded_sub_mem_span {d : ℕ} {ι : Type*} [Finite ι]
    (level : ι → ℕ) {a a' : ι → EuclideanSpace ℝ (Fin d)} {b b' : ι → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ ⋂ i : ι, hyperplaneSet (a i) (b i)) (hgp : IsInGeneralPosition a b)
    (hx₀' : x₀ ∈ ⋂ i : ι, hyperplaneSet (a' i) (b' i))
    (hdiff : ∀ i : ι, a' i - a i ∈ Submodule.span ℝ {v | ∃ j : ι, level j < level i ∧ v = a j}) :
    IsInGeneralPosition a' b' := by
  have hli := linearIndependent_of_isCentralArrangement_of_isInGeneralPosition ⟨x₀, hx₀⟩ hgp
  have hli' := linearIndependent_of_graded_sub_mem_span level hli hdiff
  exact isInGeneralPosition_of_mem_iInter_of_linearIndependent
    (by simpa only [Set.mem_iInter] using hx₀') hli'

end GeneralPositionInvariance

end Papers.arxiv_2111_10489
