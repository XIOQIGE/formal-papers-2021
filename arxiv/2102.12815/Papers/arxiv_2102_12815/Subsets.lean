module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Euclidean Subsets and Induced Unit-Distance Subgraphs

This module formalizes Sections 2.1 and 2.3 of Remie Janssen and Leonie van Steijn,
"Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets" (`arXiv:2102.12815`):

1. **Basic Euclidean and inner-product subsets (Section 2.1)**:
   planar coordinate points (`planarPoint`), axis-aligned hyperrectangles (`hyperrectangle`),
   planar rectangles (`planarRectangle`), hypercubes (`hypercube`), closed perpendicular
   half-spaces (`perpHalfSpace`), and convex cones (`convexConeHull`), together with convexity,
   closedness, compactness, nonemptiness, and metric lower bounds.
2. **Induced unit-distance subgraphs (Section 2.3)**:
   subgraph embeddings (`unitDistInduceEmbedding`, `unitDistInduceInclusion`), isometric
   equivalences (`unitDistInduceIso`), monotonicity of reachability and graph distance under set
   inclusion and ambient metric isometries, and invariance of connectedness, `ediam`, and `diam`
   under ambient isometric equivalences and translations.

## Main declarations

- `Papers.«arxiv-2102.12815».planarPoint`, `Papers.«arxiv-2102.12815».hyperrectangle`,
  `Papers.«arxiv-2102.12815».planarRectangle`, `Papers.«arxiv-2102.12815».hypercube`,
  `Papers.«arxiv-2102.12815».perpHalfSpace`, `Papers.«arxiv-2102.12815».convexConeHull`
- `Papers.«arxiv-2102.12815».unitDistInduceEmbedding`,
  `Papers.«arxiv-2102.12815».unitDistInduceInclusion`,
  `Papers.«arxiv-2102.12815».unitDistInduceIso`,
  `Papers.«arxiv-2102.12815».unitDistInduceIso_connected_iff`,
  `Papers.«arxiv-2102.12815».unitDistInduceIso_ediam`,
  `Papers.«arxiv-2102.12815».unitDistInduceIso_diam`

## Source correspondence

- Section 2.1 (Subsets of $\mathbb{R}^d$): `planarPoint`, `hyperrectangle`, `planarRectangle`,
  `hypercube`, `perpHalfSpace`, `one_le_dist_of_mem_perpHalfSpace`, `convexConeHull`,
  `convex_convexConeHull`.
- Section 2.3 (Graphs): `unitDistInduceEmbedding`, `unitDistInduceInclusion`,
  `unitDistInduceIso`, `unitDistInduceIso_connected_iff`, `unitDistInduceIso_ediam`,
  `unitDistInduceIso_diam`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Set SimpleGraph
open scoped Pointwise RealInnerProductSpace

/-! ### Section 2.1: Basic Euclidean and inner-product subsets -/

/-- The point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

/-- Definitional expansion of `planarPoint`. -/
theorem planarPoint_def (x y : ℝ) : planarPoint x y = !₂[x, y] :=
  rfl

@[simp, grind =]
theorem planarPoint_zero (x y : ℝ) : planarPoint x y 0 = x :=
  rfl

@[simp, grind =]
theorem planarPoint_one (x y : ℝ) : planarPoint x y 1 = y :=
  rfl

@[simp, grind =]
theorem planarPoint_zero_zero : planarPoint 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem planarPoint_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ + planarPoint x₂ y₂ = planarPoint (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem planarPoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ - planarPoint x₂ y₂ = planarPoint (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem planarPoint_neg (x y : ℝ) : -planarPoint x y = planarPoint (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem planarPoint_smul (c x y : ℝ) : c • planarPoint x y = planarPoint (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem planarPoint_inj {x₁ y₁ x₂ y₂ : ℝ} :
    planarPoint x₁ y₁ = planarPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩
  · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h

/-- Euclidean norm of `planarPoint x y` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_planarPoint (x y : ℝ) : ‖planarPoint x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean distance between two points `planarPoint x₁ y₁` and `planarPoint x₂ y₂`. -/
theorem dist_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPoint x₁ y₁) (planarPoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, planarPoint_sub, norm_planarPoint]

/-- Standard real inner product of `planarPoint x₁ y₁` and `planarPoint x₂ y₂`. -/
theorem inner_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planarPoint x₁ y₁, planarPoint x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- The axis-aligned `d`-dimensional hyperrectangle `∏ᵢ [0, lᵢ]` in `EuclideanSpace ℝ (Fin d)`. -/
def hyperrectangle {d : ℕ} (l : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc 0 (l i)}

/-- Definitional expansion of `hyperrectangle`. -/
theorem hyperrectangle_def {d : ℕ} (l : EuclideanSpace ℝ (Fin d)) :
    hyperrectangle l = {x | ∀ i, x i ∈ Icc 0 (l i)} :=
  rfl

@[simp, grind =]
theorem mem_hyperrectangle {d : ℕ} {l x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hyperrectangle l ↔ ∀ i, x i ∈ Icc 0 (l i) :=
  Iff.rfl

/-- Every axis-aligned hyperrectangle `hyperrectangle l` is convex. -/
theorem convex_hyperrectangle {d : ℕ} (l : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (hyperrectangle l) := by
  intro x hx y hy a b ha hb hab i
  have ⟨hx0, hx1⟩ : 0 ≤ x.ofLp i ∧ x.ofLp i ≤ l.ofLp i := hx i
  have ⟨hy0, hy1⟩ : 0 ≤ y.ofLp i ∧ y.ofLp i ≤ l.ofLp i := hy i
  exact ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩

/-- Every axis-aligned hyperrectangle `hyperrectangle l` is closed. -/
theorem isClosed_hyperrectangle {d : ℕ} (l : EuclideanSpace ℝ (Fin d)) :
    IsClosed (hyperrectangle l) := by
  have heq : hyperrectangle l = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Icc 0 (l i) := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Every axis-aligned hyperrectangle `hyperrectangle l` is bounded. -/
theorem isBounded_hyperrectangle {d : ℕ} (l : EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (hyperrectangle l) := by
  refine (Metric.isBounded_closedBall (x := 0) (r := ‖l‖)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hxi := hx i
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [hxi.1, hxi.2]

/-- Every axis-aligned hyperrectangle `hyperrectangle l` is compact. -/
theorem isCompact_hyperrectangle {d : ℕ} (l : EuclideanSpace ℝ (Fin d)) :
    IsCompact (hyperrectangle l) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_hyperrectangle l) (isBounded_hyperrectangle l)

/-- When all side lengths are nonnegative, the origin belongs to `hyperrectangle l`. -/
theorem zero_mem_hyperrectangle {d : ℕ} {l : EuclideanSpace ℝ (Fin d)} (hl : ∀ i, 0 ≤ l i) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ hyperrectangle l := fun i ↦ ⟨le_rfl, hl i⟩

/-- When all side lengths are nonnegative, the opposite corner `l` belongs to `hyperrectangle l`. -/
theorem self_mem_hyperrectangle {d : ℕ} {l : EuclideanSpace ℝ (Fin d)} (hl : ∀ i, 0 ≤ l i) :
    l ∈ hyperrectangle l := fun i ↦ ⟨hl i, le_rfl⟩

/-- An axis-aligned hyperrectangle with nonnegative side lengths is nonempty. -/
theorem hyperrectangle_nonempty {d : ℕ} {l : EuclideanSpace ℝ (Fin d)} (hl : ∀ i, 0 ≤ l i) :
    (hyperrectangle l).Nonempty :=
  ⟨0, zero_mem_hyperrectangle hl⟩

/-- The axis-aligned planar rectangle `[0, l₁] × [0, l₂]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarRectangle (l₁ l₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  hyperrectangle (planarPoint l₁ l₂)

/-- Definitional expansion of `planarRectangle`. -/
theorem planarRectangle_def (l₁ l₂ : ℝ) :
    planarRectangle l₁ l₂ = hyperrectangle (planarPoint l₁ l₂) :=
  rfl

@[simp, grind =]
theorem mem_planarRectangle {l₁ l₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarRectangle l₁ l₂ ↔ x 0 ∈ Icc 0 l₁ ∧ x 1 ∈ Icc 0 l₂ := by
  simp [planarRectangle, Fin.forall_fin_two]

/-- Every axis-aligned planar rectangle is convex. -/
theorem convex_planarRectangle (l₁ l₂ : ℝ) : Convex ℝ (planarRectangle l₁ l₂) :=
  convex_hyperrectangle (planarPoint l₁ l₂)

/-- Every axis-aligned planar rectangle is closed. -/
theorem isClosed_planarRectangle (l₁ l₂ : ℝ) : IsClosed (planarRectangle l₁ l₂) :=
  isClosed_hyperrectangle (planarPoint l₁ l₂)

/-- Every axis-aligned planar rectangle is bounded. -/
theorem isBounded_planarRectangle (l₁ l₂ : ℝ) : Bornology.IsBounded (planarRectangle l₁ l₂) :=
  isBounded_hyperrectangle (planarPoint l₁ l₂)

/-- Every axis-aligned planar rectangle is compact. -/
theorem isCompact_planarRectangle (l₁ l₂ : ℝ) : IsCompact (planarRectangle l₁ l₂) :=
  isCompact_hyperrectangle (planarPoint l₁ l₂)

/-- A planar rectangle `[0, l₁] × [0, l₂]` with `0 ≤ l₁` and `0 ≤ l₂` is nonempty. -/
theorem planarRectangle_nonempty {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    (planarRectangle l₁ l₂).Nonempty :=
  hyperrectangle_nonempty (by intro i; fin_cases i <;> assumption)

/-- The `d`-dimensional hypercube `[0, l]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def hypercube (d : ℕ) (l : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc 0 l}

/-- Definitional expansion of `hypercube`. -/
theorem hypercube_def (d : ℕ) (l : ℝ) :
    hypercube d l = {x | ∀ i, x i ∈ Icc 0 l} :=
  rfl

@[simp, grind =]
theorem mem_hypercube {d : ℕ} {l : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hypercube d l ↔ ∀ i, x i ∈ Icc 0 l :=
  Iff.rfl

/-- `hypercube d l` coincides with `hyperrectangle` of the constant side-length vector. -/
theorem hypercube_eq_hyperrectangle (d : ℕ) (l : ℝ) :
    hypercube d l = hyperrectangle (WithLp.toLp 2 fun _ : Fin d ↦ l) :=
  rfl

/-- In dimension `2`, `hypercube 2 l` coincides with `planarRectangle l l`. -/
theorem hypercube_two_eq_planarRectangle (l : ℝ) :
    hypercube 2 l = planarRectangle l l := by
  ext x
  simp [Fin.forall_fin_two]

/-- Every hypercube `hypercube d l` is convex. -/
theorem convex_hypercube (d : ℕ) (l : ℝ) : Convex ℝ (hypercube d l) := by
  rw [hypercube_eq_hyperrectangle]
  exact convex_hyperrectangle _

/-- Every hypercube `hypercube d l` is closed. -/
theorem isClosed_hypercube (d : ℕ) (l : ℝ) : IsClosed (hypercube d l) := by
  rw [hypercube_eq_hyperrectangle]
  exact isClosed_hyperrectangle _

/-- Every hypercube `hypercube d l` is bounded. -/
theorem isBounded_hypercube (d : ℕ) (l : ℝ) : Bornology.IsBounded (hypercube d l) := by
  rw [hypercube_eq_hyperrectangle]
  exact isBounded_hyperrectangle _

/-- Every hypercube `hypercube d l` is compact. -/
theorem isCompact_hypercube (d : ℕ) (l : ℝ) : IsCompact (hypercube d l) := by
  rw [hypercube_eq_hyperrectangle]
  exact isCompact_hyperrectangle _

/-- For `0 ≤ l`, the origin lies in `hypercube d l`. -/
theorem zero_mem_hypercube {d : ℕ} {l : ℝ} (hl : 0 ≤ l) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ hypercube d l :=
  fun _ ↦ ⟨le_rfl, hl⟩

/-- For `0 ≤ l`, `hypercube d l` is nonempty. -/
theorem hypercube_nonempty {d : ℕ} {l : ℝ} (hl : 0 ≤ l) : (hypercube d l).Nonempty :=
  ⟨0, zero_mem_hypercube hl⟩

section PerpHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed half-space `H(P, Q) = {x | ⟪Q - P, x - P⟫ ≤ 0}` bounded by the hyperplane through
`P` orthogonal to `Q - P` on the side opposite `Q`. -/
def perpHalfSpace (P Q : E) : Set E :=
  {x | ⟪Q - P, x - P⟫ ≤ 0}

/-- Definitional expansion of `perpHalfSpace`. -/
theorem perpHalfSpace_def (P Q : E) :
    perpHalfSpace P Q = {x | ⟪Q - P, x - P⟫ ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_perpHalfSpace {P Q x : E} :
    x ∈ perpHalfSpace P Q ↔ ⟪Q - P, x - P⟫ ≤ 0 :=
  Iff.rfl

/-- The boundary point `P` belongs to `perpHalfSpace P Q`. -/
theorem self_mem_perpHalfSpace (P Q : E) : P ∈ perpHalfSpace P Q := by
  simp

/-- The closed half-space `perpHalfSpace P Q` is convex. -/
theorem convex_perpHalfSpace (P Q : E) : Convex ℝ (perpHalfSpace P Q) := by
  intro x hx y hy a b ha hb hab
  rw [mem_perpHalfSpace] at hx hy ⊢
  have hsub : (a • x + b • y) - P = a • (x - P) + b • (y - P) := by
    calc (a • x + b • y) - P = (a • x + b • y) - (a + b) • P := by rw [hab, one_smul]
      _ = a • (x - P) + b • (y - P) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith

/-- The closed half-space `perpHalfSpace P Q` is closed. -/
theorem isClosed_perpHalfSpace (P Q : E) : IsClosed (perpHalfSpace P Q) :=
  isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const

/-- Obtuse-angle distance inequality on `perpHalfSpace C P`: every `x ∈ perpHalfSpace C P`
satisfies `dist C P ^ 2 + dist C x ^ 2 ≤ dist P x ^ 2`. -/
theorem dist_sq_add_dist_sq_le_of_mem_perpHalfSpace {C P x : E}
    (hx : x ∈ perpHalfSpace C P) :
    dist C P ^ 2 + dist C x ^ 2 ≤ dist P x ^ 2 := by
  rw [mem_perpHalfSpace] at hx
  have hsplit : P - x = (P - C) - (x - C) := by abel
  have hsq := @norm_sub_sq_real E _ _ (P - C) (x - C)
  rw [dist_comm C P, dist_comm C x, dist_eq_norm, dist_eq_norm, dist_eq_norm, hsplit, hsq]
  linarith

/-- Every `x ∈ perpHalfSpace C P` satisfies `dist C P ≤ dist P x`. -/
theorem dist_le_dist_of_mem_perpHalfSpace {C P x : E} (hx : x ∈ perpHalfSpace C P) :
    dist C P ≤ dist P x := by
  have hsq := dist_sq_add_dist_sq_le_of_mem_perpHalfSpace hx
  nlinarith [sq_nonneg (dist C x), dist_nonneg (x := C) (y := P), dist_nonneg (x := P) (y := x)]

/-- If `dist C P = 1` and `x ∈ perpHalfSpace C P`, then `1 ≤ dist P x`. -/
theorem one_le_dist_of_mem_perpHalfSpace {C P x : E} (hCP : dist C P = 1)
    (hx : x ∈ perpHalfSpace C P) : 1 ≤ dist P x :=
  hCP ▸ dist_le_dist_of_mem_perpHalfSpace hx

end PerpHalfSpace

section ConvexConeHull

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The convex cone `Cone(A) = {c • x | x ∈ convexHull ℝ A, 0 ≤ c}` generated by `A`. -/
def convexConeHull (A : Set E) : Set E :=
  {y | ∃ x ∈ convexHull ℝ A, ∃ c : ℝ, 0 ≤ c ∧ y = c • x}

/-- Definitional expansion of `convexConeHull`. -/
theorem convexConeHull_def (A : Set E) :
    convexConeHull A = {y | ∃ x ∈ convexHull ℝ A, ∃ c : ℝ, 0 ≤ c ∧ y = c • x} :=
  rfl

@[simp, grind =]
theorem mem_convexConeHull {A : Set E} {y : E} :
    y ∈ convexConeHull A ↔ ∃ x ∈ convexHull ℝ A, ∃ c : ℝ, 0 ≤ c ∧ y = c • x :=
  Iff.rfl

/-- `convexHull ℝ A` is contained in `convexConeHull A`. -/
theorem convexHull_subset_convexConeHull (A : Set E) : convexHull ℝ A ⊆ convexConeHull A :=
  fun x hx ↦ ⟨x, hx, 1, zero_le_one, (one_smul ℝ x).symm⟩

/-- Every set `A` is contained in `convexConeHull A`. -/
theorem subset_convexConeHull (A : Set E) : A ⊆ convexConeHull A :=
  (subset_convexHull ℝ A).trans (convexHull_subset_convexConeHull A)

/-- For any nonempty set `A`, `0 ∈ convexConeHull A`. -/
theorem zero_mem_convexConeHull {A : Set E} (hA : A.Nonempty) : (0 : E) ∈ convexConeHull A :=
  let ⟨x, hx⟩ := hA
  ⟨x, subset_convexHull ℝ A hx, 0, le_rfl, (zero_smul ℝ x).symm⟩

/-- `convexConeHull A` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_convexConeHull {A : Set E} {y : E} (hy : y ∈ convexConeHull A) {c : ℝ}
    (hc : 0 ≤ c) : c • y ∈ convexConeHull A := by
  rcases hy with ⟨x, hx, d, hd, rfl⟩
  exact ⟨x, hx, c * d, mul_nonneg hc hd, smul_smul c d x⟩

/-- `convexConeHull A` is closed under addition. -/
theorem add_mem_convexConeHull {A : Set E} {y₁ y₂ : E} (hy₁ : y₁ ∈ convexConeHull A)
    (hy₂ : y₂ ∈ convexConeHull A) : y₁ + y₂ ∈ convexConeHull A := by
  rcases hy₁ with ⟨x₁, hx₁, c₁, hc₁, rfl⟩
  rcases hy₂ with ⟨x₂, hx₂, c₂, hc₂, rfl⟩
  rcases (add_nonneg hc₁ hc₂).eq_or_lt with hsum0 | hsum_pos
  · have hc₁0 : c₁ = 0 := by linarith
    have hc₂0 : c₂ = 0 := by linarith
    refine ⟨x₁, hx₁, 0, le_rfl, ?_⟩
    simp [hc₁0, hc₂0]
  · set c := c₁ + c₂
    have ha : 0 ≤ c₁ / c := div_nonneg hc₁ hsum_pos.le
    have hb : 0 ≤ c₂ / c := div_nonneg hc₂ hsum_pos.le
    have hab : c₁ / c + c₂ / c = 1 := by
      rw [← add_div, div_self hsum_pos.ne']
    refine ⟨(c₁ / c) • x₁ + (c₂ / c) • x₂,
      (convex_convexHull ℝ A) hx₁ hx₂ ha hb hab, c, hsum_pos.le, ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
      mul_div_cancel₀ _ hsum_pos.ne']

/-- For every subset `A ⊆ E`, `convexConeHull A` is convex. -/
theorem convex_convexConeHull (A : Set E) : Convex ℝ (convexConeHull A) :=
  fun _ hx _ hy _ _ ha hb _ ↦
    add_mem_convexConeHull (smul_mem_convexConeHull hx ha) (smul_mem_convexConeHull hy hb)

end ConvexConeHull

/-! ### Section 2.3: Induced unit-distance subgraphs -/

private theorem iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.ediam = G.ediam := by
  rw [ediam_eq_iSup_iSup_edist, ediam_eq_iSup_iSup_edist, ← e.toEquiv.iSup_comp]
  refine iSup_congr fun u ↦ ?_
  rw [← e.toEquiv.iSup_comp]
  exact iSup_congr fun v ↦ e.edist_eq u v

private theorem iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.diam = G.diam := by
  rw [diam, diam, iso_ediam_eq e]

section UnitDistInduce

variable {E E₁ E₂ : Type*} [MetricSpace E] [MetricSpace E₁] [MetricSpace E₂]

/-- An isometry `f : E₁ → E₂` mapping `X` into `Y` induces an induced graph embedding from
`(unitDistGraph E₁).induce X` into `(unitDistGraph E₂).induce Y`. -/
def unitDistInduceEmbedding {f : E₁ → E₂} (hf : Isometry f) {X : Set E₁} {Y : Set E₂}
    (hXY : MapsTo f X Y) :
    (unitDistGraph E₁).induce X ↪g (unitDistGraph E₂).induce Y where
  toFun x := ⟨f x.1, hXY x.2⟩
  inj' _ _ h := Subtype.ext (hf.injective (congrArg Subtype.val h))
  map_rel_iff' {x y} := by
    change (unitDistGraph E₂).Adj (f x.1) (f y.1) ↔ (unitDistGraph E₁).Adj x.1 y.1
    rw [unitDistGraph_adj, unitDistGraph_adj, hf.dist_eq]

@[simp, grind =]
theorem unitDistInduceEmbedding_apply_coe {f : E₁ → E₂} (hf : Isometry f) {X : Set E₁}
    {Y : Set E₂} (hXY : MapsTo f X Y) (x : X) :
    (unitDistInduceEmbedding hf hXY x : E₂) = f x :=
  rfl

/-- Transfer reachability between induced unit-distance subgraphs along an ambient metric isometry
mapping `X` into `Y`. -/
theorem unitDistInduce_reachable_of_isometry {f : E₁ → E₂} (hf : Isometry f) {X : Set E₁}
    {Y : Set E₂} (hXY : MapsTo f X Y) {u v : X}
    (hr : ((unitDistGraph E₁).induce X).Reachable u v) :
    ((unitDistGraph E₂).induce Y).Reachable ⟨f u.1, hXY u.2⟩ ⟨f v.1, hXY v.2⟩ :=
  hr.map (unitDistInduceEmbedding hf hXY).toHom

/-- Extended graph distance monotonicity along an ambient metric isometry mapping `X` into `Y`. -/
theorem unitDistInduce_edist_le_of_isometry {f : E₁ → E₂} (hf : Isometry f) {X : Set E₁}
    {Y : Set E₂} (hXY : MapsTo f X Y) (u v : X) :
    ((unitDistGraph E₂).induce Y).edist ⟨f u.1, hXY u.2⟩ ⟨f v.1, hXY v.2⟩ ≤
      ((unitDistGraph E₁).induce X).edist u v :=
  (unitDistInduceEmbedding hf hXY).toHom.edist_le u v

/-- Graph distance monotonicity for reachable pairs along an ambient metric isometry mapping `X`
into `Y`. -/
theorem unitDistInduce_dist_le_of_isometry {f : E₁ → E₂} (hf : Isometry f) {X : Set E₁}
    {Y : Set E₂} (hXY : MapsTo f X Y) {u v : X}
    (hr : ((unitDistGraph E₁).induce X).Reachable u v) :
    ((unitDistGraph E₂).induce Y).dist ⟨f u.1, hXY u.2⟩ ⟨f v.1, hXY v.2⟩ ≤
      ((unitDistGraph E₁).induce X).dist u v :=
  (unitDistInduceEmbedding hf hXY).toHom.dist_le hr

/-- Canonical induced graph embedding `(unitDistGraph E).induce X ↪g (unitDistGraph E).induce Y`
for `X ⊆ Y`. -/
def unitDistInduceInclusion {X Y : Set E} (hXY : X ⊆ Y) :
    (unitDistGraph E).induce X ↪g (unitDistGraph E).induce Y :=
  unitDistInduceEmbedding isometry_id fun _ hx ↦ hXY hx

@[simp, grind =]
theorem unitDistInduceInclusion_apply_coe {X Y : Set E} (hXY : X ⊆ Y) (x : X) :
    (unitDistInduceInclusion hXY x : E) = x :=
  rfl

/-- Monotonicity of reachability in induced unit-distance subgraphs under `X ⊆ Y`. -/
theorem unitDistInduce_reachable_mono {X Y : Set E} (hXY : X ⊆ Y) {u v : X}
    (hr : ((unitDistGraph E).induce X).Reachable u v) :
    ((unitDistGraph E).induce Y).Reachable ⟨u.1, hXY u.2⟩ ⟨v.1, hXY v.2⟩ :=
  unitDistInduce_reachable_of_isometry isometry_id (fun _ hx ↦ hXY hx) hr

/-- Antitonicity of extended graph distance `edist` in induced unit-distance subgraphs under
`X ⊆ Y`. -/
theorem unitDistInduce_edist_mono {X Y : Set E} (hXY : X ⊆ Y) (u v : X) :
    ((unitDistGraph E).induce Y).edist ⟨u.1, hXY u.2⟩ ⟨v.1, hXY v.2⟩ ≤
      ((unitDistGraph E).induce X).edist u v :=
  unitDistInduce_edist_le_of_isometry isometry_id (fun _ hx ↦ hXY hx) u v

/-- Antitonicity of `ℕ`-valued graph distance `dist` for reachable pairs in induced unit-distance
subgraphs under `X ⊆ Y`. -/
theorem unitDistInduce_dist_mono {X Y : Set E} (hXY : X ⊆ Y) {u v : X}
    (hr : ((unitDistGraph E).induce X).Reachable u v) :
    ((unitDistGraph E).induce Y).dist ⟨u.1, hXY u.2⟩ ⟨v.1, hXY v.2⟩ ≤
      ((unitDistGraph E).induce X).dist u v :=
  unitDistInduce_dist_le_of_isometry isometry_id (fun _ hx ↦ hXY hx) hr

/-- Any isometric equivalence `e : E₁ ≃ᵢ E₂` induces a graph isomorphism between
`(unitDistGraph E₁).induce X` and `(unitDistGraph E₂).induce (e '' X)`. -/
noncomputable def unitDistInduceIso (e : E₁ ≃ᵢ E₂) (X : Set E₁) :
    (unitDistGraph E₁).induce X ≃g (unitDistGraph E₂).induce (e '' X) where
  toEquiv := Equiv.Set.image e.toEquiv X e.injective
  map_rel_iff' {x y} := by
    change (unitDistGraph E₂).Adj (e x.1) (e y.1) ↔ (unitDistGraph E₁).Adj x.1 y.1
    rw [unitDistGraph_adj, unitDistGraph_adj, e.dist_eq]

@[simp, grind =]
theorem unitDistInduceIso_apply_coe (e : E₁ ≃ᵢ E₂) (X : Set E₁) (x : X) :
    (unitDistInduceIso e X x : E₂) = e x :=
  rfl

/-- Connectedness of induced unit-distance subgraphs is preserved under ambient isometric
equivalences. -/
theorem unitDistInduceIso_connected_iff (e : E₁ ≃ᵢ E₂) (X : Set E₁) :
    ((unitDistGraph E₂).induce (e '' X)).Connected ↔ ((unitDistGraph E₁).induce X).Connected :=
  (unitDistInduceIso e X).symm.connected_iff

/-- Extended graph diameter `ediam` of induced unit-distance subgraphs is preserved under ambient
isometric equivalences. -/
theorem unitDistInduceIso_ediam (e : E₁ ≃ᵢ E₂) (X : Set E₁) :
    ((unitDistGraph E₂).induce (e '' X)).ediam = ((unitDistGraph E₁).induce X).ediam :=
  iso_ediam_eq (unitDistInduceIso e X)

/-- Graph diameter `diam` of induced unit-distance subgraphs is preserved under ambient isometric
equivalences. -/
theorem unitDistInduceIso_diam (e : E₁ ≃ᵢ E₂) (X : Set E₁) :
    ((unitDistGraph E₂).induce (e '' X)).diam = ((unitDistGraph E₁).induce X).diam :=
  iso_diam_eq (unitDistInduceIso e X)

/-- Connectedness of `(unitDistGraph E).induce X` is invariant under isometric `vadd`
translations. -/
theorem unitDistInduce_vadd_connected_iff {G : Type*} [AddGroup G] [AddAction G E]
    [IsIsometricVAdd G E] (a : G) (X : Set E) :
    ((unitDistGraph E).induce (a +ᵥ X)).Connected ↔ ((unitDistGraph E).induce X).Connected :=
  unitDistInduceIso_connected_iff (IsometryEquiv.constVAdd a) X

/-- Extended graph diameter `ediam` of `(unitDistGraph E).induce X` is invariant under isometric
`vadd` translations. -/
theorem unitDistInduce_vadd_ediam {G : Type*} [AddGroup G] [AddAction G E]
    [IsIsometricVAdd G E] (a : G) (X : Set E) :
    ((unitDistGraph E).induce (a +ᵥ X)).ediam = ((unitDistGraph E).induce X).ediam :=
  unitDistInduceIso_ediam (IsometryEquiv.constVAdd a) X

/-- Graph diameter `diam` of `(unitDistGraph E).induce X` is invariant under isometric `vadd`
translations. -/
theorem unitDistInduce_vadd_diam {G : Type*} [AddGroup G] [AddAction G E]
    [IsIsometricVAdd G E] (a : G) (X : Set E) :
    ((unitDistGraph E).induce (a +ᵥ X)).diam = ((unitDistGraph E).induce X).diam :=
  unitDistInduceIso_diam (IsometryEquiv.constVAdd a) X

/-- The unit-distance subgraph induced by the empty set `∅ : Set E` is not connected (since
`SimpleGraph.Connected` requires a nonempty vertex type). -/
theorem not_unitDistInduce_empty_connected :
    ¬((unitDistGraph E).induce (∅ : Set E)).Connected :=
  fun h ↦ not_nonempty_empty (nonempty_subtype.1 h.nonempty)

end UnitDistInduce

end Papers.arxiv_2102_12815
