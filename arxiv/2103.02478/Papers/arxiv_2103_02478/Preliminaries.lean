module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Shchepin, Evgeny Mychka, "On lower
   estimations of square-linear ratio for plane Peano curves", arXiv:2103.02478,
   https://arxiv.org/abs/2103.02478. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Preliminaries: Square-Linear Ratio, Passage Moments, and Antipodal Preimages

This module develops the foundational plane geometry, square-linear ratio functionals, passage
moments, and preliminary lemmas for plane Peano curves under standard Lean axioms, formalizing the
opening section of Evgeny Shchepin and Evgeny Mychka, *"On lower estimations of square-linear ratio
for plane Peano curves"* (`arXiv:2103.02478v1`).

## Main declarations

* `Papers.«arxiv-2103.02478».Plane`, `Papers.«arxiv-2103.02478».pt`,
  `Papers.«arxiv-2103.02478».unitSquare`, `Papers.«arxiv-2103.02478».unitSquareVertices`,
  `Papers.«arxiv-2103.02478».bottomSide`, `Papers.«arxiv-2103.02478».topSide`,
  `Papers.«arxiv-2103.02478».leftSide`, `Papers.«arxiv-2103.02478».rightSide`,
  `Papers.«arxiv-2103.02478».AreOppositeSides`: Euclidean plane $\mathbb{R}^2$, the unit square
  $[0, 1]^2$, its four vertices, its four boundary sides, and its interior and frontier
  characterizations (`interior_unitSquare`, `frontier_unitSquare`).
* `Papers.«arxiv-2103.02478».pairSquareLinearRatio`,
  `Papers.«arxiv-2103.02478».squareLinearRatioOn`,
  `Papers.«arxiv-2103.02478».squareLinearRatio`: pairwise and supremal square-linear ratios taking
  values in $\mathbb{R}_{\ge 0}\cup\{\infty\}$ (`ℝ≥0∞`) together with junk-free order bridges
  (`squareLinearRatioOn_le_ofReal_iff`, `squareLinearRatio_le_ofReal_iff`,
  `ofReal_lt_squareLinearRatio_iff`).
* `Papers.«arxiv-2103.02478».firstMoment`, `Papers.«arxiv-2103.02478».lastMoment`: first and last
  passage moments $V_f = \inf([0,1] \cap f^{-1}(V))$ and $V^f = \sup([0,1] \cap f^{-1}(V))$ and
  their attainment and interval-containment properties.
* `Papers.«arxiv-2103.02478».sum_norm_sq_div_le_max_link`,
  `Papers.«arxiv-2103.02478».sum_norm_sq_div_eq_max_link_iff`,
  `Papers.«arxiv-2103.02478».sum_norm_sq_le_of_squareLinearRatioOn_le`,
  `Papers.«arxiv-2103.02478».eq_endpoints_and_links_of_sum_norm_sq_eq`: chain inequality and
  equality characterization along strictly increasing partitions.
* `Papers.«arxiv-2103.02478».norm_sq_add_norm_sq_le_of_max_endpoints`,
  `Papers.«arxiv-2103.02478».image_Icc_subset_closedBall_of_max_endpoints`,
  `Papers.«arxiv-2103.02478».eq_endpoint_slr_of_mem_sphere`: diameter-disk containment and boundary
  equality for curves whose maximum square-linear ratio on $[a, b]$ is attained at $(a, b)$.
* `Papers.«arxiv-2103.02478».exists_frontier_antipode_mem_convexHull_preimage`,
  `Papers.«arxiv-2103.02478».exists_unitSquare_antipode_between_moments`: existence of a boundary
  point whose preimage convex hull contains a preimage of its antipode, and its specialization to
  the unit square in terms of passage moments.

## Source correspondence

* Equation `\eqref{sq-lin1}` and lines 67–70 (`Inequalitis-eng.tex`): `pairSquareLinearRatio`,
  `squareLinearRatioOn`, `squareLinearRatio`.
* Lemma 1 (`\label{chain-var}`, `\eqref{chain-var1}`, `\eqref{chain-var2}`, lines 80–88):
  `maxLinkSLR`, `sum_norm_sq_div_le_max_link`, `sum_norm_sq_div_eq_max_link_iff`. Stated for
  arbitrary functions `ℝ → Plane` without requiring continuity, generalizing the standing curve
  assumption in the source.
* Lemma 2 (`\label{circle}`, `\eqref{circle-ineq}`, lines 94–105):
  `norm_sq_add_norm_sq_le_of_max_endpoints`, `inner_sub_le_zero_of_max_endpoints`,
  `image_Icc_subset_closedBall_of_max_endpoints`, `eq_endpoint_slr_of_mem_sphere`. Also holds
  without requiring continuity.
* Lemma 3 (`\label{antipodes}`, lines 107–115 and `fig1.tex`):
  `zero_mem_interior_of_convex_symm`, `exists_frontier_antipode_mem_convexHull_preimage`,
  `exists_unitSquare_antipode_between_moments`.
* Passage moments (`\label{moments}`, lines 118–126): `firstMoment`, `lastMoment`,
  `firstMoment_le_lastMoment`, `apply_firstMoment`, `apply_lastMoment`,
  `preimage_inter_Icc_subset_Icc_moments`.
-/

public section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2103_02478

/-! ### Euclidean plane and unit square geometry -/

/-- The Euclidean plane $\mathbb{R}^2$ equipped with the standard $\ell_2$ norm and inner
product. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a point $(x, y)$ in the Euclidean plane $\mathbb{R}^2$. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

/-- Unfolding equation for `pt`. -/
theorem pt_def (x y : ℝ) : pt x y = !₂[x, y] := by rfl

/-- First coordinate of `pt x y`. -/
@[simp, grind =]
theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := by rfl

/-- Second coordinate of `pt x y`. -/
@[simp, grind =]
theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := by rfl

/-- Extensionality for points in `Plane` via their two coordinates. -/
theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem plane_eq_iff (p q : Plane) : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ ⟨congr_arg (· 0) h, congr_arg (· 1) h⟩, fun ⟨h0, h1⟩ ↦ plane_ext h0 h1⟩

/-- Reconstructs a point in `Plane` from its two coordinates. -/
theorem pt_eta (p : Plane) : pt (p 0) (p 1) = p :=
  plane_ext rfl rfl

/-- The origin of `Plane` as `pt 0 0`. -/
theorem pt_zero_zero : pt 0 0 = 0 :=
  plane_ext rfl rfl

/-- Coordinatewise addition for `pt`. -/
theorem pt_add_pt (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ + pt x₂ y₂ = pt (x₁ + x₂) (y₁ + y₂) :=
  plane_ext rfl rfl

/-- Coordinatewise subtraction for `pt`. -/
theorem pt_sub_pt (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) :=
  plane_ext rfl rfl

/-- Coordinatewise negation for `pt`. -/
theorem neg_pt (x y : ℝ) : -pt x y = pt (-x) (-y) :=
  plane_ext rfl rfl

/-- Coordinatewise scalar multiplication for `pt`. -/
theorem smul_pt (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) :=
  plane_ext rfl rfl

/-- Squared Euclidean norm of a difference in `Plane` in terms of coordinates. -/
theorem norm_sq_eq_coords (p q : Plane) : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Squared Euclidean norm of `pt x₁ y₁ - pt x₂ y₂`. -/
@[simp, grind =]
theorem norm_sq_pt_sub_pt (x₁ y₁ x₂ y₂ : ℝ) :
    ‖pt x₁ y₁ - pt x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [norm_sq_eq_coords, pt_apply_zero, pt_apply_one, pt_apply_zero, pt_apply_one]

/-- Squared Euclidean distance between `pt x₁ y₁` and `pt x₂ y₂`. -/
@[simp, grind =]
theorem dist_sq_pt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, norm_sq_pt_sub_pt]

private noncomputable def planeHomeomorphProd : Plane ≃ₜ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun q := pt q.1 q.2
  left_inv := pt_eta
  right_inv q := by cases q; rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  continuous_invFun := by
    have hpi : Continuous (fun q : ℝ × ℝ ↦ ![q.1, q.2]) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private theorem continuous_pt : Continuous (fun q : ℝ × ℝ ↦ pt q.1 q.2) :=
  planeHomeomorphProd.symm.continuous

/-- The closed unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def unitSquare : Set Plane :=
  {p : Plane | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Unfolding equation for `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {p : Plane | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff {p : Plane} :
    p ∈ unitSquare ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

private theorem unitSquare_eq_preimage :
    unitSquare = planeHomeomorphProd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  rfl

/-- The unit square $[0, 1]^2$ is compact. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  rw [unitSquare_eq_preimage]
  exact planeHomeomorphProd.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

/-- The unit square $[0, 1]^2$ is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare :=
  isCompact_unitSquare.isClosed

/-- The unit square $[0, 1]^2$ is convex over $\mathbb{R}$. -/
theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro p hp q hq a b ha hb hab
  exact ⟨convex_Icc (0 : ℝ) 1 hp.1 hq.1 ha hb hab, convex_Icc (0 : ℝ) 1 hp.2 hq.2 ha hb hab⟩

/-- The lower-left vertex $(0, 0)$ of the unit square. -/
def corner00 : Plane := pt 0 0

/-- Unfolding equation for `corner00`. -/
theorem corner00_def : corner00 = pt 0 0 := by rfl

@[simp, grind =] theorem corner00_apply_zero : corner00 0 = 0 := by rfl

@[simp, grind =] theorem corner00_apply_one : corner00 1 = 0 := by rfl

/-- The upper-left vertex $(0, 1)$ of the unit square. -/
def corner01 : Plane := pt 0 1

/-- Unfolding equation for `corner01`. -/
theorem corner01_def : corner01 = pt 0 1 := by rfl

@[simp, grind =] theorem corner01_apply_zero : corner01 0 = 0 := by rfl

@[simp, grind =] theorem corner01_apply_one : corner01 1 = 1 := by rfl

/-- The upper-right vertex $(1, 1)$ of the unit square. -/
def corner11 : Plane := pt 1 1

/-- Unfolding equation for `corner11`. -/
theorem corner11_def : corner11 = pt 1 1 := by rfl

@[simp, grind =] theorem corner11_apply_zero : corner11 0 = 1 := by rfl

@[simp, grind =] theorem corner11_apply_one : corner11 1 = 1 := by rfl

/-- The lower-right vertex $(1, 0)$ of the unit square. -/
def corner10 : Plane := pt 1 0

/-- Unfolding equation for `corner10`. -/
theorem corner10_def : corner10 = pt 1 0 := by rfl

@[simp, grind =] theorem corner10_apply_zero : corner10 0 = 1 := by rfl

@[simp, grind =] theorem corner10_apply_one : corner10 1 = 0 := by rfl

/-- The four vertices of the unit square $[0, 1]^2$ as a finite set. -/
noncomputable def unitSquareVertices : Finset Plane :=
  Finset.cons corner00
    (Finset.cons corner01
      (Finset.cons corner11 {corner10} (by
        simp only [Finset.mem_singleton]
        intro h
        have h1 := congr_arg (fun p : Plane ↦ p 1) h
        norm_num [corner11, corner10] at h1))
      (by
        simp only [Finset.mem_cons, Finset.mem_singleton]
        rintro (h | h) <;>
        · have h0 := congr_arg (fun p : Plane ↦ p 0) h
          norm_num [corner01, corner11, corner10] at h0))
    (by
      simp only [Finset.mem_cons, Finset.mem_singleton]
      rintro (h | h | h)
      · have h1 := congr_arg (fun p : Plane ↦ p 1) h
        norm_num [corner00, corner01] at h1
      · have h0 := congr_arg (fun p : Plane ↦ p 0) h
        norm_num [corner00, corner11] at h0
      · have h0 := congr_arg (fun p : Plane ↦ p 0) h
        norm_num [corner00, corner10] at h0)

/-- Membership in `unitSquareVertices` characterizes the four standard corners. -/
@[simp, grind =]
theorem mem_unitSquareVertices_iff {p : Plane} :
    p ∈ unitSquareVertices ↔ p = corner00 ∨ p = corner01 ∨ p = corner11 ∨ p = corner10 := by
  simp [unitSquareVertices]

/-- The unit square has exactly four vertices. -/
@[simp]
theorem card_unitSquareVertices : unitSquareVertices.card = 4 := by rfl

/-- Every vertex of the unit square belongs to `unitSquare`. -/
theorem mem_unitSquare_of_mem_unitSquareVertices {u : Plane} (hu : u ∈ unitSquareVertices) :
    u ∈ unitSquare := by
  rcases mem_unitSquareVertices_iff.mp hu with rfl | rfl | rfl | rfl <;>
    simp [corner00, corner01, corner11, corner10]

/-- Distinct vertices of the unit square have squared Euclidean distance $1$ (adjacent) or $2$
(diagonal). -/
theorem norm_sq_sub_of_mem_unitSquareVertices {u v : Plane}
    (hu : u ∈ unitSquareVertices) (hv : v ∈ unitSquareVertices) (huv : u ≠ v) :
    ‖u - v‖ ^ 2 = 1 ∨ ‖u - v‖ ^ 2 = 2 := by
  rcases mem_unitSquareVertices_iff.mp hu with rfl | rfl | rfl | rfl <;>
    rcases mem_unitSquareVertices_iff.mp hv with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact False.elim (huv rfl)
    | norm_num [corner00, corner01, corner11, corner10]

/-- Two vertices of the unit square are at squared distance $2$ if and only if they are centrally
symmetric with respect to $(1/2, 1/2)$, i.e., $u + v = (1, 1)$. -/
theorem norm_sq_eq_two_iff_add_eq_pt_one_one {u v : Plane}
    (hu : u ∈ unitSquareVertices) (hv : v ∈ unitSquareVertices) :
    ‖u - v‖ ^ 2 = 2 ↔ u + v = pt 1 1 := by
  rcases mem_unitSquareVertices_iff.mp hu with rfl | rfl | rfl | rfl <;>
    rcases mem_unitSquareVertices_iff.mp hv with rfl | rfl | rfl | rfl <;>
  · rw [plane_eq_iff]
    simp only [PiLp.add_apply]
    norm_num [corner00, corner01, corner11, corner10]

/-- If two vertices of the unit square have squared distance $2$, their sum is $(1, 1)$. -/
theorem add_eq_pt_one_one_of_norm_sq_eq_two {u v : Plane}
    (hu : u ∈ unitSquareVertices) (hv : v ∈ unitSquareVertices) (h : ‖u - v‖ ^ 2 = 2) :
    u + v = pt 1 1 :=
  (norm_sq_eq_two_iff_add_eq_pt_one_one hu hv).mp h

/-- The bottom side $[0, 1] \times \{0\}$ of the unit square. -/
def bottomSide : Set Plane := {p ∈ unitSquare | p 1 = 0}

/-- The top side $[0, 1] \times \{1\}$ of the unit square. -/
def topSide : Set Plane := {p ∈ unitSquare | p 1 = 1}

/-- The left side $\{0\} \times [0, 1]$ of the unit square. -/
def leftSide : Set Plane := {p ∈ unitSquare | p 0 = 0}

/-- The right side $\{1\} \times [0, 1]$ of the unit square. -/
def rightSide : Set Plane := {p ∈ unitSquare | p 0 = 1}

/-- Unfolding equation for `bottomSide`. -/
theorem bottomSide_def : bottomSide = {p ∈ unitSquare | p 1 = 0} := by rfl

/-- Unfolding equation for `topSide`. -/
theorem topSide_def : topSide = {p ∈ unitSquare | p 1 = 1} := by rfl

/-- Unfolding equation for `leftSide`. -/
theorem leftSide_def : leftSide = {p ∈ unitSquare | p 0 = 0} := by rfl

/-- Unfolding equation for `rightSide`. -/
theorem rightSide_def : rightSide = {p ∈ unitSquare | p 0 = 1} := by rfl

/-- Membership characterization for `bottomSide`. -/
@[simp, grind =]
theorem mem_bottomSide_iff {p : Plane} : p ∈ bottomSide ↔ p ∈ unitSquare ∧ p 1 = 0 := Iff.rfl

/-- Membership characterization for `topSide`. -/
@[simp, grind =]
theorem mem_topSide_iff {p : Plane} : p ∈ topSide ↔ p ∈ unitSquare ∧ p 1 = 1 := Iff.rfl

/-- Membership characterization for `leftSide`. -/
@[simp, grind =]
theorem mem_leftSide_iff {p : Plane} : p ∈ leftSide ↔ p ∈ unitSquare ∧ p 0 = 0 := Iff.rfl

/-- Membership characterization for `rightSide`. -/
@[simp, grind =]
theorem mem_rightSide_iff {p : Plane} : p ∈ rightSide ↔ p ∈ unitSquare ∧ p 0 = 1 := Iff.rfl

/-- Predicate expressing that two points belong to opposite sides of the unit square. -/
def AreOppositeSides (p q : Plane) : Prop :=
  (p ∈ bottomSide ∧ q ∈ topSide) ∨ (p ∈ topSide ∧ q ∈ bottomSide) ∨
    (p ∈ leftSide ∧ q ∈ rightSide) ∨ (p ∈ rightSide ∧ q ∈ leftSide)

/-- Unfolding equation for `AreOppositeSides`. -/
theorem areOppositeSides_def (p q : Plane) :
    AreOppositeSides p q ↔
      (p ∈ bottomSide ∧ q ∈ topSide) ∨ (p ∈ topSide ∧ q ∈ bottomSide) ∨
        (p ∈ leftSide ∧ q ∈ rightSide) ∨ (p ∈ rightSide ∧ q ∈ leftSide) :=
  Iff.rfl

/-- Symmetry of `AreOppositeSides`. -/
theorem AreOppositeSides.symm {p q : Plane} (h : AreOppositeSides p q) : AreOppositeSides q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))

/-- Points on opposite sides of the unit square are at Euclidean distance at least $1$. -/
theorem norm_sq_ge_one_of_areOppositeSides {p q : Plane} (h : AreOppositeSides p q) :
    1 ≤ ‖p - q‖ ^ 2 := by
  rw [norm_sq_eq_coords]
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [hp.2, hq.2]; nlinarith [sq_nonneg (p 0 - q 0)]
  · rw [hp.2, hq.2]; nlinarith [sq_nonneg (p 0 - q 0)]
  · rw [hp.2, hq.2]; nlinarith [sq_nonneg (p 1 - q 1)]
  · rw [hp.2, hq.2]; nlinarith [sq_nonneg (p 1 - q 1)]

/-- The topological interior of `unitSquare` is the open square $(0, 1)^2$. -/
theorem interior_unitSquare :
    interior unitSquare = {p : Plane | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [unitSquare_eq_preimage, ← planeHomeomorphProd.preimage_interior, interior_prod_eq,
    interior_Icc]
  rfl

/-- The topological frontier of `unitSquare` is the union of its four sides. -/
theorem frontier_unitSquare :
    frontier unitSquare = bottomSide ∪ topSide ∪ leftSide ∪ rightSide := by
  rw [isClosed_unitSquare.frontier_eq, interior_unitSquare]
  ext p
  simp only [Set.mem_sdiff, mem_unitSquare_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_Ioo,
    Set.mem_union, mem_bottomSide_iff, mem_topSide_iff, mem_leftSide_iff, mem_rightSide_iff]
  constructor
  · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hnot⟩
    have hbd : p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1 := by
      by_contra! hne
      exact hnot ⟨⟨lt_of_le_of_ne h0l hne.1.symm, lt_of_le_of_ne h0u hne.2.1⟩,
        ⟨lt_of_le_of_ne h1l hne.2.2.1.symm, lt_of_le_of_ne h1u hne.2.2.2⟩⟩
    rcases hbd with h | h | h | h
    · exact Or.inl (Or.inr ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, h⟩)
    · exact Or.inr ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, h⟩))
  · rintro (((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩) | ⟨hp, h⟩) <;>
      refine ⟨hp, fun hint ↦ ?_⟩ <;> linarith [hint.1.1, hint.1.2, hint.2.1, hint.2.2]

/-- Every vertex of the unit square lies on `frontier unitSquare`. -/
theorem mem_frontier_unitSquare_of_mem_vertices {u : Plane} (hu : u ∈ unitSquareVertices) :
    u ∈ frontier unitSquare := by
  rw [frontier_unitSquare]
  rcases mem_unitSquareVertices_iff.mp hu with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl ⟨by simp [corner00], rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨by simp [corner01], rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨by simp [corner11], rfl⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨by simp [corner10], rfl⟩))

/-- Antipodal points on `frontier unitSquare` (satisfying `E + F = pt 1 1`) have squared Euclidean
distance at least $1$. -/
theorem norm_sq_sub_ge_one_of_frontier_antipode {E F : Plane}
    (hE : E ∈ frontier unitSquare) (hEF : E + F = pt 1 1) :
    1 ≤ ‖E - F‖ ^ 2 := by
  have hF0 : F 0 = 1 - E 0 := by
    have := congr_arg (fun p : Plane ↦ p 0) hEF
    simp only [PiLp.add_apply, pt_apply_zero] at this
    linarith
  have hF1 : F 1 = 1 - E 1 := by
    have := congr_arg (fun p : Plane ↦ p 1) hEF
    simp only [PiLp.add_apply, pt_apply_one] at this
    linarith
  rw [norm_sq_eq_coords, hF0, hF1]
  rw [frontier_unitSquare] at hE
  rcases hE with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩)
  · rw [h]; nlinarith [sq_nonneg (E 0 - (1 - E 0))]
  · rw [h]; nlinarith [sq_nonneg (E 0 - (1 - E 0))]
  · rw [h]; nlinarith [sq_nonneg (E 1 - (1 - E 1))]
  · rw [h]; nlinarith [sq_nonneg (E 1 - (1 - E 1))]

/-! ### Square-linear ratio (SLR) -/

/-- The square-linear ratio of a curve `f : ℝ → Plane` on a pair of parameters `(t₁, t₂)`, equal
to `‖f t₁ - f t₂‖ ^ 2 / |t₁ - t₂|` for `t₁ ≠ t₂` and `0` on the diagonal. -/
noncomputable def pairSquareLinearRatio (f : ℝ → Plane) (t₁ t₂ : ℝ) : ℝ :=
  if t₁ = t₂ then 0 else ‖f t₁ - f t₂‖ ^ 2 / |t₁ - t₂|

/-- Unfolding equation for `pairSquareLinearRatio`. -/
theorem pairSquareLinearRatio_def (f : ℝ → Plane) (t₁ t₂ : ℝ) :
    pairSquareLinearRatio f t₁ t₂ = if t₁ = t₂ then 0 else ‖f t₁ - f t₂‖ ^ 2 / |t₁ - t₂| := by
  rfl

/-- Diagonal values of `pairSquareLinearRatio` vanish. -/
@[simp, grind =]
theorem pairSquareLinearRatio_self (f : ℝ → Plane) (t : ℝ) :
    pairSquareLinearRatio f t t = 0 := by
  simp [pairSquareLinearRatio]

/-- Symmetry of `pairSquareLinearRatio`. -/
theorem pairSquareLinearRatio_comm (f : ℝ → Plane) (t₁ t₂ : ℝ) :
    pairSquareLinearRatio f t₁ t₂ = pairSquareLinearRatio f t₂ t₁ := by
  by_cases h : t₁ = t₂
  · subst h; rfl
  · have h' : t₂ ≠ t₁ := Ne.symm h
    simp [pairSquareLinearRatio, h, h', norm_sub_rev, abs_sub_comm]

/-- Nonnegativity of `pairSquareLinearRatio`. -/
theorem pairSquareLinearRatio_nonneg (f : ℝ → Plane) (t₁ t₂ : ℝ) :
    0 ≤ pairSquareLinearRatio f t₁ t₂ := by
  unfold pairSquareLinearRatio
  split_ifs
  · exact le_rfl
  · positivity

/-- Formula for `pairSquareLinearRatio` at distinct parameters. -/
theorem pairSquareLinearRatio_of_ne {f : ℝ → Plane} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    pairSquareLinearRatio f t₁ t₂ = ‖f t₁ - f t₂‖ ^ 2 / |t₁ - t₂| := by
  simp [pairSquareLinearRatio, h]

/-- Formula for `pairSquareLinearRatio` when `t₁ < t₂`. -/
theorem pairSquareLinearRatio_of_lt {f : ℝ → Plane} {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    pairSquareLinearRatio f t₁ t₂ = ‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁) := by
  rw [pairSquareLinearRatio_of_ne h.ne, norm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr h)]

/-- The supremal square-linear ratio of `f : ℝ → Plane` over distinct pairs in a set `s ⊆ ℝ`,
valued in `ℝ≥0∞` so unbounded ratios are represented faithfully as `⊤`. -/
noncomputable def squareLinearRatioOn (f : ℝ → Plane) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ (t₁ ∈ s) (t₂ ∈ s) (_ : t₁ < t₂), ENNReal.ofReal (‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁))

/-- Unfolding equation for `squareLinearRatioOn`. -/
theorem squareLinearRatioOn_def (f : ℝ → Plane) (s : Set ℝ) :
    squareLinearRatioOn f s =
      ⨆ (t₁ ∈ s) (t₂ ∈ s) (_ : t₁ < t₂), ENNReal.ofReal (‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁)) := by
  rfl

/-- The square-linear ratio of a curve `f : ℝ → Plane` on the unit interval `[0, 1]`. -/
noncomputable def squareLinearRatio (f : ℝ → Plane) : ℝ≥0∞ :=
  squareLinearRatioOn f (Set.Icc 0 1)

/-- Unfolding equation for `squareLinearRatio`. -/
theorem squareLinearRatio_def (f : ℝ → Plane) :
    squareLinearRatio f = squareLinearRatioOn f (Set.Icc 0 1) := by
  rfl

/-- Equivalence between `squareLinearRatioOn` and the supremum of `pairSquareLinearRatio` over all
ordered pairs in `s`. -/
theorem squareLinearRatioOn_eq_biSup_pair (f : ℝ → Plane) (s : Set ℝ) :
    squareLinearRatioOn f s =
      ⨆ (t₁ ∈ s) (t₂ ∈ s), ENNReal.ofReal (pairSquareLinearRatio f t₁ t₂) := by
  apply le_antisymm
  · refine iSup₂_le fun t₁ ht₁ ↦ iSup₂_le fun t₂ ht₂ ↦ iSup_le fun hlt ↦ ?_
    rw [← pairSquareLinearRatio_of_lt hlt]
    exact le_iSup₂_of_le t₁ ht₁ (le_iSup₂_of_le t₂ ht₂ le_rfl)
  · refine iSup₂_le fun t₁ ht₁ ↦ iSup₂_le fun t₂ ht₂ ↦ ?_
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · rw [pairSquareLinearRatio_of_lt hlt]
      exact le_iSup₂_of_le t₁ ht₁ (le_iSup₂_of_le t₂ ht₂ (le_iSup_of_le hlt le_rfl))
    · simp
    · rw [pairSquareLinearRatio_comm, pairSquareLinearRatio_of_lt hgt]
      exact le_iSup₂_of_le t₂ ht₂ (le_iSup₂_of_le t₁ ht₁ (le_iSup_of_le hgt le_rfl))

/-- Monotonicity of `squareLinearRatioOn` in the domain set. -/
theorem squareLinearRatioOn_mono {f : ℝ → Plane} {s₁ s₂ : Set ℝ} (h : s₁ ⊆ s₂) :
    squareLinearRatioOn f s₁ ≤ squareLinearRatioOn f s₂ :=
  iSup₂_le fun t₁ ht₁ ↦ iSup₂_le fun t₂ ht₂ ↦ iSup_le fun hlt ↦
    le_iSup₂_of_le t₁ (h ht₁) (le_iSup₂_of_le t₂ (h ht₂) (le_iSup_of_le hlt le_rfl))

/-- Upper-bound characterization of `squareLinearRatioOn` for `0 ≤ κ`. -/
theorem squareLinearRatioOn_le_ofReal_iff {f : ℝ → Plane} {s : Set ℝ} {κ : ℝ} (hκ : 0 ≤ κ) :
    squareLinearRatioOn f s ≤ ENNReal.ofReal κ ↔
      ∀ ⦃t₁⦄, t₁ ∈ s → ∀ ⦃t₂⦄, t₂ ∈ s → t₁ < t₂ → ‖f t₂ - f t₁‖ ^ 2 ≤ κ * (t₂ - t₁) := by
  simp only [squareLinearRatioOn, iSup_le_iff]
  refine forall₂_congr fun t₁ _ ↦ forall₂_congr fun t₂ _ ↦ forall_congr' fun hlt ↦ ?_
  rw [ENNReal.ofReal_le_ofReal_iff hκ, div_le_iff₀ (sub_pos.mpr hlt)]

/-- Upper-bound characterization of `squareLinearRatio` on `[0, 1]` for `0 ≤ κ`. -/
theorem squareLinearRatio_le_ofReal_iff {f : ℝ → Plane} {κ : ℝ} (hκ : 0 ≤ κ) :
    squareLinearRatio f ≤ ENNReal.ofReal κ ↔
      ∀ ⦃t₁⦄, t₁ ∈ Set.Icc (0 : ℝ) 1 → ∀ ⦃t₂⦄, t₂ ∈ Set.Icc (0 : ℝ) 1 → t₁ < t₂ →
        ‖f t₂ - f t₁‖ ^ 2 ≤ κ * (t₂ - t₁) :=
  squareLinearRatioOn_le_ofReal_iff hκ

/-- Strict lower-bound characterization of `squareLinearRatioOn` for `0 ≤ κ`. -/
theorem ofReal_lt_squareLinearRatioOn_iff {f : ℝ → Plane} {s : Set ℝ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ENNReal.ofReal κ < squareLinearRatioOn f s ↔
      ∃ t₁ ∈ s, ∃ t₂ ∈ s, t₁ < t₂ ∧ κ * (t₂ - t₁) < ‖f t₂ - f t₁‖ ^ 2 := by
  rw [← not_le, squareLinearRatioOn_le_ofReal_iff hκ]
  push Not
  rfl

/-- Strict lower-bound characterization of `squareLinearRatio` on `[0, 1]` for `0 ≤ κ`. -/
theorem ofReal_lt_squareLinearRatio_iff {f : ℝ → Plane} {κ : ℝ} (hκ : 0 ≤ κ) :
    ENNReal.ofReal κ < squareLinearRatio f ↔
      ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
        t₁ < t₂ ∧ κ * (t₂ - t₁) < ‖f t₂ - f t₁‖ ^ 2 :=
  ofReal_lt_squareLinearRatioOn_iff hκ

/-- Symmetric-pair form of `ENNReal.ofReal κ < squareLinearRatio f` for `0 ≤ κ`. -/
theorem ofReal_lt_squareLinearRatio_iff_exists_pair {f : ℝ → Plane} {κ : ℝ} (hκ : 0 ≤ κ) :
    ENNReal.ofReal κ < squareLinearRatio f ↔
      ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, κ * |x - y| < ‖f x - f y‖ ^ 2 := by
  rw [ofReal_lt_squareLinearRatio_iff hκ]
  constructor
  · rintro ⟨t₁, ht₁, t₂, ht₂, hlt, hgt⟩
    exact ⟨t₂, ht₂, t₁, ht₁, by rwa [abs_of_pos (sub_pos.mpr hlt)]⟩
  · rintro ⟨x, hx, y, hy, hgt⟩
    rcases lt_trichotomy x y with hlt | rfl | hgt'
    · refine ⟨x, hx, y, hy, hlt, ?_⟩
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), norm_sub_rev] at hgt
    · simp at hgt
    · refine ⟨y, hy, x, hx, hgt', ?_⟩
      rwa [abs_of_pos (sub_pos.mpr hgt')] at hgt

/-! ### First and last passage moments -/

/-- The first passage moment $V_f = \inf([0, 1] \cap f^{-1}(\{V\}))$ of a curve `f` through `V`. -/
noncomputable def firstMoment (f : ℝ → Plane) (V : Plane) : ℝ :=
  sInf (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V})

/-- The last passage moment $V^f = \sup([0, 1] \cap f^{-1}(\{V\}))$ of a curve `f` through `V`. -/
noncomputable def lastMoment (f : ℝ → Plane) (V : Plane) : ℝ :=
  sSup (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V})

/-- Unfolding equation for `firstMoment`. -/
theorem firstMoment_def (f : ℝ → Plane) (V : Plane) :
    firstMoment f V = sInf (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V}) := by
  rfl

/-- Unfolding equation for `lastMoment`. -/
theorem lastMoment_def (f : ℝ → Plane) (V : Plane) :
    lastMoment f V = sSup (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V}) := by
  rfl

private theorem isCompact_preimage_inter_Icc {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (V : Plane) :
    IsCompact (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V}) :=
  isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left

private theorem firstMoment_mem_preimage {f : ℝ → Plane} {V : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) :
    firstMoment f V ∈ Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V} := by
  rcases hV with ⟨t, ht, hft⟩
  exact (isCompact_preimage_inter_Icc hf V).sInf_mem ⟨t, ht, hft⟩

private theorem lastMoment_mem_preimage {f : ℝ → Plane} {V : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) :
    lastMoment f V ∈ Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V} := by
  rcases hV with ⟨t, ht, hft⟩
  exact (isCompact_preimage_inter_Icc hf V).sSup_mem ⟨t, ht, hft⟩

/-- The first passage moment lies in `[0, 1]` whenever `V` is in the image of `[0, 1]`. -/
theorem firstMoment_mem_Icc {f : ℝ → Plane} {V : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) :
    firstMoment f V ∈ Set.Icc (0 : ℝ) 1 :=
  (firstMoment_mem_preimage hf hV).1

/-- The last passage moment lies in `[0, 1]` whenever `V` is in the image of `[0, 1]`. -/
theorem lastMoment_mem_Icc {f : ℝ → Plane} {V : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) :
    lastMoment f V ∈ Set.Icc (0 : ℝ) 1 :=
  (lastMoment_mem_preimage hf hV).1

/-- Any parameter `t ∈ [0, 1]` with `f t = V` is at least `firstMoment f V`. -/
theorem firstMoment_le_of_eq {f : ℝ → Plane} {V : Plane} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hft : f t = V) :
    firstMoment f V ≤ t :=
  csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨ht, hft⟩

/-- Any parameter `t ∈ [0, 1]` with `f t = V` is at most `lastMoment f V`. -/
theorem le_lastMoment_of_eq {f : ℝ → Plane} {V : Plane} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hft : f t = V) :
    t ≤ lastMoment f V :=
  le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨ht, hft⟩

/-- Ordering between the first and last passage moments: `firstMoment f V ≤ lastMoment f V`. -/
theorem firstMoment_le_lastMoment {f : ℝ → Plane} {V : Plane}
    (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) :
    firstMoment f V ≤ lastMoment f V := by
  rcases hV with ⟨t, ht, hft⟩
  exact (firstMoment_le_of_eq ht hft).trans (le_lastMoment_of_eq ht hft)

/-- A continuous curve attains `V` at `firstMoment f V`. -/
theorem apply_firstMoment {f : ℝ → Plane} {V : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) :
    f (firstMoment f V) = V :=
  (firstMoment_mem_preimage hf hV).2

/-- A continuous curve attains `V` at `lastMoment f V`. -/
theorem apply_lastMoment {f : ℝ → Plane} {V : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) :
    f (lastMoment f V) = V :=
  (lastMoment_mem_preimage hf hV).2

/-- All preimages of `V` in `[0, 1]` lie in `[firstMoment f V, lastMoment f V]`. -/
theorem preimage_inter_Icc_subset_Icc_moments (f : ℝ → Plane) (V : Plane) :
    Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {V} ⊆ Set.Icc (firstMoment f V) (lastMoment f V) :=
  fun _ ht ↦ ⟨firstMoment_le_of_eq ht.1 ht.2, le_lastMoment_of_eq ht.1 ht.2⟩

/-- Distinct image points have distinct first passage moments. -/
theorem firstMoment_ne_of_ne {f : ℝ → Plane} {V W : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) (hW : W ∈ f '' Set.Icc (0 : ℝ) 1) (hVW : V ≠ W) :
    firstMoment f V ≠ firstMoment f W := by
  intro h
  apply hVW
  rw [← apply_firstMoment hf hV, ← apply_firstMoment hf hW, h]

/-- Distinct image points have distinct last passage moments. -/
theorem lastMoment_ne_of_ne {f : ℝ → Plane} {V W : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) (hW : W ∈ f '' Set.Icc (0 : ℝ) 1) (hVW : V ≠ W) :
    lastMoment f V ≠ lastMoment f W := by
  intro h
  apply hVW
  rw [← apply_lastMoment hf hV, ← apply_lastMoment hf hW, h]

/-- For distinct image points, the first passage moment of one differs from the last passage
moment of the other. -/
theorem firstMoment_ne_lastMoment_of_ne {f : ℝ → Plane} {V W : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hV : V ∈ f '' Set.Icc (0 : ℝ) 1) (hW : W ∈ f '' Set.Icc (0 : ℝ) 1) (hVW : V ≠ W) :
    firstMoment f V ≠ lastMoment f W := by
  intro h
  apply hVW
  rw [← apply_firstMoment hf hV, ← apply_lastMoment hf hW, h]

/-! ### Chain inequality and equality characterization -/

/-- The link square-linear ratio along the `i`-th step of a chain `t : Fin (n + 1) → ℝ`. -/
noncomputable def linkSLR (f : ℝ → Plane) {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 / (t i.succ - t i.castSucc)

/-- Unfolding equation for `linkSLR`. -/
theorem linkSLR_def (f : ℝ → Plane) {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) :
    linkSLR f t i = ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 / (t i.succ - t i.castSucc) := by
  rfl

/-- The maximum link square-linear ratio along a chain `t : Fin (n + 1) → ℝ` with `0 < n`. -/
noncomputable def maxLinkSLR (f : ℝ → Plane) {n : ℕ} (t : Fin (n + 1) → ℝ) (hn : 0 < n) : ℝ :=
  (Finset.univ.image (linkSLR f t)).max'
    (Finset.image_nonempty.mpr (@Finset.univ_nonempty (Fin n) _ (Fin.pos_iff_nonempty.mp hn)))

/-- Unfolding equation for `maxLinkSLR`. -/
theorem maxLinkSLR_def (f : ℝ → Plane) {n : ℕ} (t : Fin (n + 1) → ℝ) (hn : 0 < n) :
    maxLinkSLR f t hn =
      (Finset.univ.image (linkSLR f t)).max'
        (Finset.image_nonempty.mpr
          (@Finset.univ_nonempty (Fin n) _ (Fin.pos_iff_nonempty.mp hn))) := by
  rfl

/-- Each link square-linear ratio is bounded above by `maxLinkSLR`. -/
theorem linkSLR_le_maxLinkSLR (f : ℝ → Plane) {n : ℕ} (t : Fin (n + 1) → ℝ) (hn : 0 < n)
    (i : Fin n) :
    ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 / (t i.succ - t i.castSucc) ≤ maxLinkSLR f t hn :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem (linkSLR f t) (Finset.mem_univ i))

/-- Upper-bound characterization of `maxLinkSLR`. -/
theorem maxLinkSLR_le_iff {f : ℝ → Plane} {n : ℕ} {t : Fin (n + 1) → ℝ} (hn : 0 < n) {c : ℝ} :
    maxLinkSLR f t hn ≤ c ↔
      ∀ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 / (t i.succ - t i.castSucc) ≤ c := by
  rw [maxLinkSLR, Finset.max'_le_iff]
  simp [linkSLR]

private theorem sum_sub_succ_castSucc {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (t i.succ - t i.castSucc) = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j ↦ t j.castSucc)
    have hcongr :
        (∑ j : Fin m, (t j.castSucc.succ - t j.castSucc.castSucc)) =
          ∑ j : Fin m, (t j.succ.castSucc - t j.castSucc.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, hih, Fin.succ_last, Fin.castSucc_zero]
    ring

private theorem castSucc_lt_succ_apply {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (i : Fin n) : t i.castSucc < t i.succ :=
  ht (Fin.lt_def.mpr (by simp [Fin.val_castSucc]))

private theorem zero_lt_last_apply {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (hn : 0 < n) : t 0 < t (Fin.last n) :=
  ht (Fin.lt_def.mpr (by simpa using hn))

/-- Along any strictly increasing chain `t : Fin (n + 1) → ℝ` (`0 < n`), the total squared link
sum divided by `t (Fin.last n) - t 0` does not exceed the maximum link square-linear ratio. -/
theorem sum_norm_sq_div_le_max_link (f : ℝ → Plane) {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) (hn : 0 < n) :
    (∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2) / (t (Fin.last n) - t 0) ≤
      maxLinkSLR f t hn := by
  rw [div_le_iff₀ (sub_pos.mpr (zero_lt_last_apply ht hn)), ← sum_sub_succ_castSucc t,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (div_le_iff₀ (sub_pos.mpr (castSucc_lt_succ_apply ht i))).mp
    (linkSLR_le_maxLinkSLR f t hn i)

/-- Equality holds in `sum_norm_sq_div_le_max_link` if and only if every link square-linear ratio
along the chain equals `maxLinkSLR f t hn`. -/
theorem sum_norm_sq_div_eq_max_link_iff (f : ℝ → Plane) {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) (hn : 0 < n) :
    (∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2) / (t (Fin.last n) - t 0) =
      maxLinkSLR f t hn ↔
    ∀ i : Fin n,
      ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 / (t i.succ - t i.castSucc) = maxLinkSLR f t hn := by
  have htot : 0 < t (Fin.last n) - t 0 := sub_pos.mpr (zero_lt_last_apply ht hn)
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 ≤ maxLinkSLR f t hn * (t i.succ - t i.castSucc) :=
    fun i _ ↦ (div_le_iff₀ (sub_pos.mpr (castSucc_lt_succ_apply ht i))).mp
      (linkSLR_le_maxLinkSLR f t hn i)
  rw [div_eq_iff htot.ne', ← sum_sub_succ_castSucc t, Finset.mul_sum,
    Finset.sum_eq_sum_iff_of_le hle]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left]
  exact (div_eq_iff (sub_pos.mpr (castSucc_lt_succ_apply ht i)).ne').symm

private theorem chain_mem_Icc {n : ℕ} {a b : ℝ} {t : Fin (n + 1) → ℝ}
    (ha : a ≤ t 0) (hb : t (Fin.last n) ≤ b) (ht : StrictMono t) (k : Fin (n + 1)) :
    t k ∈ Set.Icc a b :=
  ⟨ha.trans (ht.monotone (Fin.zero_le k)), (ht.monotone (Fin.le_last k)).trans hb⟩

/-- If `squareLinearRatioOn f (Set.Icc a b) ≤ ENNReal.ofReal κ` (`0 ≤ κ`), the sum of squared link
lengths along any strictly increasing chain in `[a, b]` is bounded by `κ * (t_n - t_0)`. -/
theorem sum_norm_sq_le_mul_sub_of_squareLinearRatioOn_le {f : ℝ → Plane} {a b κ : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (hκ : 0 ≤ κ)
    (hslr : squareLinearRatioOn f (Set.Icc a b) ≤ ENNReal.ofReal κ)
    (ha : a ≤ t 0) (hb : t (Fin.last n) ≤ b) (ht : StrictMono t) :
    ∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 ≤ κ * (t (Fin.last n) - t 0) := by
  have hbound := (squareLinearRatioOn_le_ofReal_iff hκ).mp hslr
  rw [← sum_sub_succ_castSucc t, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ hbound
    (chain_mem_Icc ha hb ht i.castSucc) (chain_mem_Icc ha hb ht i.succ)
    (castSucc_lt_succ_apply ht i)

/-- If `squareLinearRatioOn f (Set.Icc a b) ≤ ENNReal.ofReal κ` (`0 ≤ κ`), the sum of squared link
lengths along any strictly increasing chain in `[a, b]` is bounded by `κ * (b - a)`. -/
theorem sum_norm_sq_le_of_squareLinearRatioOn_le {f : ℝ → Plane} {a b κ : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (hκ : 0 ≤ κ)
    (hslr : squareLinearRatioOn f (Set.Icc a b) ≤ ENNReal.ofReal κ)
    (ha : a ≤ t 0) (hb : t (Fin.last n) ≤ b) (ht : StrictMono t) :
    ∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 ≤ κ * (b - a) := by
  refine (sum_norm_sq_le_mul_sub_of_squareLinearRatioOn_le hκ hslr ha hb ht).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hκ

/-- Unit-interval specialization of `sum_norm_sq_le_of_squareLinearRatioOn_le`. -/
theorem sum_norm_sq_le_of_squareLinearRatio_le {f : ℝ → Plane} {κ : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (hκ : 0 ≤ κ) (hslr : squareLinearRatio f ≤ ENNReal.ofReal κ)
    (h0 : 0 ≤ t 0) (h1 : t (Fin.last n) ≤ 1) (ht : StrictMono t) :
    ∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 ≤ κ := by
  simpa using sum_norm_sq_le_of_squareLinearRatioOn_le hκ hslr h0 h1 ht

/-- When `0 < κ`, `squareLinearRatioOn f (Set.Icc a b) ≤ ENNReal.ofReal κ`, and the sum of squared
link lengths along a strictly increasing chain in `[a, b]` equals `κ * (b - a)`, the chain begins
at `a`, ends at `b`, and achieves squared length `κ * (t_{i+1} - t_i)` on every link. -/
theorem eq_endpoints_and_links_of_sum_norm_sq_eq {f : ℝ → Plane} {a b κ : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (hκ : 0 < κ)
    (hslr : squareLinearRatioOn f (Set.Icc a b) ≤ ENNReal.ofReal κ)
    (ha : a ≤ t 0) (hb : t (Fin.last n) ≤ b) (ht : StrictMono t)
    (heq : ∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 = κ * (b - a)) :
    t 0 = a ∧ t (Fin.last n) = b ∧
      ∀ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 = κ * (t i.succ - t i.castSucc) := by
  have hmid := sum_norm_sq_le_mul_sub_of_squareLinearRatioOn_le hκ.le hslr ha hb ht
  rw [heq] at hmid
  have hsub : b - a ≤ t (Fin.last n) - t 0 := le_of_mul_le_mul_left hmid hκ
  have ht0 : t 0 = a := by linarith
  have htn : t (Fin.last n) = b := by linarith
  refine ⟨ht0, htn, ?_⟩
  have hbound := (squareLinearRatioOn_le_ofReal_iff hκ.le).mp hslr
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 ≤ κ * (t i.succ - t i.castSucc) :=
    fun i _ ↦ hbound (chain_mem_Icc ha hb ht i.castSucc) (chain_mem_Icc ha hb ht i.succ)
      (castSucc_lt_succ_apply ht i)
  have hsum_eq : ∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 =
      ∑ i : Fin n, κ * (t i.succ - t i.castSucc) := by
    rw [← Finset.mul_sum, sum_sub_succ_castSucc, ht0, htn, heq]
  intro i
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)

/-- Unit-interval specialization of `eq_endpoints_and_links_of_sum_norm_sq_eq`. -/
theorem eq_zero_one_and_links_of_sum_norm_sq_eq {f : ℝ → Plane} {κ : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (hκ : 0 < κ) (hslr : squareLinearRatio f ≤ ENNReal.ofReal κ)
    (h0 : 0 ≤ t 0) (h1 : t (Fin.last n) ≤ 1) (ht : StrictMono t)
    (heq : ∑ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 = κ) :
    t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, ‖f (t i.succ) - f (t i.castSucc)‖ ^ 2 = κ * (t i.succ - t i.castSucc) :=
  eq_endpoints_and_links_of_sum_norm_sq_eq hκ hslr h0 h1 ht (by simpa using heq)

/-! ### Diameter-disk containment and boundary equality -/

private theorem norm_sq_midpoint_identity (x u v : Plane) :
    ‖x - u‖ ^ 2 + ‖v - x‖ ^ 2 - ‖v - u‖ ^ 2 =
      2 * (‖x - midpoint ℝ u v‖ ^ 2 - (‖v - u‖ / 2) ^ 2) := by
  have hm : ∀ i : Fin 2, (midpoint ℝ u v) i = (u i + v i) / 2 := fun i ↦ by
    rw [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [norm_sq_eq_coords x u, norm_sq_eq_coords v x, norm_sq_eq_coords x (midpoint ℝ u v),
    hm 0, hm 1]
  have hvu : (‖v - u‖ / 2) ^ 2 = ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) / 4 := by
    calc
      (‖v - u‖ / 2) ^ 2 = ‖v - u‖ ^ 2 / 4 := by ring
      _ = ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) / 4 := by rw [norm_sq_eq_coords]
  rw [hvu, norm_sq_eq_coords v u]
  ring

private theorem inner_sub_identity (x u v : Plane) :
    2 * ⟪x - u, x - v⟫_ℝ = ‖x - u‖ ^ 2 + ‖v - x‖ ^ 2 - ‖v - u‖ ^ 2 := by
  have hv : v - u = (x - u) - (x - v) := by abel
  rw [hv, norm_sub_sq_real (x - u) (x - v), norm_sub_rev v x]
  ring

/-- Characterization of the closed disk with diameter `[u, v]` via the sum of squared distances to
the endpoints `u` and `v`. -/
theorem mem_closedBall_midpoint_iff (x u v : Plane) :
    x ∈ Metric.closedBall (midpoint ℝ u v) (‖v - u‖ / 2) ↔
      ‖x - u‖ ^ 2 + ‖v - x‖ ^ 2 ≤ ‖v - u‖ ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖v - u‖ / 2)]
  have hid := norm_sq_midpoint_identity x u v
  constructor <;> intro h <;> linarith

/-- Characterization of the boundary circle with diameter `[u, v]` via Thales' right-triangle
equality `‖x - u‖ ^ 2 + ‖v - x‖ ^ 2 = ‖v - u‖ ^ 2`. -/
theorem mem_sphere_midpoint_iff (x u v : Plane) :
    x ∈ Metric.sphere (midpoint ℝ u v) (‖v - u‖ / 2) ↔
      ‖x - u‖ ^ 2 + ‖v - x‖ ^ 2 = ‖v - u‖ ^ 2 := by
  rw [Metric.mem_sphere, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖v - u‖ / 2)]
  have hid := norm_sq_midpoint_identity x u v
  constructor <;> intro h <;> linarith

/-- If the maximum square-linear ratio on `[a, b]` is achieved on `(a, b)`, then for every
`t ∈ (a, b)` we have `‖f t - f a‖ ^ 2 + ‖f b - f t‖ ^ 2 ≤ ‖f b - f a‖ ^ 2`. -/
theorem norm_sq_add_norm_sq_le_of_max_endpoints {f : ℝ → Plane} {a b : ℝ}
    (hmax : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ < t₂ →
      ‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁) ≤ ‖f b - f a‖ ^ 2 / (b - a))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ‖f t - f a‖ ^ 2 + ‖f b - f t‖ ^ 2 ≤ ‖f b - f a‖ ^ 2 := by
  have hab : a < b := ht.1.trans ht.2
  have h1 := (div_le_iff₀ (sub_pos.mpr ht.1)).mp
    (hmax a ⟨le_rfl, hab.le⟩ t ⟨ht.1.le, ht.2.le⟩ ht.1)
  have h2 := (div_le_iff₀ (sub_pos.mpr ht.2)).mp
    (hmax t ⟨ht.1.le, ht.2.le⟩ b ⟨hab.le, le_rfl⟩ ht.2)
  have hsum :
      ‖f b - f a‖ ^ 2 / (b - a) * (t - a) + ‖f b - f a‖ ^ 2 / (b - a) * (b - t) =
        ‖f b - f a‖ ^ 2 := by
    calc
      ‖f b - f a‖ ^ 2 / (b - a) * (t - a) + ‖f b - f a‖ ^ 2 / (b - a) * (b - t) =
          ‖f b - f a‖ ^ 2 / (b - a) * (b - a) := by ring
      _ = ‖f b - f a‖ ^ 2 := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  linarith

/-- Inner-product form of diameter-disk containment when `(a, b)` maximizes the square-linear ratio
on `[a, b]`: for every `t ∈ [a, b]`, `⟪f t - f a, f t - f b⟫_ℝ ≤ 0`. -/
theorem inner_sub_le_zero_of_max_endpoints {f : ℝ → Plane} {a b : ℝ}
    (hmax : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ < t₂ →
      ‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁) ≤ ‖f b - f a‖ ^ 2 / (b - a))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ⟪f t - f a, f t - f b⟫_ℝ ≤ 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · simp
    · have hineq := norm_sq_add_norm_sq_le_of_max_endpoints hmax ⟨hat, htb⟩
      have hid := inner_sub_identity (f t) (f a) (f b)
      linarith

/-- If the maximum square-linear ratio on `[a, b]` is achieved at `(a, b)`, then `f '' Set.Icc a b`
is contained in the closed disk with diameter `[f a, f b]`. -/
theorem image_Icc_subset_closedBall_of_max_endpoints {f : ℝ → Plane} {a b : ℝ}
    (hmax : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ < t₂ →
      ‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁) ≤ ‖f b - f a‖ ^ 2 / (b - a)) :
    f '' Set.Icc a b ⊆ Metric.closedBall (midpoint ℝ (f a) (f b)) (‖f b - f a‖ / 2) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closedBall_midpoint_iff]
  have hin := inner_sub_le_zero_of_max_endpoints hmax ht
  have hid := inner_sub_identity (f t) (f a) (f b)
  linarith

/-- For any `t ∈ (a, b)` whose image lies on the boundary circle with diameter `[f a, f b]`, both
sub-intervals `[a, t]` and `[t, b]` achieve the maximal square-linear ratio
`‖f b - f a‖ ^ 2 / (b - a)`. -/
theorem eq_endpoint_slr_of_mem_sphere {f : ℝ → Plane} {a b : ℝ}
    (hmax : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ < t₂ →
      ‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁) ≤ ‖f b - f a‖ ^ 2 / (b - a))
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hsph : f t ∈ Metric.sphere (midpoint ℝ (f a) (f b)) (‖f b - f a‖ / 2)) :
    ‖f t - f a‖ ^ 2 / (t - a) = ‖f b - f a‖ ^ 2 / (b - a) ∧
      ‖f b - f t‖ ^ 2 / (b - t) = ‖f b - f a‖ ^ 2 / (b - a) := by
  have hab : a < b := ht.1.trans ht.2
  have heq : ‖f t - f a‖ ^ 2 + ‖f b - f t‖ ^ 2 = ‖f b - f a‖ ^ 2 :=
    (mem_sphere_midpoint_iff (f t) (f a) (f b)).mp hsph
  have h1 := (div_le_iff₀ (sub_pos.mpr ht.1)).mp
    (hmax a ⟨le_rfl, hab.le⟩ t ⟨ht.1.le, ht.2.le⟩ ht.1)
  have h2 := (div_le_iff₀ (sub_pos.mpr ht.2)).mp
    (hmax t ⟨ht.1.le, ht.2.le⟩ b ⟨hab.le, le_rfl⟩ ht.2)
  have hsum :
      ‖f b - f a‖ ^ 2 / (b - a) * (t - a) + ‖f b - f a‖ ^ 2 / (b - a) * (b - t) =
        ‖f b - f a‖ ^ 2 := by
    calc
      ‖f b - f a‖ ^ 2 / (b - a) * (t - a) + ‖f b - f a‖ ^ 2 / (b - a) * (b - t) =
          ‖f b - f a‖ ^ 2 / (b - a) * (b - a) := by ring
      _ = ‖f b - f a‖ ^ 2 := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have heq1 : ‖f t - f a‖ ^ 2 = ‖f b - f a‖ ^ 2 / (b - a) * (t - a) := by linarith
  have heq2 : ‖f b - f t‖ ^ 2 = ‖f b - f a‖ ^ 2 / (b - a) * (b - t) := by linarith
  exact ⟨(div_eq_iff (sub_pos.mpr ht.1).ne').mpr heq1,
    (div_eq_iff (sub_pos.mpr ht.2).ne').mpr heq2⟩

/-! ### Antipodal boundary preimages on centrally symmetric convex plane bodies -/

/-- A convex, centrally symmetric subset of `Plane` with nonempty interior contains the origin in
its interior. -/
theorem zero_mem_interior_of_convex_symm {C : Set Plane} (hconv : Convex ℝ C)
    (hsym : ∀ x ∈ C, -x ∈ C) (hdim : (interior C).Nonempty) :
    (0 : Plane) ∈ interior C := by
  rcases hdim with ⟨y, hy⟩
  have hneg_sub : (fun x : Plane ↦ -x) ⁻¹' interior C ⊆ interior C := by
    refine interior_maximal ?_ (isOpen_interior.preimage continuous_neg)
    intro z hz
    have hzy : -z ∈ C := interior_subset hz
    simpa using hsym (-z) hzy
  have hnegy : -y ∈ interior C := hneg_sub (by simpa using hy)
  have hmid := hconv.interior hy hnegy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa using hmid

private theorem Icc_subset_convexHull_of_mem {S : Set ℝ} {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    Set.Icc u v ⊆ convexHull ℝ S := by
  rintro t ⟨htu, htv⟩
  rcases eq_or_lt_of_le (htu.trans htv) with rfl | huv
  · have htu' : t = u := le_antisymm htv htu
    subst htu'
    exact subset_convexHull ℝ S hu
  · have hpos : 0 < v - u := sub_pos.mpr huv
    have ha : 0 ≤ (v - t) / (v - u) := div_nonneg (sub_nonneg.mpr htv) hpos.le
    have hb : 0 ≤ (t - u) / (v - u) := div_nonneg (sub_nonneg.mpr htu) hpos.le
    have hab : (v - t) / (v - u) + (t - u) / (v - u) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
    have hcomb : ((v - t) / (v - u)) • u + ((t - u) / (v - u)) • v = t := by
      simp only [smul_eq_mul]
      field_simp [hpos.ne']
      ring
    rw [← hcomb]
    exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hu) (subset_convexHull ℝ S hv) ha hb hab

/-- Let `f` map `[a, b]` continuously onto a convex plane set `C` with nonempty interior that is
centrally symmetric with respect to `0`. Then there exists a boundary point `x ∈ frontier C` whose
preimage convex hull `convexHull ℝ (Set.Icc a b ∩ f ⁻¹' {x})` intersects the preimage
`Set.Icc a b ∩ f ⁻¹' {-x}` of its antipode `-x`. -/
theorem exists_frontier_antipode_mem_convexHull_preimage {a b : ℝ} {C : Set Plane}
    {f : ℝ → Plane} (hf : ContinuousOn f (Set.Icc a b)) (hsurj : f '' Set.Icc a b = C)
    (hconv : Convex ℝ C) (hsym : ∀ x ∈ C, -x ∈ C) (hdim : (interior C).Nonempty) :
    ∃ x ∈ frontier C,
      (convexHull ℝ (Set.Icc a b ∩ f ⁻¹' {x}) ∩ (Set.Icc a b ∩ f ⁻¹' {-x})).Nonempty := by
  by_contra hno
  push Not at hno
  let I : Set ℝ := Set.Icc a b
  have hC_comp : IsCompact C := hsurj ▸ isCompact_Icc.image_of_continuousOn hf
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hC_vonN : Bornology.IsVonNBounded ℝ C :=
    NormedSpace.isVonNBounded_of_isBounded ℝ hC_comp.isBounded
  have h0_int : (0 : Plane) ∈ interior C := zero_mem_interior_of_convex_symm hconv hsym hdim
  have hC_nhds : C ∈ nhds (0 : Plane) := mem_interior_iff_mem_nhds.mp h0_int
  have hC_abs : Absorbent ℝ C := absorbent_nhds_zero hC_nhds
  have hfront_sub : frontier C ⊆ C := by
    rw [frontier_subset_iff_isClosed]
    exact hC_closed
  have hfront_neg : ∀ {x : Plane}, x ∈ frontier C → -x ∈ frontier C := by
    intro x hx
    rw [← gauge_eq_one_iff_mem_frontier hconv hC_nhds] at hx ⊢
    rwa [gauge_neg hsym]
  let γ : ℝ → Plane := fun θ ↦ pt (Real.cos θ) (Real.sin θ)
  have hγ_cont : Continuous γ :=
    continuous_pt.comp (Real.continuous_cos.prodMk Real.continuous_sin)
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := by
    intro θ
    have hsq : ‖γ θ‖ ^ 2 = 1 := by
      have h := norm_sq_pt_sub_pt (Real.cos θ) (Real.sin θ) 0 0
      rw [pt_zero_zero, sub_zero, sub_zero, sub_zero] at h
      rw [h, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (γ θ)]
  have hγ_pi : γ Real.pi = -γ 0 := by
    apply plane_ext <;> simp [γ]
  let Φ : Plane → Plane := gaugeRescale (Metric.ball (0 : Plane) 1) C
  have hΦ_cont : Continuous Φ :=
    continuous_gaugeRescale (convex_ball 0 1) (Metric.ball_mem_nhds 0 zero_lt_one)
      hconv hC_nhds hC_vonN
  have hΦ_neg : ∀ u : Plane, Φ (-u) = -Φ u := by
    intro u
    simp only [Φ, gaugeRescale_def, gauge_unit_ball, norm_neg, gauge_neg hsym, smul_neg]
  let g : ℝ → Plane := fun θ ↦ Φ (γ θ)
  have hg_cont : Continuous g := hΦ_cont.comp hγ_cont
  have hg_front : ∀ θ : ℝ, g θ ∈ frontier C := by
    intro θ
    rw [← gauge_eq_one_iff_mem_frontier hconv hC_nhds]
    simp only [g, Φ]
    rw [gauge_gaugeRescale (Metric.ball (0 : Plane) 1) hC_abs hC_vonN, gauge_unit_ball, hγ_norm]
  have hg_pi : g Real.pi = -g 0 := by
    simp only [g, hγ_pi, hΦ_neg]
  let W₁ : Set Plane :=
    ⋃ m : ℝ, (f '' (I ∩ Set.Ici m))ᶜ ∩ ((fun y : Plane ↦ -y) ⁻¹' (f '' (I ∩ Set.Iic m))ᶜ)
  let W₂ : Set Plane := (fun y : Plane ↦ -y) ⁻¹' W₁
  have hW₁_open : IsOpen W₁ := by
    refine isOpen_iUnion fun m ↦ ?_
    have hc1 : IsCompact (f '' (I ∩ Set.Ici m)) :=
      (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter isClosed_Ici)
        Set.inter_subset_left).image_of_continuousOn (hf.mono Set.inter_subset_left)
    have hc2 : IsCompact (f '' (I ∩ Set.Iic m)) :=
      (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter isClosed_Iic)
        Set.inter_subset_left).image_of_continuousOn (hf.mono Set.inter_subset_left)
    exact hc1.isClosed.isOpen_compl.inter (hc2.isClosed.isOpen_compl.preimage continuous_neg)
  have hW₂_open : IsOpen W₂ := hW₁_open.preimage continuous_neg
  have hpre_props : ∀ x ∈ frontier C,
      (I ∩ f ⁻¹' {x}).Nonempty ∧ IsCompact (I ∩ f ⁻¹' {x}) := by
    intro x hx
    have hxC : x ∈ f '' I := by
      rw [hsurj]
      exact hfront_sub hx
    rcases hxC with ⟨t, ht, hft⟩
    exact ⟨⟨t, ht, hft⟩, isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left⟩
  have hW₁_iff : ∀ x ∈ frontier C,
      x ∈ W₁ ↔ sSup (I ∩ f ⁻¹' {x}) < sInf (I ∩ f ⁻¹' {-x}) := by
    intro x hx
    obtain ⟨hne1, hcp1⟩ := hpre_props x hx
    obtain ⟨hne2, hcp2⟩ := hpre_props (-x) (hfront_neg hx)
    have hhi1 : sSup (I ∩ f ⁻¹' {x}) ∈ I ∩ f ⁻¹' {x} := hcp1.sSup_mem hne1
    have hlo2 : sInf (I ∩ f ⁻¹' {-x}) ∈ I ∩ f ⁻¹' {-x} := hcp2.sInf_mem hne2
    simp only [W₁, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · rintro ⟨m, hm1, hm2⟩
      have hlt1 : sSup (I ∩ f ⁻¹' {x}) < m := by
        by_contra! hge
        exact hm1 ⟨sSup (I ∩ f ⁻¹' {x}), ⟨hhi1.1, hge⟩, hhi1.2⟩
      have hlt2 : m < sInf (I ∩ f ⁻¹' {-x}) := by
        by_contra! hle
        exact hm2 ⟨sInf (I ∩ f ⁻¹' {-x}), ⟨hlo2.1, hle⟩, hlo2.2⟩
      exact hlt1.trans hlt2
    · intro hlt
      refine ⟨(sSup (I ∩ f ⁻¹' {x}) + sInf (I ∩ f ⁻¹' {-x})) / 2, ?_, ?_⟩
      · rintro ⟨t, ⟨htI, htm⟩, hft⟩
        simp only [Set.mem_Ici] at htm
        have htle : t ≤ sSup (I ∩ f ⁻¹' {x}) := le_csSup hcp1.bddAbove ⟨htI, hft⟩
        linarith
      · rintro ⟨t, ⟨htI, htm⟩, hft⟩
        simp only [Set.mem_Iic] at htm
        have htge : sInf (I ∩ f ⁻¹' {-x}) ≤ t := csInf_le hcp2.bddBelow ⟨htI, hft⟩
        linarith
  have hcover : ∀ x ∈ frontier C, x ∈ W₁ ∪ W₂ := by
    intro x hx
    have hnx : -x ∈ frontier C := hfront_neg hx
    obtain ⟨hne1, hcp1⟩ := hpre_props x hx
    obtain ⟨hne2, hcp2⟩ := hpre_props (-x) hnx
    have hlo1 : sInf (I ∩ f ⁻¹' {x}) ∈ I ∩ f ⁻¹' {x} := hcp1.sInf_mem hne1
    have hhi1 : sSup (I ∩ f ⁻¹' {x}) ∈ I ∩ f ⁻¹' {x} := hcp1.sSup_mem hne1
    have hlo2 : sInf (I ∩ f ⁻¹' {-x}) ∈ I ∩ f ⁻¹' {-x} := hcp2.sInf_mem hne2
    have hhi2 : sSup (I ∩ f ⁻¹' {-x}) ∈ I ∩ f ⁻¹' {-x} := hcp2.sSup_mem hne2
    have hsub1 : Set.Icc (sInf (I ∩ f ⁻¹' {x})) (sSup (I ∩ f ⁻¹' {x})) ⊆
        convexHull ℝ (I ∩ f ⁻¹' {x}) :=
      Icc_subset_convexHull_of_mem hlo1 hhi1
    have hsub2 : Set.Icc (sInf (I ∩ f ⁻¹' {-x})) (sSup (I ∩ f ⁻¹' {-x})) ⊆
        convexHull ℝ (I ∩ f ⁻¹' {-x}) :=
      Icc_subset_convexHull_of_mem hlo2 hhi2
    have hnot1 : sInf (I ∩ f ⁻¹' {-x}) ∉
        Set.Icc (sInf (I ∩ f ⁻¹' {x})) (sSup (I ∩ f ⁻¹' {x})) := by
      intro hmem
      exact Set.eq_empty_iff_forall_notMem.mp (hno x hx) _ ⟨hsub1 hmem, hlo2⟩
    have hnot2 : sInf (I ∩ f ⁻¹' {x}) ∉
        Set.Icc (sInf (I ∩ f ⁻¹' {-x})) (sSup (I ∩ f ⁻¹' {-x})) := by
      intro hmem
      have hlo1' : sInf (I ∩ f ⁻¹' {x}) ∈ I ∩ f ⁻¹' {-(-x)} := by simpa using hlo1
      exact Set.eq_empty_iff_forall_notMem.mp (hno (-x) hnx) _ ⟨hsub2 hmem, hlo1'⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot1 hnot2
    rcases le_or_gt (sInf (I ∩ f ⁻¹' {x})) (sInf (I ∩ f ⁻¹' {-x})) with hle | hgt
    · rcases hnot1 with h1 | h1
      · linarith
      · exact Or.inl ((hW₁_iff x hx).mpr h1)
    · rcases hnot2 with h2 | h2
      · linarith
      · have hW₂ : -x ∈ W₁ := (hW₁_iff (-x) hnx).mpr (by simpa using h2)
        exact Or.inr hW₂
  have hdisj : ∀ x ∈ frontier C, ¬ (x ∈ W₁ ∧ x ∈ W₂) := by
    intro x hx ⟨h1, h2⟩
    have hnx : -x ∈ frontier C := hfront_neg hx
    obtain ⟨hne1, hcp1⟩ := hpre_props x hx
    obtain ⟨hne2, hcp2⟩ := hpre_props (-x) hnx
    have hle1 : sInf (I ∩ f ⁻¹' {x}) ≤ sSup (I ∩ f ⁻¹' {x}) :=
      csInf_le hcp1.bddBelow (hcp1.sSup_mem hne1)
    have hle2 : sInf (I ∩ f ⁻¹' {-x}) ≤ sSup (I ∩ f ⁻¹' {-x}) :=
      csInf_le hcp2.bddBelow (hcp2.sSup_mem hne2)
    have hlt1 : sSup (I ∩ f ⁻¹' {x}) < sInf (I ∩ f ⁻¹' {-x}) := (hW₁_iff x hx).mp h1
    have hlt2 : sSup (I ∩ f ⁻¹' {-x}) < sInf (I ∩ f ⁻¹' {x}) := by
      simpa using (hW₁_iff (-x) hnx).mp h2
    linarith
  let K : Set ℝ := Set.Icc 0 Real.pi
  have h0K : (0 : ℝ) ∈ K := ⟨le_rfl, Real.pi_pos.le⟩
  have hpiK : Real.pi ∈ K := ⟨Real.pi_pos.le, le_rfl⟩
  have hK_sub : K ⊆ g ⁻¹' W₁ ∪ g ⁻¹' W₂ := fun θ _ ↦ hcover (g θ) (hg_front θ)
  have hKU₁ : (K ∩ g ⁻¹' W₁).Nonempty := by
    rcases hcover (g 0) (hg_front 0) with h0 | h0
    · exact ⟨0, h0K, h0⟩
    · refine ⟨Real.pi, hpiK, ?_⟩
      change g Real.pi ∈ W₁
      rw [hg_pi]
      exact h0
  have hKU₂ : (K ∩ g ⁻¹' W₂).Nonempty := by
    rcases hcover (g 0) (hg_front 0) with h0 | h0
    · refine ⟨Real.pi, hpiK, ?_⟩
      change -g Real.pi ∈ W₁
      rw [hg_pi, neg_neg]
      exact h0
    · exact ⟨0, h0K, h0⟩
  obtain ⟨θ, _, hθ₁, hθ₂⟩ :=
    isPreconnected_Icc (g ⁻¹' W₁) (g ⁻¹' W₂) (hW₁_open.preimage hg_cont)
      (hW₂_open.preimage hg_cont) hK_sub hKU₁ hKU₂
  exact hdisj (g θ) (hg_front θ) ⟨hθ₁, hθ₂⟩

/-- Unit-square specialization in terms of passage moments: for any continuous surjection
`f : [0, 1] → unitSquare`, there exist antipodal boundary points `E, F ∈ frontier unitSquare`
(`E + F = pt 1 1`) such that `firstMoment f E < firstMoment f F < lastMoment f E`. -/
theorem exists_unitSquare_antipode_between_moments {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) :
    ∃ E ∈ frontier unitSquare, ∃ F ∈ frontier unitSquare,
      E + F = pt 1 1 ∧ firstMoment f E < firstMoment f F ∧ firstMoment f F < lastMoment f E := by
  let c : Plane := pt (1 / 2) (1 / 2)
  have hcc : c + c = pt 1 1 := plane_ext (by norm_num [c]) (by norm_num [c])
  let τ : Plane ≃ₜ Plane := Homeomorph.subRight c
  let C : Set Plane := τ '' unitSquare
  let f₀ : ℝ → Plane := fun t ↦ f t - c
  have hf₀ : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1) := hf.sub continuousOn_const
  have hsurj₀ : f₀ '' Set.Icc (0 : ℝ) 1 = C := by
    change (τ ∘ f) '' Set.Icc (0 : ℝ) 1 = τ '' unitSquare
    rw [Set.image_comp, hsurj]
  have hconv₀ : Convex ℝ C := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    refine ⟨a • p + b • q, convex_unitSquare hp hq ha hb hab, ?_⟩
    change a • p + b • q - c = a • (p - c) + b • (q - c)
    have hc1 : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [hc1]
    rw [smul_sub, smul_sub]
    abel
  have hsym₀ : ∀ x ∈ C, -x ∈ C := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨pt 1 1 - p, ?_, ?_⟩
    · rw [mem_unitSquare_iff] at hp ⊢
      constructor <;> constructor <;>
        simp only [PiLp.sub_apply, pt_apply_zero, pt_apply_one] <;>
        linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    · change pt 1 1 - p - c = -(p - c)
      rw [← hcc]
      abel
  have hc_int : c ∈ interior unitSquare := by
    rw [interior_unitSquare]
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, c, pt_apply_zero, pt_apply_one]
    norm_num
  have h0_int : (0 : Plane) ∈ interior C := by
    rw [← τ.image_interior unitSquare]
    exact ⟨c, hc_int, sub_self c⟩
  obtain ⟨x, hx_front, t_F, ht_conv, ht_F⟩ :=
    exists_frontier_antipode_mem_convexHull_preimage hf₀ hsurj₀ hconv₀ hsym₀ ⟨0, h0_int⟩
  have hnx_front : -x ∈ frontier C := by
    have hC_nhds : C ∈ nhds (0 : Plane) := mem_interior_iff_mem_nhds.mp h0_int
    rw [← gauge_eq_one_iff_mem_frontier hconv₀ hC_nhds] at hx_front ⊢
    rwa [gauge_neg hsym₀]
  let E₀ : Plane := x + c
  let F₀ : Plane := -x + c
  have hE₀_front : E₀ ∈ frontier unitSquare := by
    have hx' : x ∈ τ '' frontier unitSquare := by rwa [τ.image_frontier unitSquare]
    rcases hx' with ⟨p, hp, hpx⟩
    have hpE : p = E₀ := by
      change p - c = x at hpx
      change p = x + c
      rw [← hpx, sub_add_cancel]
    rwa [← hpE]
  have hF₀_front : F₀ ∈ frontier unitSquare := by
    have hnx' : -x ∈ τ '' frontier unitSquare := by rwa [τ.image_frontier unitSquare]
    rcases hnx' with ⟨p, hp, hpx⟩
    have hpF : p = F₀ := by
      change p - c = -x at hpx
      change p = -x + c
      rw [← hpx, sub_add_cancel]
    rwa [← hpF]
  have hEF_sum : E₀ + F₀ = pt 1 1 := by
    change (x + c) + (-x + c) = pt 1 1
    rw [← hcc]
    abel
  have hFE_sum : F₀ + E₀ = pt 1 1 := by rw [add_comm, hEF_sum]
  have hEF_ne : E₀ ≠ F₀ := by
    intro hEq
    have hx0 : x = 0 := by
      have h2 : x = -x := add_right_cancel hEq
      ext i
      simp only [PiLp.zero_apply]
      have hi := congr_arg (fun p : Plane ↦ p i) h2
      simp only [PiLp.neg_apply] at hi
      linarith
    rw [hx0] at hx_front
    exact hx_front.2 h0_int
  have hfront_sub : frontier unitSquare ⊆ unitSquare :=
    frontier_subset_iff_isClosed.mpr isClosed_unitSquare
  have hE₀_im : E₀ ∈ f '' Set.Icc (0 : ℝ) 1 := by
    rw [hsurj]
    exact hfront_sub hE₀_front
  have hF₀_im : F₀ ∈ f '' Set.Icc (0 : ℝ) 1 := by
    rw [hsurj]
    exact hfront_sub hF₀_front
  have hpre_E : f₀ ⁻¹' {x} = f ⁻¹' {E₀} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f₀, E₀, sub_eq_iff_eq_add]
  have hpre_F : f₀ ⁻¹' {-x} = f ⁻¹' {F₀} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f₀, F₀, sub_eq_iff_eq_add]
  rw [hpre_E] at ht_conv
  rw [hpre_F] at ht_F
  have ht_in_E : t_F ∈ Set.Icc (firstMoment f E₀) (lastMoment f E₀) :=
    convexHull_min (preimage_inter_Icc_subset_Icc_moments f E₀)
      (convex_Icc (firstMoment f E₀) (lastMoment f E₀)) ht_conv
  have hFf_le_t : firstMoment f F₀ ≤ t_F := firstMoment_le_of_eq ht_F.1 ht_F.2
  have ht_le_Fl : t_F ≤ lastMoment f F₀ := le_lastMoment_of_eq ht_F.1 ht_F.2
  have hne_Ef_Ff : firstMoment f E₀ ≠ firstMoment f F₀ :=
    firstMoment_ne_of_ne hf hE₀_im hF₀_im hEF_ne
  have hne_Ff_El : firstMoment f F₀ ≠ lastMoment f E₀ :=
    firstMoment_ne_lastMoment_of_ne hf hF₀_im hE₀_im hEF_ne.symm
  have hne_Ef_Fl : firstMoment f E₀ ≠ lastMoment f F₀ :=
    firstMoment_ne_lastMoment_of_ne hf hE₀_im hF₀_im hEF_ne
  rcases lt_or_gt_of_ne hne_Ef_Ff with hlt | hgt
  · refine ⟨E₀, hE₀_front, F₀, hF₀_front, hEF_sum, hlt, ?_⟩
    exact lt_of_le_of_ne (hFf_le_t.trans ht_in_E.2) hne_Ff_El
  · refine ⟨F₀, hF₀_front, E₀, hE₀_front, hFE_sum, hgt, ?_⟩
    exact lt_of_le_of_ne (ht_in_E.1.trans ht_le_Fl) hne_Ef_Fl

end Papers.arxiv_2103_02478
