module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Order.Lattice.Nat

/-!
# Planar Geometric Graphs, Direct Isometries, Segment Crossing, and Planarity

This module formalizes the core planar geometric graph foundations from Section 1.1 of Cranston,
Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`) on
the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

- **Geometric graphs**: `GeometricGraph`, `GeometricGraph.edgeCount`, `GeometricGraph.complete`,
  and `GeometricGraph.edgeCount_complete`.
- **Direct isometries and planar congruence**: `IsDirectIsometry` (orientation-preserving rigid
  motions `SE(2)`), preservation of general position, segments, and convex hulls, and
  `GeometricGraph.Congruent`.
- **Segment crossing and planarity**: `SegmentsCross`, separating-line and cross-product
  non-crossing criteria, exact characterization `segmentsCross_iff_planarCross_neg`,
  `GeometricGraph.IsPlane`, and equivalence with closed-segment disjointness for vertex-disjoint
  edges.

## Main declarations

- `Papers.arxiv_2111_03933.GeometricGraph`,
  `Papers.arxiv_2111_03933.GeometricGraph.edgeCount`,
  `Papers.arxiv_2111_03933.GeometricGraph.complete`,
  `Papers.arxiv_2111_03933.GeometricGraph.edgeCount_complete`.
- `Papers.arxiv_2111_03933.IsDirectIsometry`,
  `Papers.arxiv_2111_03933.GeometricGraph.Congruent`.
- `Papers.arxiv_2111_03933.SegmentsCross`,
  `Papers.arxiv_2111_03933.not_segmentsCross_of_separating_line`,
  `Papers.arxiv_2111_03933.not_segmentsCross_of_opposite_sides_line`,
  `Papers.arxiv_2111_03933.segmentsCross_iff_planarCross_neg`,
  `Papers.arxiv_2111_03933.segment_inter_segment_eq_singleton_of_affineIndependent`,
  `Papers.arxiv_2111_03933.GeometricGraph.IsPlane`,
  `Papers.arxiv_2111_03933.GeometricGraph.isPlane_iff_disjoint_segment`.

## Source correspondence

- Section 1.1 (*Geometric Graphs*) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Set
open scoped Real InnerProductSpace

/-! ### Section 1: Geometric Graphs -/

section GeometricGraphDef

/-- A planar geometric graph on `n` vertices: `n` points in general position in the Euclidean
plane `ℝ²` together with a simple graph on `Fin n` whose edges represent line segments between
adjacent vertices. -/
@[ext]
structure GeometricGraph (n : ℕ) where
  /-- Positions of the `n` vertices in the Euclidean plane `ℝ²`. -/
  pos : Fin n → EuclideanSpace ℝ (Fin 2)
  /-- No three vertices are collinear (general position in `ℝ²`). -/
  inGeneralPosition : EuclideanSpace.InGeneralPosition pos
  /-- The underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)

/-- The number of edges of a geometric graph `G`. -/
noncomputable def GeometricGraph.edgeCount {n : ℕ} (G : GeometricGraph n) : ℕ := by
  classical exact G.graph.edgeFinset.card

/-- The vertex placement of a geometric graph is injective. -/
theorem GeometricGraph.pos_injective {n : ℕ} (G : GeometricGraph n) :
    Function.Injective G.pos :=
  G.inGeneralPosition.injective (by decide)

/-- The edge count of `G` coincides with the cardinality of `G.graph.edgeFinset` for any
decidable adjacency instance. -/
theorem GeometricGraph.edgeCount_eq_card_edgeFinset {n : ℕ} (G : GeometricGraph n)
    [DecidableRel G.graph.Adj] :
    G.edgeCount = G.graph.edgeFinset.card := by
  classical
  simp only [GeometricGraph.edgeCount]
  congr 1
  ext e
  simp

/-- The complete geometric graph on `n` points in general position in `ℝ²`. -/
def GeometricGraph.complete {n : ℕ} (pos : Fin n → EuclideanSpace ℝ (Fin 2))
    (hgp : EuclideanSpace.InGeneralPosition pos) : GeometricGraph n where
  pos := pos
  inGeneralPosition := hgp
  graph := ⊤

@[simp]
theorem GeometricGraph.complete_pos {n : ℕ} (pos : Fin n → EuclideanSpace ℝ (Fin 2))
    (hgp : EuclideanSpace.InGeneralPosition pos) :
    (GeometricGraph.complete pos hgp).pos = pos :=
  rfl

@[simp]
theorem GeometricGraph.complete_graph {n : ℕ} (pos : Fin n → EuclideanSpace ℝ (Fin 2))
    (hgp : EuclideanSpace.InGeneralPosition pos) :
    (GeometricGraph.complete pos hgp).graph = ⊤ :=
  rfl

/-- Any geometric graph whose underlying simple graph is complete has `n.choose 2` edges. -/
theorem GeometricGraph.edgeCount_eq_choose_two_of_graph_eq_top {n : ℕ}
    {G : GeometricGraph n} (htop : G.graph = ⊤) :
    G.edgeCount = n.choose 2 := by
  classical
  have hcard : G.graph.edgeFinset.card = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    congr 1
    ext e
    simp [htop]
  rw [G.edgeCount_eq_card_edgeFinset, hcard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- The complete geometric graph on `n` points has `n.choose 2` edges. -/
theorem GeometricGraph.edgeCount_complete {n : ℕ} (pos : Fin n → EuclideanSpace ℝ (Fin 2))
    (hgp : EuclideanSpace.InGeneralPosition pos) :
    (GeometricGraph.complete pos hgp).edgeCount = n.choose 2 :=
  GeometricGraph.edgeCount_eq_choose_two_of_graph_eq_top rfl

end GeometricGraphDef

/-! ### Section 2: Direct Isometries of the Euclidean Plane -/

section DirectIsometry

/-- A map `T : ℝ² → ℝ²` is a *direct isometry* (element of `SE(2)`) if it is a rotation followed
by a translation: `T x = planarRot θ x + b`. -/
def IsDirectIsometry (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (θ : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
    ∀ x, T x = EuclideanGeometry.planarRot θ x + b

private noncomputable def directIsometryAffineEquiv (θ : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanGeometry.planarRot θ).toLinearEquiv.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) b)

private lemma directIsometryAffineEquiv_apply (θ : ℝ) (b x : EuclideanSpace ℝ (Fin 2)) :
    directIsometryAffineEquiv θ b x = EuclideanGeometry.planarRot θ x + b := by
  simp [directIsometryAffineEquiv, vadd_eq_add, add_comm]

/-- The identity map on `ℝ²` is a direct isometry. -/
theorem isDirectIsometry_id : IsDirectIsometry id :=
  ⟨0, 0, fun x ↦ by simp⟩

/-- The composition of two direct isometries is a direct isometry. -/
theorem IsDirectIsometry.comp {T₁ T₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h₁ : IsDirectIsometry T₁) (h₂ : IsDirectIsometry T₂) :
    IsDirectIsometry (T₁ ∘ T₂) := by
  rcases h₁ with ⟨θ₁, b₁, hT₁⟩
  rcases h₂ with ⟨θ₂, b₂, hT₂⟩
  refine ⟨θ₁ + θ₂, EuclideanGeometry.planarRot θ₁ b₂ + b₁, fun x ↦ ?_⟩
  simp only [Function.comp_apply, hT₁, hT₂, map_add, EuclideanGeometry.planarRot_add, add_assoc]

/-- Every direct isometry has a two-sided inverse that is also a direct isometry. -/
theorem IsDirectIsometry.exists_inv {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) :
    ∃ S, IsDirectIsometry S ∧ (∀ x, S (T x) = x) ∧ (∀ x, T (S x) = x) := by
  rcases hT with ⟨θ, b, hT⟩
  refine ⟨fun y ↦ EuclideanGeometry.planarRot (-θ) y + (-EuclideanGeometry.planarRot (-θ) b),
    ⟨-θ, -EuclideanGeometry.planarRot (-θ) b, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro x
    rw [hT]
    dsimp only
    rw [map_add, ← EuclideanGeometry.planarRot_add, neg_add_cancel,
      EuclideanGeometry.planarRot_zero]
    simp
  · intro y
    rw [hT]
    dsimp only
    rw [map_add, map_neg, ← EuclideanGeometry.planarRot_add, ← EuclideanGeometry.planarRot_add,
      add_neg_cancel, EuclideanGeometry.planarRot_zero]
    simp

/-- Every direct isometry of `ℝ²` is injective. -/
theorem IsDirectIsometry.injective {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) :
    Function.Injective T := by
  obtain ⟨S, _, hST, _⟩ := hT.exists_inv
  exact Function.LeftInverse.injective hST

/-- Direct isometries preserve the signed planar cross product of difference vectors. -/
theorem IsDirectIsometry.planarCross_sub {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) (a b c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (T b - T a) (T c - T a) =
      EuclideanGeometry.planarCross (b - a) (c - a) := by
  rcases hT with ⟨θ, d, hT⟩
  have hsub : ∀ p q, T p - T q = EuclideanGeometry.planarRot θ (p - q) := fun p q ↦ by
    rw [hT p, hT q, add_sub_add_right_eq_sub, map_sub]
  rw [hsub b a, hsub c a, EuclideanGeometry.planarCross_planarRot]

/-- Direct isometries preserve general position of planar point families. -/
theorem IsDirectIsometry.inGeneralPosition {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)} {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) (hp : EuclideanSpace.InGeneralPosition p) :
    EuclideanSpace.InGeneralPosition (T ∘ p) := by
  rcases hT with ⟨θ, b, hT⟩
  intro s hs
  let f := directIsometryAffineEquiv θ b
  have hcomp : (fun i : s ↦ (T ∘ p) i.1) = f ∘ (fun i : s ↦ p i.1) := by
    ext i j
    simp [f, directIsometryAffineEquiv_apply, hT]
  rw [hcomp]
  exact f.affineIndependent_iff.mpr (hp s hs)

/-- Direct isometries map open segments to open segments. -/
theorem IsDirectIsometry.image_openSegment
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) (a b : EuclideanSpace ℝ (Fin 2)) :
    T '' openSegment ℝ a b = openSegment ℝ (T a) (T b) := by
  rcases hT with ⟨θ, d, hT⟩
  ext z
  constructor
  · rintro ⟨w, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, rfl⟩
    refine ⟨t₁, t₂, ht₁, ht₂, hsum, ?_⟩
    have h1 : (1 : ℝ) = t₁ + t₂ := hsum.symm
    simp only [hT, map_add, map_smul]
    calc
      t₁ • (EuclideanGeometry.planarRot θ a + d) + t₂ • (EuclideanGeometry.planarRot θ b + d)
          = t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b +
              (t₁ + t₂) • d := by module
      _ = t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b + d := by
          rw [← h1, one_smul]
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    refine ⟨t₁ • a + t₂ • b, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, ?_⟩
    have h1 : (1 : ℝ) = t₁ + t₂ := hsum.symm
    simp only [hT, map_add, map_smul]
    calc
      t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b + d
          = t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b +
              (t₁ + t₂) • d := by rw [← h1, one_smul]
      _ = t₁ • (EuclideanGeometry.planarRot θ a + d) +
            t₂ • (EuclideanGeometry.planarRot θ b + d) := by module

/-- Direct isometries map closed segments to closed segments. -/
theorem IsDirectIsometry.image_segment
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) (a b : EuclideanSpace ℝ (Fin 2)) :
    T '' segment ℝ a b = segment ℝ (T a) (T b) := by
  rcases hT with ⟨θ, d, hT⟩
  ext z
  constructor
  · rintro ⟨w, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, rfl⟩
    refine ⟨t₁, t₂, ht₁, ht₂, hsum, ?_⟩
    have h1 : (1 : ℝ) = t₁ + t₂ := hsum.symm
    simp only [hT, map_add, map_smul]
    calc
      t₁ • (EuclideanGeometry.planarRot θ a + d) + t₂ • (EuclideanGeometry.planarRot θ b + d)
          = t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b +
              (t₁ + t₂) • d := by module
      _ = t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b + d := by
          rw [← h1, one_smul]
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    refine ⟨t₁ • a + t₂ • b, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, ?_⟩
    have h1 : (1 : ℝ) = t₁ + t₂ := hsum.symm
    simp only [hT, map_add, map_smul]
    calc
      t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b + d
          = t₁ • EuclideanGeometry.planarRot θ a + t₂ • EuclideanGeometry.planarRot θ b +
              (t₁ + t₂) • d := by rw [← h1, one_smul]
      _ = t₁ • (EuclideanGeometry.planarRot θ a + d) +
            t₂ • (EuclideanGeometry.planarRot θ b + d) := by module

/-- Direct isometries commute with taking the convex hull. -/
theorem IsDirectIsometry.image_convexHull
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    T '' convexHull ℝ s = convexHull ℝ (T '' s) := by
  rcases hT with ⟨θ, d, hT⟩
  let f := directIsometryAffineEquiv θ d
  have hTf : T = f := funext fun x ↦ by rw [hT, directIsometryAffineEquiv_apply]
  rw [hTf]
  exact f.toAffineMap.image_convexHull s

end DirectIsometry

/-! ### Section 3: Congruence of Geometric Graphs -/

section Congruence

/-- Two geometric graphs are *congruent* if one can be transformed into the other by a vertex
bijection and a direct isometry of `ℝ²` (a rotation and/or translation) preserving adjacency. -/
def GeometricGraph.Congruent {m n : ℕ} (G₁ : GeometricGraph m) (G₂ : GeometricGraph n) : Prop :=
  ∃ (e : Fin m ≃ Fin n) (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
    IsDirectIsometry T ∧
    (∀ i, G₂.pos (e i) = T (G₁.pos i)) ∧
    (∀ i j, G₁.graph.Adj i j ↔ G₂.graph.Adj (e i) (e j))

/-- Congruence of geometric graphs is reflexive. -/
theorem GeometricGraph.Congruent.refl {n : ℕ} (G : GeometricGraph n) : G.Congruent G :=
  ⟨Equiv.refl (Fin n), id, isDirectIsometry_id, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

/-- Congruence of geometric graphs is symmetric. -/
theorem GeometricGraph.Congruent.symm {m n : ℕ} {G₁ : GeometricGraph m} {G₂ : GeometricGraph n}
    (h : G₁.Congruent G₂) : G₂.Congruent G₁ := by
  rcases h with ⟨e, T, hT, hpos, hadj⟩
  obtain ⟨S, hS, hST, _⟩ := hT.exists_inv
  refine ⟨e.symm, S, hS, ?_, ?_⟩
  · intro i
    have h1 := hpos (e.symm i)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, hST]
  · intro i j
    simpa [Equiv.apply_symm_apply] using (hadj (e.symm i) (e.symm j)).symm

/-- Congruence of geometric graphs is transitive. -/
theorem GeometricGraph.Congruent.trans {l m n : ℕ}
    {G₁ : GeometricGraph l} {G₂ : GeometricGraph m} {G₃ : GeometricGraph n}
    (h₁₂ : G₁.Congruent G₂) (h₂₃ : G₂.Congruent G₃) : G₁.Congruent G₃ := by
  rcases h₁₂ with ⟨e₁, T₁, hT₁, hpos₁, hadj₁⟩
  rcases h₂₃ with ⟨e₂, T₂, hT₂, hpos₂, hadj₂⟩
  refine ⟨e₁.trans e₂, T₂ ∘ T₁, hT₂.comp hT₁, ?_, ?_⟩
  · intro i
    simp [hpos₂, hpos₁]
  · intro i j
    exact (hadj₁ i j).trans (hadj₂ (e₁ i) (e₁ j))

/-- Congruent geometric graphs have the same number of vertices. -/
theorem GeometricGraph.Congruent.card_eq {m n : ℕ} {G₁ : GeometricGraph m} {G₂ : GeometricGraph n}
    (h : G₁.Congruent G₂) : m = n := by
  rcases h with ⟨e, _⟩
  simpa using Fintype.card_congr e

/-- Congruent geometric graphs have isomorphic underlying simple graphs. -/
theorem GeometricGraph.Congruent.nonempty_iso {m n : ℕ}
    {G₁ : GeometricGraph m} {G₂ : GeometricGraph n}
    (h : G₁.Congruent G₂) : Nonempty (G₁.graph ≃g G₂.graph) := by
  rcases h with ⟨e, _, _, _, hadj⟩
  exact ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ (hadj a b).symm }⟩

private lemma card_edgeFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (iso : G₁ ≃g G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  refine Finset.card_bij (fun e _ ↦ Sym2.map iso e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    rcases e with ⟨u, v⟩
    exact iso.map_rel_iff.mpr he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective iso.injective h
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine ⟨Sym2.map iso.symm e, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      rcases e with ⟨u, v⟩
      exact iso.symm.map_rel_iff.mpr he
    · rcases e with ⟨u, v⟩
      simp

/-- Congruent geometric graphs have the same number of edges. -/
theorem GeometricGraph.Congruent.edgeCount_eq {m n : ℕ}
    {G₁ : GeometricGraph m} {G₂ : GeometricGraph n}
    (h : G₁.Congruent G₂) : G₁.edgeCount = G₂.edgeCount := by
  classical
  obtain ⟨iso⟩ := h.nonempty_iso
  rw [G₁.edgeCount_eq_card_edgeFinset, G₂.edgeCount_eq_card_edgeFinset]
  exact card_edgeFinset_eq_of_iso iso

end Congruence

/-! ### Section 4: Segment Crossing and Planarity -/

section SegmentCrossing

/-- Two line segments in `ℝ²` *cross* if their open segments intersect. -/
def SegmentsCross (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty

theorem SegmentsCross_def (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCross a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty :=
  Iff.rfl

/-- Segment crossing is symmetric in the endpoints of the first segment. -/
theorem segmentsCross_comm_left (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCross a b c d ↔ SegmentsCross b a c d := by
  simp only [SegmentsCross, openSegment_symm]

/-- Segment crossing is symmetric in the endpoints of the second segment. -/
theorem segmentsCross_comm_right (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCross a b c d ↔ SegmentsCross a b d c := by
  simp only [SegmentsCross, openSegment_symm]

/-- Segment crossing is symmetric between the two segments. -/
theorem segmentsCross_symm (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCross a b c d ↔ SegmentsCross c d a b := by
  simp only [SegmentsCross, Set.inter_comm]

/-- Direct isometries preserve segment crossing. -/
theorem IsDirectIsometry.segmentsCross_iff
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCross (T a) (T b) (T c) (T d) ↔ SegmentsCross a b c d := by
  simp only [SegmentsCross, ← hT.image_openSegment, ← Set.image_inter hT.injective,
    Set.image_nonempty]

/-- If a line `⟪u, ·⟫ = c` separates `{a, b}` weakly on one side from `{x, y}` weakly on the
other side, with at least one of the four endpoints strictly off the line, then the open segments
`ab` and `xy` do not cross. -/
theorem not_segmentsCross_of_separating_line {u a b x y : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (ha : inner ℝ u a ≤ c) (hb : inner ℝ u b ≤ c)
    (hx : c ≤ inner ℝ u x) (hy : c ≤ inner ℝ u y)
    (hstrict : inner ℝ u a < c ∨ inner ℝ u b < c ∨ c < inner ℝ u x ∨ c < inner ℝ u y) :
    ¬ SegmentsCross a b x y := by
  rintro ⟨p, hp₁, hp₂⟩
  rcases hp₁ with ⟨t₁, t₂, ht₁, ht₂, htsum, rfl⟩
  rcases hp₂ with ⟨s₁, s₂, hs₁, hs₂, hssum, hp_eq⟩
  have h1 : inner ℝ u (t₁ • a + t₂ • b) = t₁ * inner ℝ u a + t₂ * inner ℝ u b := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h2 : inner ℝ u (s₁ • x + s₂ • y) = s₁ * inner ℝ u x + s₂ * inner ℝ u y := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have heq : t₁ * inner ℝ u a + t₂ * inner ℝ u b = s₁ * inner ℝ u x + s₂ * inner ℝ u y := by
    rw [← h1, ← h2, hp_eq]
  have hle₁ : t₁ * inner ℝ u a + t₂ * inner ℝ u b ≤ c := by
    calc t₁ * inner ℝ u a + t₂ * inner ℝ u b
        ≤ t₁ * c + t₂ * c :=
          add_le_add (mul_le_mul_of_nonneg_left ha ht₁.le) (mul_le_mul_of_nonneg_left hb ht₂.le)
      _ = (t₁ + t₂) * c := by ring
      _ = c := by rw [htsum, one_mul]
  have hge₂ : c ≤ s₁ * inner ℝ u x + s₂ * inner ℝ u y := by
    calc c = (s₁ + s₂) * c := by rw [hssum, one_mul]
      _ = s₁ * c + s₂ * c := by ring
      _ ≤ s₁ * inner ℝ u x + s₂ * inner ℝ u y :=
          add_le_add (mul_le_mul_of_nonneg_left hx hs₁.le) (mul_le_mul_of_nonneg_left hy hs₂.le)
  rcases hstrict with ha' | hb' | hx' | hy'
  · have hlt₁ : t₁ * inner ℝ u a + t₂ * inner ℝ u b < c := by
      calc t₁ * inner ℝ u a + t₂ * inner ℝ u b
          < t₁ * c + t₂ * c :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha' ht₁)
              (mul_le_mul_of_nonneg_left hb ht₂.le)
        _ = (t₁ + t₂) * c := by ring
        _ = c := by rw [htsum, one_mul]
    linarith
  · have hlt₁ : t₁ * inner ℝ u a + t₂ * inner ℝ u b < c := by
      calc t₁ * inner ℝ u a + t₂ * inner ℝ u b
          < t₁ * c + t₂ * c :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha ht₁.le)
              (mul_lt_mul_of_pos_left hb' ht₂)
        _ = (t₁ + t₂) * c := by ring
        _ = c := by rw [htsum, one_mul]
    linarith
  · have hlt₂ : c < s₁ * inner ℝ u x + s₂ * inner ℝ u y := by
      calc c = (s₁ + s₂) * c := by rw [hssum, one_mul]
        _ = s₁ * c + s₂ * c := by ring
        _ < s₁ * inner ℝ u x + s₂ * inner ℝ u y :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' hs₁)
              (mul_le_mul_of_nonneg_left hy hs₂.le)
    linarith
  · have hlt₂ : c < s₁ * inner ℝ u x + s₂ * inner ℝ u y := by
      calc c = (s₁ + s₂) * c := by rw [hssum, one_mul]
        _ = s₁ * c + s₂ * c := by ring
        _ < s₁ * inner ℝ u x + s₂ * inner ℝ u y :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx hs₁.le)
              (mul_lt_mul_of_pos_left hy' hs₂)
    linarith

/-- If `c` and `d` lie strictly on opposite sides of the line through `a` and `b`, then neither
the pair of segments `(ac, bd)` nor `(ad, bc)` crosses. -/
theorem not_segmentsCross_of_opposite_sides_line {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < EuclideanGeometry.planarCross (b - a) (c - a))
    (hd : EuclideanGeometry.planarCross (b - a) (d - a) < 0) :
    ¬ SegmentsCross a c b d ∧ ¬ SegmentsCross a d b c := by
  let u := EuclideanGeometry.rot90 (b - a)
  let c₀ := inner ℝ u a
  have hval : ∀ p, inner ℝ u p - c₀ = EuclideanGeometry.planarCross (b - a) (p - a) := fun p ↦ by
    dsimp [u, c₀]
    rw [← inner_sub_right, EuclideanGeometry.planarCross_eq_inner_rot90]
  have ha_eq : inner ℝ u a = c₀ := rfl
  have hb_eq : inner ℝ u b = c₀ := by
    have := hval b
    rw [EuclideanGeometry.planarCross_self] at this
    linarith
  have hc_gt : c₀ < inner ℝ u c := by linarith [hval c]
  have hd_lt : inner ℝ u d < c₀ := by linarith [hval d]
  refine ⟨?_, ?_⟩
  · rw [segmentsCross_symm]
    exact not_segmentsCross_of_separating_line (c := c₀) hb_eq.le hd_lt.le ha_eq.le hc_gt.le
      (Or.inr (Or.inl hd_lt))
  · exact not_segmentsCross_of_separating_line (c := c₀) ha_eq.le hd_lt.le hb_eq.ge hc_gt.le
      (Or.inr (Or.inl hd_lt))

/-- For any point family in general position in `ℝ²`, any three distinct points have nonzero
signed planar cross product. -/
theorem planarCross_ne_zero_of_inGeneralPosition {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)} (hgp : EuclideanSpace.InGeneralPosition p)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    EuclideanGeometry.planarCross (p j - p i) (p k - p i) ≠ 0 := by
  rw [EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent]
  let f : Fin 3 → ι := ![i, j, k]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f, hij, hik, hjk, hij.symm, hik.symm, hjk.symm] at hab ⊢
  have hcomp : ![p i, p j, p k] = p ∘ f := by
    ext a
    fin_cases a <;> rfl
  rw [hcomp]
  exact (hgp.comp_injective hf).affineIndependent_of_card_le (by simp)

/-- Four planar points are in general position if every triple among them is affinely
independent. -/
theorem inGeneralPosition_fin_four_of_affineIndependent {a b c d : EuclideanSpace ℝ (Fin 2)}
    (habc : AffineIndependent ℝ ![a, b, c]) (habd : AffineIndependent ℝ ![a, b, d])
    (hacd : AffineIndependent ℝ ![a, c, d]) (hbcd : AffineIndependent ℝ ![b, c, d]) :
    EuclideanSpace.InGeneralPosition ![a, b, c, d] := by
  intro s hs
  have hsub : ∃ (f : Fin 3 → Fin 4),
      (∀ x ∈ s, x ∈ Set.range f) ∧ AffineIndependent ℝ (![a, b, c, d] ∘ f) := by
    by_cases h0 : (0 : Fin 4) ∈ s
    · by_cases h1 : (1 : Fin 4) ∈ s
      · by_cases h2 : (2 : Fin 4) ∈ s
        · have hcomp : (![a, b, c, d] ∘ ![0, 1, 2]) = ![a, b, c] := by
            ext i; fin_cases i <;> rfl
          refine ⟨![0, 1, 2], fun x hx ↦ ?_, by rwa [hcomp]⟩
          fin_cases x
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exfalso
            have hcard : ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ s := by
              intro y _
              fin_cases y <;> assumption
            have := Finset.card_le_card hcard
            norm_num at this
            omega
        · have hcomp : (![a, b, c, d] ∘ ![0, 1, 3]) = ![a, b, d] := by
            ext i; fin_cases i <;> rfl
          refine ⟨![0, 1, 3], fun x hx ↦ ?_, by rwa [hcomp]⟩
          fin_cases x
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact absurd hx h2
          · exact ⟨2, rfl⟩
      · have hcomp : (![a, b, c, d] ∘ ![0, 2, 3]) = ![a, c, d] := by
          ext i; fin_cases i <;> rfl
        refine ⟨![0, 2, 3], fun x hx ↦ ?_, by rwa [hcomp]⟩
        fin_cases x
        · exact ⟨0, rfl⟩
        · exact absurd hx h1
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · have hcomp : (![a, b, c, d] ∘ ![1, 2, 3]) = ![b, c, d] := by
        ext i; fin_cases i <;> rfl
      refine ⟨![1, 2, 3], fun x hx ↦ ?_, by rwa [hcomp]⟩
      fin_cases x
      · exact absurd hx h0
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rcases hsub with ⟨f, hrange, haff⟩
  choose g hg using fun x : s ↦ hrange x.1 x.2
  have hginj : Function.Injective g := by
    intro x y hxy
    have hx := hg x
    have hy := hg y
    rw [hxy] at hx
    exact Subtype.ext (hx.symm.trans hy)
  have hcomp : (fun x : s ↦ (![a, b, c, d] : Fin 4 → EuclideanSpace ℝ (Fin 2)) x.1) =
      (![a, b, c, d] ∘ f) ∘ g := by
    ext x j
    simp [Function.comp_apply, hg x]
  rw [hcomp]
  exact haff.comp_embedding ⟨g, hginj⟩

private lemma eq_zero_of_planarCross_eq_zero {v w z : EuclideanSpace ℝ (Fin 2)}
    (hvw : EuclideanGeometry.planarCross v w ≠ 0)
    (hvz : EuclideanGeometry.planarCross v z = 0)
    (hwz : EuclideanGeometry.planarCross w z = 0) :
    z = 0 := by
  rw [EuclideanGeometry.planarCross_def] at hvw hvz hwz
  have h0 : (v 0 * w 1 - v 1 * w 0) * z 0 = 0 := by
    linear_combination w 0 * hvz - v 0 * hwz
  have h1 : (v 0 * w 1 - v 1 * w 0) * z 1 = 0 := by
    linear_combination w 1 * hvz - v 1 * hwz
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_left hvw
  · exact (mul_eq_zero.mp h1).resolve_left hvw

/-- Sufficient cross-product sign condition for two open planar segments to cross. -/
theorem segmentsCross_of_planarCross_neg {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : EuclideanGeometry.planarCross (b - a) (c - a) *
      EuclideanGeometry.planarCross (b - a) (d - a) < 0)
    (hcd : EuclideanGeometry.planarCross (d - c) (a - c) *
      EuclideanGeometry.planarCross (d - c) (b - c) < 0) :
    SegmentsCross a b c d := by
  set α₁ := EuclideanGeometry.planarCross (b - a) (c - a)
  set α₂ := EuclideanGeometry.planarCross (b - a) (d - a)
  set β₁ := EuclideanGeometry.planarCross (d - c) (a - c)
  set β₂ := EuclideanGeometry.planarCross (d - c) (b - c)
  set D := EuclideanGeometry.planarCross (b - a) (d - c)
  have hD_α : D = α₂ - α₁ := by
    dsimp [D, α₁, α₂]
    rw [show d - c = (d - a) - (c - a) by abel, EuclideanGeometry.planarCross_sub_right]
  have hD_β : D = β₁ - β₂ := by
    dsimp [D, β₁, β₂]
    rw [EuclideanGeometry.planarCross_antisymm (b - a) (d - c),
      show b - a = (b - c) - (a - c) by abel, EuclideanGeometry.planarCross_sub_right]
    ring
  have hα_ne : α₁ - α₂ ≠ 0 := by
    intro h
    have heq : α₁ = α₂ := sub_eq_zero.mp h
    rw [heq] at hab
    nlinarith [sq_nonneg α₂]
  have hD_ne : D ≠ 0 := by
    rw [hD_α]
    intro h
    exact hα_ne (by linarith)
  set s := -α₁ / D
  set t := β₁ / D
  have hs_pos : 0 < s := by
    have hnum : 0 < (-α₁) * D := by rw [hD_α]; nlinarith [sq_nonneg α₁]
    rcases lt_or_gt_of_ne hD_ne with hDn | hDp
    · exact div_pos_of_neg_of_neg (by nlinarith) hDn
    · exact div_pos (by nlinarith) hDp
  have hs_lt : s < 1 := by
    have h1s : (1 : ℝ) - s = α₂ / D := by dsimp [s]; field_simp [hD_ne]; linarith
    have hnum : 0 < α₂ * D := by rw [hD_α]; nlinarith [sq_nonneg α₂]
    have hpos : 0 < α₂ / D := by
      rcases lt_or_gt_of_ne hD_ne with hDn | hDp
      · exact div_pos_of_neg_of_neg (by nlinarith) hDn
      · exact div_pos (by nlinarith) hDp
    linarith
  have ht_pos : 0 < t := by
    have hnum : 0 < β₁ * D := by rw [hD_β]; nlinarith [sq_nonneg β₁]
    rcases lt_or_gt_of_ne hD_ne with hDn | hDp
    · exact div_pos_of_neg_of_neg (by nlinarith) hDn
    · exact div_pos (by nlinarith) hDp
  have ht_lt : t < 1 := by
    have h1t : 1 - t = -β₂ / D := by dsimp [t]; field_simp [hD_ne]; linarith
    have hnum : 0 < (-β₂) * D := by rw [hD_β]; nlinarith [sq_nonneg β₂]
    have hpos : 0 < -β₂ / D := by
      rcases lt_or_gt_of_ne hD_ne with hDn | hDp
      · exact div_pos_of_neg_of_neg (by nlinarith) hDn
      · exact div_pos (by nlinarith) hDp
    linarith
  have hp_eq : (1 - t) • a + t • b = (1 - s) • c + s • d := by
    have hdiff : ((1 - t) • a + t • b) - ((1 - s) • c + s • d) =
        (a - c) + t • (b - a) - s • (d - c) := by module
    apply sub_eq_zero.mp
    rw [hdiff]
    apply eq_zero_of_planarCross_eq_zero hD_ne
    · rw [EuclideanGeometry.planarCross_sub_right, EuclideanGeometry.planarCross_add_right,
        EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
        EuclideanGeometry.planarCross_smul_right,
        show a - c = -(c - a) by abel, show EuclideanGeometry.planarCross (b - a) (-(c - a)) =
          -α₁ by rw [← neg_one_smul ℝ (c - a), EuclideanGeometry.planarCross_smul_right]; ring]
      change -α₁ + t * 0 - s * D = 0
      dsimp [s]
      field_simp [hD_ne]
      ring
    · rw [EuclideanGeometry.planarCross_sub_right, EuclideanGeometry.planarCross_add_right,
        EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self,
        EuclideanGeometry.planarCross_antisymm (d - c) (b - a)]
      change β₁ + t * (-D) - s * 0 = 0
      dsimp [t]
      field_simp [hD_ne]
      ring
  refine ⟨(1 - t) • a + t • b, ?_, ?_⟩
  · exact ⟨1 - t, t, by linarith, ht_pos, by ring, rfl⟩
  · exact ⟨1 - s, s, by linarith, hs_pos, by ring, hp_eq.symm⟩

/-- Exact characterization of segment crossing for four planar points in general position in terms
of signed cross-product sign changes. -/
theorem segmentsCross_iff_planarCross_neg {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hgp : EuclideanSpace.InGeneralPosition ![a, b, c, d]) :
    SegmentsCross a b c d ↔
      EuclideanGeometry.planarCross (b - a) (c - a) *
        EuclideanGeometry.planarCross (b - a) (d - a) < 0 ∧
      EuclideanGeometry.planarCross (d - c) (a - c) *
        EuclideanGeometry.planarCross (d - c) (b - c) < 0 := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ segmentsCross_of_planarCross_neg h1 h2⟩
  rintro ⟨p, ⟨t₁, t₂, ht₁, ht₂, htsum, rfl⟩, ⟨s₁, s₂, hs₁, hs₂, hssum, hp_eq⟩⟩
  have hα₂_ne : EuclideanGeometry.planarCross (b - a) (d - a) ≠ 0 :=
    planarCross_ne_zero_of_inGeneralPosition hgp (i := (0 : Fin 4)) (j := 1) (k := 3)
      (by decide) (by decide) (by decide)
  have hβ₂_ne : EuclideanGeometry.planarCross (d - c) (b - c) ≠ 0 :=
    planarCross_ne_zero_of_inGeneralPosition hgp (i := (2 : Fin 4)) (j := 3) (k := 1)
      (by decide) (by decide) (by decide)
  have hrel₁ : s₁ * EuclideanGeometry.planarCross (b - a) (c - a) +
      s₂ * EuclideanGeometry.planarCross (b - a) (d - a) = 0 := by
    have hp1 : (t₁ • a + t₂ • b) - a = t₂ • (b - a) := by
      have : t₁ = 1 - t₂ := by linarith
      rw [this]; module
    have hp2 : (s₁ • c + s₂ • d) - a = s₁ • (c - a) + s₂ • (d - a) := by
      have : (1 : ℝ) = s₁ + s₂ := hssum.symm
      calc (s₁ • c + s₂ • d) - a
          = (s₁ • c + s₂ • d) - (s₁ + s₂) • a := by rw [← this, one_smul]
        _ = s₁ • (c - a) + s₂ • (d - a) := by module
    have hcr := congr_arg (fun z ↦ EuclideanGeometry.planarCross (b - a) (z - a)) hp_eq
    beta_reduce at hcr
    rw [hp1, hp2, EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero, EuclideanGeometry.planarCross_add_right,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_right] at hcr
    exact hcr
  have hrel₂ : t₁ * EuclideanGeometry.planarCross (d - c) (a - c) +
      t₂ * EuclideanGeometry.planarCross (d - c) (b - c) = 0 := by
    have hp1 : (t₁ • a + t₂ • b) - c = t₁ • (a - c) + t₂ • (b - c) := by
      have : (1 : ℝ) = t₁ + t₂ := htsum.symm
      calc (t₁ • a + t₂ • b) - c
          = (t₁ • a + t₂ • b) - (t₁ + t₂) • c := by rw [← this, one_smul]
        _ = t₁ • (a - c) + t₂ • (b - c) := by module
    have hp2 : (s₁ • c + s₂ • d) - c = s₂ • (d - c) := by
      have : s₁ = 1 - s₂ := by linarith
      rw [this]; module
    have hcr := congr_arg (fun z ↦ EuclideanGeometry.planarCross (d - c) (z - c)) hp_eq
    beta_reduce at hcr
    rw [hp1, hp2, EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero, EuclideanGeometry.planarCross_add_right,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_right] at hcr
    exact hcr.symm
  constructor
  · have hmul : s₁ * (EuclideanGeometry.planarCross (b - a) (c - a) *
        EuclideanGeometry.planarCross (b - a) (d - a)) =
        -(s₂ * EuclideanGeometry.planarCross (b - a) (d - a) ^ 2) := by
      linear_combination hrel₁ * EuclideanGeometry.planarCross (b - a) (d - a)
    have hsq : 0 < EuclideanGeometry.planarCross (b - a) (d - a) ^ 2 := sq_pos_of_ne_zero hα₂_ne
    nlinarith
  · have hmul : t₁ * (EuclideanGeometry.planarCross (d - c) (a - c) *
        EuclideanGeometry.planarCross (d - c) (b - c)) =
        -(t₂ * EuclideanGeometry.planarCross (d - c) (b - c) ^ 2) := by
      linear_combination hrel₂ * EuclideanGeometry.planarCross (d - c) (b - c)
    have hsq : 0 < EuclideanGeometry.planarCross (d - c) (b - c) ^ 2 := sq_pos_of_ne_zero hβ₂_ne
    nlinarith

/-- Two closed segments sharing an endpoint `a` with three affinely independent endpoints
`a, b, c` intersect only at `a`. -/
theorem segment_inter_segment_eq_singleton_of_affineIndependent
    {a b c : EuclideanSpace ℝ (Fin 2)} (haff : AffineIndependent ℝ ![a, b, c]) :
    segment ℝ a b ∩ segment ℝ a c = {a} := by
  have hcr : EuclideanGeometry.planarCross (b - a) (c - a) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent a b c).mpr haff
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t₁, t₂, ht₁, ht₂, htsum, rfl⟩, ⟨s₁, s₂, hs₁, hs₂, hssum, hp_eq⟩⟩
    have h1 : (t₁ • a + t₂ • b) - a = t₂ • (b - a) := by
      have : t₁ = 1 - t₂ := by linarith
      rw [this]; module
    have h2 : (s₁ • a + s₂ • c) - a = s₂ • (c - a) := by
      have : s₁ = 1 - s₂ := by linarith
      rw [this]; module
    have heq : s₂ • (c - a) = t₂ • (b - a) := by rw [← h2, ← h1, hp_eq]
    have hzero : s₂ * EuclideanGeometry.planarCross (b - a) (c - a) = 0 := by
      have h := congr_arg (EuclideanGeometry.planarCross (b - a)) heq
      rw [EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self, mul_zero] at h
      exact h
    have hs₂0 : s₂ = 0 := (mul_eq_zero.mp hzero).resolve_right hcr
    have hs₁1 : s₁ = 1 := by linarith
    rw [← hp_eq, hs₁1, hs₂0, one_smul, zero_smul, add_zero]
  · rintro rfl
    exact ⟨left_mem_segment ℝ p b, left_mem_segment ℝ p c⟩

/-- Two open segments sharing an endpoint `a` with three affinely independent endpoints `a, b, c`
are disjoint. -/
theorem openSegment_inter_openSegment_eq_empty_of_affineIndependent
    {a b c : EuclideanSpace ℝ (Fin 2)} (haff : AffineIndependent ℝ ![a, b, c]) :
    openSegment ℝ a b ∩ openSegment ℝ a c = ∅ := by
  have hcr : EuclideanGeometry.planarCross (b - a) (c - a) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent a b c).mpr haff
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨hp₁, hp₂⟩
  have hmem : p ∈ segment ℝ a b ∩ segment ℝ a c :=
    ⟨openSegment_subset_segment ℝ a b hp₁, openSegment_subset_segment ℝ a c hp₂⟩
  rw [segment_inter_segment_eq_singleton_of_affineIndependent haff, Set.mem_singleton_iff] at hmem
  rw [hmem] at hp₁
  rcases hp₁ with ⟨t₁, t₂, _, ht₂, htsum, hp_eq⟩
  have hba : t₂ • (b - a) = 0 := by
    have : t₁ = 1 - t₂ := by linarith
    rw [this] at hp_eq
    calc t₂ • (b - a) = ((1 - t₂) • a + t₂ • b) - a := by module
      _ = a - a := by rw [hp_eq]
      _ = 0 := sub_self _
  have hba0 : b - a = 0 := (smul_eq_zero.mp hba).resolve_left ht₂.ne'
  rw [hba0, EuclideanGeometry.planarCross_zero_left] at hcr
  exact hcr rfl

/-- A geometric graph is *plane* if no two distinct edges cross. -/
def GeometricGraph.IsPlane {n : ℕ} (G : GeometricGraph n) : Prop :=
  ∀ ⦃u v x y : Fin n⦄, G.graph.Adj u v → G.graph.Adj x y → s(u, v) ≠ s(x, y) →
    ¬ SegmentsCross (G.pos u) (G.pos v) (G.pos x) (G.pos y)

/-- Congruence preserves planarity of geometric graphs. -/
theorem GeometricGraph.Congruent.isPlane_iff {m n : ℕ}
    {G₁ : GeometricGraph m} {G₂ : GeometricGraph n} (h : G₁.Congruent G₂) :
    G₁.IsPlane ↔ G₂.IsPlane := by
  have hdir : ∀ {a b : ℕ} {H₁ : GeometricGraph a} {H₂ : GeometricGraph b},
      H₁.Congruent H₂ → H₁.IsPlane → H₂.IsPlane := by
    intro a b H₁ H₂ hcong hplane u v x y huv hxy hne hcross
    rcases hcong with ⟨e, T, hT, hpos, hadj⟩
    have huv' : H₁.graph.Adj (e.symm u) (e.symm v) := by
      simpa [Equiv.apply_symm_apply] using (hadj (e.symm u) (e.symm v)).mpr
        (by simpa [Equiv.apply_symm_apply] using huv)
    have hxy' : H₁.graph.Adj (e.symm x) (e.symm y) := by
      simpa [Equiv.apply_symm_apply] using (hadj (e.symm x) (e.symm y)).mpr
        (by simpa [Equiv.apply_symm_apply] using hxy)
    have hne' : s(e.symm u, e.symm v) ≠ s(e.symm x, e.symm y) := by
      intro heq
      apply hne
      have hmap := congr_arg (Sym2.map e) heq
      simpa using hmap
    have hpos' : ∀ z, H₂.pos z = T (H₁.pos (e.symm z)) := fun z ↦ by
      simpa [Equiv.apply_symm_apply] using hpos (e.symm z)
    rw [hpos' u, hpos' v, hpos' x, hpos' y, hT.segmentsCross_iff] at hcross
    exact hplane huv' hxy' hne' hcross
  exact ⟨hdir h, hdir h.symm⟩

private lemma notMem_segment_of_inGeneralPosition {n : ℕ} {G : GeometricGraph n}
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.pos a ∉ segment ℝ (G.pos b) (G.pos c) := by
  rintro ⟨s₁, s₂, _, _, hssum, hp_eq⟩
  have hcr : EuclideanGeometry.planarCross (G.pos c - G.pos b) (G.pos a - G.pos b) ≠ 0 :=
    planarCross_ne_zero_of_inGeneralPosition G.inGeneralPosition hbc hab.symm hac.symm
  have hsub : G.pos a - G.pos b = s₂ • (G.pos c - G.pos b) := by
    have : s₁ = 1 - s₂ := by linarith
    rw [← hp_eq, this]; module
  rw [hsub, EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
    mul_zero] at hcr
  exact hcr rfl

/-- A geometric graph is plane if and only if every two vertex-disjoint edges have disjoint
closed segments. -/
theorem GeometricGraph.isPlane_iff_disjoint_segment {n : ℕ} (G : GeometricGraph n) :
    G.IsPlane ↔
      ∀ ⦃u v x y : Fin n⦄, G.graph.Adj u v → G.graph.Adj x y →
        u ≠ x → u ≠ y → v ≠ x → v ≠ y →
        Disjoint (segment ℝ (G.pos u) (G.pos v)) (segment ℝ (G.pos x) (G.pos y)) := by
  constructor
  · intro hplane u v x y huv hxy hux huy hvx hvy
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have huv_ne : u ≠ v := G.graph.ne_of_adj huv
    have hxy_ne : x ≠ y := G.graph.ne_of_adj hxy
    rcases hp₁ with ⟨t₁, t₂, ht₁, ht₂, htsum, hp1⟩
    rcases hp₂ with ⟨s₁, s₂, hs₁, hs₂, hssum, hp2⟩
    by_cases ht10 : t₁ = 0
    · have hpv : p = G.pos v := by rw [← hp1, ht10, zero_smul, zero_add,
        show t₂ = 1 by linarith, one_smul]
      have hp_seg : G.pos v ∈ segment ℝ (G.pos x) (G.pos y) :=
        ⟨s₁, s₂, hs₁, hs₂, hssum, hpv ▸ hp2⟩
      exact notMem_segment_of_inGeneralPosition hvx hvy hxy_ne hp_seg
    · by_cases ht20 : t₂ = 0
      · have hpu : p = G.pos u := by rw [← hp1, ht20, zero_smul, add_zero,
          show t₁ = 1 by linarith, one_smul]
        have hp_seg : G.pos u ∈ segment ℝ (G.pos x) (G.pos y) :=
          ⟨s₁, s₂, hs₁, hs₂, hssum, hpu ▸ hp2⟩
        exact notMem_segment_of_inGeneralPosition hux huy hxy_ne hp_seg
      · by_cases hs10 : s₁ = 0
        · have hpy : p = G.pos y := by rw [← hp2, hs10, zero_smul, zero_add,
            show s₂ = 1 by linarith, one_smul]
          have hp_seg : G.pos y ∈ segment ℝ (G.pos u) (G.pos v) :=
            ⟨t₁, t₂, ht₁, ht₂, htsum, hpy ▸ hp1⟩
          exact notMem_segment_of_inGeneralPosition huy.symm hvy.symm huv_ne hp_seg
        · by_cases hs20 : s₂ = 0
          · have hpx : p = G.pos x := by rw [← hp2, hs20, zero_smul, add_zero,
              show s₁ = 1 by linarith, one_smul]
            have hp_seg : G.pos x ∈ segment ℝ (G.pos u) (G.pos v) :=
              ⟨t₁, t₂, ht₁, ht₂, htsum, hpx ▸ hp1⟩
            exact notMem_segment_of_inGeneralPosition hux.symm hvx.symm huv_ne hp_seg
          · have hne : s(u, v) ≠ s(x, y) := by
              intro h
              rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hux rfl
              · exact huy rfl
            exact hplane huv hxy hne
              ⟨p, ⟨t₁, t₂, lt_of_le_of_ne ht₁ (Ne.symm ht10),
                lt_of_le_of_ne ht₂ (Ne.symm ht20), htsum, hp1⟩,
                ⟨s₁, s₂, lt_of_le_of_ne hs₁ (Ne.symm hs10),
                lt_of_le_of_ne hs₂ (Ne.symm hs20), hssum, hp2⟩⟩
  · intro hdisj u v x y huv hxy hne hcross
    have huv_ne : u ≠ v := G.graph.ne_of_adj huv
    have hxy_ne : x ≠ y := G.graph.ne_of_adj hxy
    have hshared : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
        ¬ SegmentsCross (G.pos a) (G.pos b) (G.pos a) (G.pos c) := by
      intro a b c hab hac hbc ⟨p, hp⟩
      have haff : AffineIndependent ℝ ![G.pos a, G.pos b, G.pos c] :=
        (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent _ _ _).mp
          (planarCross_ne_zero_of_inGeneralPosition G.inGeneralPosition hab hac hbc)
      have hempty := openSegment_inter_openSegment_eq_empty_of_affineIndependent haff
      rw [hempty] at hp
      exact hp
    by_cases hux : u = x
    · subst hux
      have hvy : v ≠ y := fun h ↦ hne (by rw [h])
      exact hshared huv_ne hxy_ne hvy hcross
    · by_cases huy : u = y
      · subst huy
        have hvx : v ≠ x := fun h ↦ hne (by rw [h, Sym2.eq_swap])
        rw [segmentsCross_comm_right] at hcross
        exact hshared huv_ne hxy_ne.symm hvx hcross
      · by_cases hvx : v = x
        · subst hvx
          have huy' : u ≠ y := fun h ↦ hne (by rw [h, Sym2.eq_swap])
          rw [segmentsCross_comm_left] at hcross
          exact hshared huv_ne.symm hxy_ne huy' hcross
        · by_cases hvy : v = y
          · subst hvy
            have hux' : u ≠ x := fun h ↦ hne (by rw [h])
            rw [segmentsCross_comm_left, segmentsCross_comm_right] at hcross
            exact hshared huv_ne.symm hxy_ne.symm hux' hcross
          · rcases hcross with ⟨p, hp₁, hp₂⟩
            exact Set.disjoint_left.mp (hdisj huv hxy hux huy hvx hvy)
              (openSegment_subset_segment ℝ _ _ hp₁) (openSegment_subset_segment ℝ _ _ hp₂)

end SegmentCrossing

end Papers.arxiv_2111_03933
