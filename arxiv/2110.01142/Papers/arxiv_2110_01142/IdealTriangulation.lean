module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanwen Luo, Xu Xu, "Combinatorial Calabi
   flows on surfaces with boundary", arXiv:2110.01142, https://arxiv.org/abs/2110.01142, DOI:
   https://doi.org/10.1007/s00526-022-02194-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Combinatorics.PolygonalComplex.SurfaceModel

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Ideally Triangulated Surfaces with Boundary and Vertex Scaling

Combinatorial ideal triangulations of compact surfaces with boundary built on
`TauCeti.SurfaceModel` via hexagons with alternating boundary (black) and interior (red) sides,
discrete hyperbolic metrics, Guo's vertex scaling `w * l̃`, the admissible conformal-factor space
$\mathcal{W}(\tilde{l})$, and frontier / boundary-distance estimates.

## Main declarations

- `Papers.arxiv_2110_01142.IdealTriangulation`: hexagonal ideal triangulation over
  `TauCeti.SurfaceModel`, with `BoundaryComp`, `RedEdge`, `hexCorner`, `hexEdge`, and `edgeEnds`.
- `Papers.arxiv_2110_01142.IdealTriangulation.IsDiscreteMetric`,
  `Papers.arxiv_2110_01142.IdealTriangulation.edgeWeight`,
  `Papers.arxiv_2110_01142.IdealTriangulation.IsVertexScaling`,
  `Papers.arxiv_2110_01142.IdealTriangulation.vertexScale`,
  `Papers.arxiv_2110_01142.IdealTriangulation.admissibleSpace`: discrete hyperbolic metrics,
  vertex scaling, and the open convex polyhedral admissible space $\mathcal{W}$.
- `Papers.arxiv_2110_01142.IdealTriangulation.admissibleSpace_eq_iInter`,
  `Papers.arxiv_2110_01142.IdealTriangulation.isOpen_admissibleSpace`,
  `Papers.arxiv_2110_01142.IdealTriangulation.convex_admissibleSpace`,
  `Papers.arxiv_2110_01142.IdealTriangulation.zero_mem_admissibleSpace`: characterization and
  convexity of $\mathcal{W}$.
- `Papers.arxiv_2110_01142.IdealTriangulation.frontier_admissibleSpace_nonempty`,
  `Papers.arxiv_2110_01142.IdealTriangulation.exists_edgeWeight_lt_of_infDist_lt`,
  `Papers.arxiv_2110_01142.IdealTriangulation.isCompact_trappingBox`: boundary-distance estimates
  and compact trapping subsets of $\mathcal{W}$.

## Source correspondence

Read against `main.tex` (`arXiv:2110.01142`):
- Section 1.1 (Setup, `main.tex:121-155`), Definition `\label{defn Guo's vertex scaling}`:
  `IdealTriangulation`, `IsDiscreteMetric`, `IsVertexScaling`, `vertexScale`, `admissibleSpace`.
- Section 2.2, Lemma `\label{Guo's thm on admissible space}` (`main.tex:418-425`):
  `admissibleSpace_eq_iInter`, `isOpen_admissibleSpace`, `convex_admissibleSpace`.
- Section 2.2 (`main.tex:428-430`): `frontier_admissibleSpace_nonempty`,
  `exists_edgeWeight_eq_of_mem_frontier`, `exists_edgeWeight_lt_of_infDist_lt`.

## Formalization Notes

None in this module.
-/

public section

open DiscreteConformal Finset Real Set TauCeti

namespace Papers.arxiv_2110_01142

/-! ### 1. Ideally Triangulated Compact Surfaces with Boundary -/

/-- An **ideal triangulation** $(\Sigma, \mathcal{T})$ of a compact connected surface with nonempty
boundary, modeled directly as a `TauCeti.SurfaceModel` whose faces are hexagons (`sides f = 6`)
with alternating boundary (black, even indices `0, 2, 4`) and interior (red, odd indices `1, 3, 5`)
sides. -/
@[ext]
structure IdealTriangulation where
  /-- Underlying finite connected polygonal surface model. -/
  surface : TauCeti.SurfaceModel.{0, 0, 0}
  /-- Every face is a topological hexagon. -/
  sides_eq_six : ∀ f : surface.Face, surface.sides f = 6
  /-- Even sides `0, 2, 4` of each hexagon lie on the boundary (black edges). -/
  even_mem_boundaryDarts : ∀ (f : surface.Face) (k : Fin 3),
    surface.side f ⟨2 * k.val, by rw [sides_eq_six]; omega⟩ ∈ surface.boundaryDarts
  /-- Odd sides `1, 3, 5` of each hexagon are interior (red edges). -/
  odd_notMem_boundaryDarts : ∀ (f : surface.Face) (k : Fin 3),
    surface.side f ⟨2 * k.val + 1, by rw [sides_eq_six]; omega⟩ ∉ surface.boundaryDarts

namespace IdealTriangulation

variable (T : IdealTriangulation)

/-- Index of the `k`-th black (boundary) side of hexagon `f`: `0, 2, 4`. -/
def blackSideIdx (f : T.surface.Face) (k : Fin 3) : Fin (T.surface.sides f) :=
  ⟨2 * k.val, by rw [T.sides_eq_six]; omega⟩

/-- Index of the red (interior) side of hexagon `f` opposite black corner `k`:
corner `0 ↦ side 3`, `1 ↦ side 5`, `2 ↦ side 1` (i.e. `2 * triNext k + 1`). -/
def redSideIdx (f : T.surface.Face) (k : Fin 3) : Fin (T.surface.sides f) :=
  ⟨2 * (triNext k).val + 1, by rw [T.sides_eq_six]; omega⟩

@[simp, grind =]
theorem blackSideIdx_val (f : T.surface.Face) (k : Fin 3) :
    (T.blackSideIdx f k).val = 2 * k.val := by rfl

@[simp, grind =]
theorem redSideIdx_val (f : T.surface.Face) (k : Fin 3) :
    (T.redSideIdx f k).val = 2 * (triNext k).val + 1 := by rfl

/-- The black boundary dart at corner `k` of hexagon `f`. -/
def blackDart (f : T.surface.Face) (k : Fin 3) : T.surface.graph.E :=
  T.surface.side f (T.blackSideIdx f k)

/-- The red interior dart opposite corner `k` of hexagon `f`. -/
def redDart (f : T.surface.Face) (k : Fin 3) : T.surface.graph.E :=
  T.surface.side f (T.redSideIdx f k)

theorem blackDart_mem_boundaryDarts (f : T.surface.Face) (k : Fin 3) :
    T.blackDart f k ∈ T.surface.boundaryDarts :=
  T.even_mem_boundaryDarts f k

theorem redDart_notMem_boundaryDarts (f : T.surface.Face) (k : Fin 3) :
    T.redDart f k ∉ T.surface.boundaryDarts :=
  T.odd_notMem_boundaryDarts f (triNext k)

/-- Two vertices of `T.surface.graph` are boundary-adjacent if a boundary dart joins them. -/
@[expose] def BoundaryAdj (u v : T.surface.graph.V) : Prop :=
  ∃ d ∈ T.surface.boundaryDarts, T.surface.graph.src d = u ∧ T.surface.graph.tgt d = v

/-- Equivalence relation on vertices generated by boundary edges. -/
@[expose] def boundaryEqv : T.surface.graph.V → T.surface.graph.V → Prop :=
  Relation.EqvGen T.BoundaryAdj

/-- Equivalence setoid of boundary components on `T.surface.graph.V`. -/
@[expose] def boundarySetoid : Setoid T.surface.graph.V :=
  Relation.EqvGen.setoid T.BoundaryAdj

/-- Connected components of the boundary $B$ of $(\Sigma, \mathcal{T})$. -/
@[expose] def BoundaryComp : Type := Quotient T.boundarySetoid

/-- Canonical projection from surface vertices to boundary components. -/
@[expose] def toBoundaryComp (v : T.surface.graph.V) : T.BoundaryComp :=
  Quotient.mk T.boundarySetoid v

theorem toBoundaryComp_eq_of_boundaryDart {d : T.surface.graph.E}
    (hd : d ∈ T.surface.boundaryDarts) :
    T.toBoundaryComp (T.surface.graph.src d) = T.toBoundaryComp (T.surface.graph.tgt d) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨d, hd, rfl, rfl⟩)

/-- Finiteness of the set of hexagonal faces of `T`. -/
scoped instance instFiniteFace : Finite T.surface.Face := T.surface.finite_face

/-- Canonical `Fintype` instance on hexagon faces of `T`. -/
noncomputable scoped instance instFintypeFace : Fintype T.surface.Face := Fintype.ofFinite _

private noncomputable local instance instFintypeV : Fintype T.surface.graph.V :=
  Fintype.ofFinite T.surface.graph.V

private noncomputable local instance instFintypeE : Fintype T.surface.graph.E :=
  Fintype.ofFinite T.surface.graph.E

/-- Finiteness of the set of boundary components of `T`. -/
noncomputable instance instFiniteBoundaryComp : Finite T.BoundaryComp :=
  Finite.of_surjective T.toBoundaryComp Quotient.mk_surjective

/-- Canonical `Fintype` instance on the boundary components of `T`. -/
noncomputable instance instFintypeBoundaryComp : Fintype T.BoundaryComp :=
  Fintype.ofFinite T.BoundaryComp

/-- Classical decidable equality on the boundary components of `T`. -/
noncomputable instance instDecidableEqBoundaryComp : DecidableEq T.BoundaryComp :=
  Classical.decEq _

private local instance instNonemptyV : Nonempty T.surface.graph.V :=
  ((SerreGraph.connected_iff _).mp T.surface.connected).1

/-- Nonemptiness of the set of boundary components of `T`. -/
instance instNonemptyBoundaryComp : Nonempty T.BoundaryComp :=
  ⟨T.toBoundaryComp (Classical.arbitrary T.surface.graph.V)⟩

/-- Nonemptiness of the set of hexagonal faces of `T`. -/
scoped instance instNonemptyFace : Nonempty T.surface.Face := by
  obtain ⟨v⟩ := T.instNonemptyV
  obtain ⟨-, hconn, -⟩ := (T.surface.hasSurfaceLink_iff v).mp (T.surface.hasSurfaceLink v)
  obtain ⟨⟨d, _⟩, -⟩ := (T.surface.vertexLink v).connected_iff.mp hconn
  obtain ⟨c, hc | hc⟩ := T.surface.exists_outgoing_eq d
  · exact ⟨c.1⟩
  · exact ⟨c.1⟩

/-- The set of red (interior) edges $E$ of $(\Sigma, \mathcal{T})$, realized as interior
geometric edges of `T.surface.graph`. -/
@[expose] def RedEdge : Type :=
  {g : T.surface.graph.GeomEdge // ∀ d, T.surface.graph.toGeomEdge d = g →
    d ∉ T.surface.boundaryDarts}

/-- Classical decidable equality on the red interior edges of `T`. -/
noncomputable instance instDecidableEqRedEdge : DecidableEq T.RedEdge := Classical.decEq _

private local instance instFiniteGeomEdge : Finite T.surface.graph.GeomEdge :=
  Finite.of_surjective T.surface.graph.toGeomEdge T.surface.graph.toGeomEdge_surjective

/-- Finiteness of the set of red interior edges of `T`. -/
noncomputable instance instFiniteRedEdge : Finite T.RedEdge :=
  Subtype.finite

/-- Canonical `Fintype` instance on the red interior edges of `T`. -/
noncomputable instance instFintypeRedEdge : Fintype T.RedEdge :=
  Fintype.ofFinite T.RedEdge

/-- The red edge in `T.RedEdge` represented by the `k`-th red side of hexagon `f`. -/
def hexEdge (f : T.surface.Face) (k : Fin 3) : T.RedEdge :=
  ⟨T.surface.graph.toGeomEdge (T.redDart f k), fun d hd hmem ↦ by
    rcases T.surface.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with rfl | rfl
    · exact T.redDart_notMem_boundaryDarts f k hmem
    · exact T.redDart_notMem_boundaryDarts f k (T.surface.rev_mem_boundaryDarts_iff.mp hmem)⟩

/-- Nonemptiness of the set of red interior edges of `T`. -/
instance instNonemptyRedEdge : Nonempty T.RedEdge :=
  ⟨T.hexEdge (Classical.arbitrary T.surface.Face) 0⟩

/-- The boundary component at black corner `k : Fin 3` of hexagon `f`. -/
def hexCorner (f : T.surface.Face) (k : Fin 3) : T.BoundaryComp :=
  T.toBoundaryComp (T.surface.graph.src (T.blackDart f k))

theorem hexCorner_eq_tgt (f : T.surface.Face) (k : Fin 3) :
    T.hexCorner f k = T.toBoundaryComp (T.surface.graph.tgt (T.blackDart f k)) :=
  T.toBoundaryComp_eq_of_boundaryDart (T.blackDart_mem_boundaryDarts f k)

private theorem src_redDart (f : T.surface.Face) (k : Fin 3) :
    T.surface.graph.src (T.redDart f k) =
      T.surface.graph.tgt (T.blackDart f (triNext k)) := by
  have h6 := T.sides_eq_six f
  have hrot : finRotate (T.surface.sides f) (T.blackSideIdx f (triNext k)) =
      T.redSideIdx f k := by
    have hfin : ∀ (x : Fin (T.surface.sides f)) (y : Fin 6), x.val = y.val →
        (finRotate (T.surface.sides f) x).val = (finRotate 6 y).val := by
      intro x y hxy; revert x y; rw [h6]; intro x y hxy
      have hxy' : x = y := Fin.ext hxy; subst hxy'; rfl
    apply Fin.ext
    rw [hfin _ ⟨2 * (triNext k).val, by fin_cases k <;>
      simp [triNext_zero, triNext_one, triNext_two]⟩ (by simp)]
    fin_cases k <;>
      simp [triNext_zero, triNext_one, triNext_two]
  have htgt := T.surface.tgt_side f (T.blackSideIdx f (triNext k))
  rw [hrot] at htgt
  exact htgt.symm

private theorem tgt_redDart (f : T.surface.Face) (k : Fin 3) :
    T.surface.graph.tgt (T.redDart f k) =
      T.surface.graph.src (T.blackDart f (triPrev k)) := by
  have h6 := T.sides_eq_six f
  have hrot : finRotate (T.surface.sides f) (T.redSideIdx f k) =
      T.blackSideIdx f (triPrev k) := by
    have hfin : ∀ (x : Fin (T.surface.sides f)) (y : Fin 6), x.val = y.val →
        (finRotate (T.surface.sides f) x).val = (finRotate 6 y).val := by
      intro x y hxy; revert x y; rw [h6]; intro x y hxy
      have hxy' : x = y := Fin.ext hxy; subst hxy'; rfl
    apply Fin.ext
    rw [hfin _ ⟨2 * (triNext k).val + 1, by fin_cases k <;>
      simp [triNext_zero, triNext_one, triNext_two]⟩ (by simp)]
    fin_cases k <;>
      simp [triNext_zero, triNext_one, triNext_two,
        triPrev_zero, triPrev_one, triPrev_two]
  have htgt := T.surface.tgt_side f (T.redSideIdx f k)
  rw [hrot] at htgt
  exact htgt

/-- The unordered pair of boundary components joined by a red edge `e : T.RedEdge`. -/
def edgeEnds (e : T.RedEdge) : Sym2 T.BoundaryComp :=
  SerreGraph.GeomEdge.lift T.surface.graph
    (fun d ↦ s(T.toBoundaryComp (T.surface.graph.src d),
      T.toBoundaryComp (T.surface.graph.tgt d)))
    (fun d ↦ by simp [Sym2.eq_swap]) e.1

theorem edgeEnds_hexEdge (f : T.surface.Face) (k : Fin 3) :
    T.edgeEnds (T.hexEdge f k) =
      s(T.hexCorner f (triNext k), T.hexCorner f (triPrev k)) := by
  simp only [edgeEnds, hexEdge, SerreGraph.GeomEdge.lift_toGeomEdge]
  rw [T.src_redDart, T.tgt_redDart, ← T.hexCorner_eq_tgt f (triNext k)]
  rfl

/-- Every boundary component `b : T.BoundaryComp` meets at least one hexagon corner. -/
theorem exists_hexCorner_eq (b : T.BoundaryComp) :
    ∃ (f : T.surface.Face) (k : Fin 3), T.hexCorner f k = b := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep b
  obtain ⟨-, hconn, -⟩ := (T.surface.hasSurfaceLink_iff v).mp (T.surface.hasSurfaceLink v)
  obtain ⟨⟨d, hd⟩, -⟩ := (T.surface.vertexLink v).connected_iff.mp hconn
  have hmem : ∀ (f : T.surface.Face) (i : Fin (T.surface.sides f)),
      T.surface.graph.src (T.surface.side f i) = v ∨
      T.surface.graph.tgt (T.surface.side f i) = v →
      ∃ k : Fin 3, T.hexCorner f k = T.toBoundaryComp v := by
    intro f i hvi
    have h6 := T.sides_eq_six f
    have hi6 : i.val < 6 := h6 ▸ i.isLt
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' i.val
    · have hm3 : m < 3 := by omega
      let k : Fin 3 := ⟨m, hm3⟩
      have hi : i = T.blackSideIdx f k := Fin.ext (by simp [blackSideIdx_val, k, hm])
      rw [hi] at hvi
      refine ⟨k, ?_⟩
      rcases hvi with hsrc | htgt
      · exact congrArg T.toBoundaryComp hsrc
      · rw [T.hexCorner_eq_tgt]; exact congrArg T.toBoundaryComp htgt
    · have hm3 : m < 3 := by omega
      let k' : Fin 3 := ⟨m, hm3⟩
      let k : Fin 3 := triPrev k'
      have hk : triNext k = k' := triNext_triPrev k'
      have hi : i = T.redSideIdx f k := Fin.ext (by simp [redSideIdx_val, hk, k', hm])
      rw [hi] at hvi
      rcases hvi with hsrc | htgt
      · refine ⟨triNext k, ?_⟩
        rw [T.hexCorner_eq_tgt, ← T.src_redDart]; exact congrArg T.toBoundaryComp hsrc
      · refine ⟨triPrev k, ?_⟩
        rw [hexCorner, ← T.tgt_redDart]; exact congrArg T.toBoundaryComp htgt
  obtain ⟨⟨f, i⟩, hc | hc⟩ := T.surface.exists_outgoing_eq d
  · rw [PolygonalComplex.outgoing_def] at hc
    exact ⟨f, hmem f i (Or.inl (hc ▸ hd))⟩
  · rw [PolygonalComplex.outgoing_def] at hc
    have htgt : T.surface.graph.tgt (T.surface.side f i) = v := by
      rw [hc, T.surface.graph.tgt_rev]
      exact hd
    exact ⟨f, hmem f i (Or.inr htgt)⟩

/-- Every red edge `e : T.RedEdge` appears on at least one hexagon side `(f, k)`. -/
theorem exists_hexEdge_eq (e : T.RedEdge) :
    ∃ (f : T.surface.Face) (k : Fin 3), T.hexEdge f k = e := by
  obtain ⟨g, hg⟩ := e
  obtain ⟨d, rfl⟩ := T.surface.graph.toGeomEdge_surjective g
  have hd_notMem : d ∉ T.surface.boundaryDarts := hg d rfl
  obtain ⟨⟨f, i⟩, hc | hc⟩ := T.surface.exists_outgoing_eq d
  · rw [PolygonalComplex.outgoing_def] at hc
    have hi6 : i.val < 6 := T.sides_eq_six f ▸ i.isLt
    have hi_odd : ¬ Even i.val := by
      rintro ⟨m, hm⟩
      have hm3 : m < 3 := by omega
      have hbd := T.even_mem_boundaryDarts f ⟨m, hm3⟩
      have hi_eq : (⟨2 * m, by rw [T.sides_eq_six]; omega⟩ : Fin (T.surface.sides f)) = i :=
        Fin.ext (by simp; omega)
      rw [hi_eq, hc] at hbd
      exact hd_notMem hbd
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hi_odd
    have hm3 : m < 3 := by omega
    let k : Fin 3 := triPrev ⟨m, hm3⟩
    refine ⟨f, k, Subtype.ext ?_⟩
    have hi_eq : T.redSideIdx f k = i := Fin.ext (by
      simp [redSideIdx, k, triNext_triPrev, hm])
    change T.surface.graph.toGeomEdge (T.surface.side f (T.redSideIdx f k)) = _
    rw [hi_eq, hc]
  · rw [PolygonalComplex.outgoing_def] at hc
    have hi6 : i.val < 6 := T.sides_eq_six f ▸ i.isLt
    have hi_odd : ¬ Even i.val := by
      rintro ⟨m, hm⟩
      have hm3 : m < 3 := by omega
      have hbd := T.even_mem_boundaryDarts f ⟨m, hm3⟩
      have hi_eq : (⟨2 * m, by rw [T.sides_eq_six]; omega⟩ : Fin (T.surface.sides f)) = i :=
        Fin.ext (by simp; omega)
      rw [hi_eq, hc, T.surface.rev_mem_boundaryDarts_iff] at hbd
      exact hd_notMem hbd
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hi_odd
    have hm3 : m < 3 := by omega
    let k : Fin 3 := triPrev ⟨m, hm3⟩
    refine ⟨f, k, Subtype.ext ?_⟩
    have hi_eq : T.redSideIdx f k = i := Fin.ext (by
      simp [redSideIdx, k, triNext_triPrev, hm])
    change T.surface.graph.toGeomEdge (T.surface.side f (T.redSideIdx f k)) = _
    rw [hi_eq, hc, T.surface.graph.toGeomEdge_rev]

/-! ### 2. Discrete Hyperbolic Metrics, Vertex Scaling, and Admissible Space -/

/-- A function `l : T.RedEdge → ℝ` is a **discrete hyperbolic metric** on `T` if every red
edge has strictly positive length. -/
def IsDiscreteMetric (l : T.RedEdge → ℝ) : Prop := ∀ e : T.RedEdge, 0 < l e

@[simp, grind =]
theorem isDiscreteMetric_iff (l : T.RedEdge → ℝ) :
    T.IsDiscreteMetric l ↔ ∀ e : T.RedEdge, 0 < l e := Iff.rfl

/-- Sum `w i + w j` of conformal factors at the two boundary endpoints `{i, j}` of red edge `e`.
When `e` has both ends on the same boundary component `i`, this equals `2 * w i`. -/
def edgeWeight (w : EuclideanSpace ℝ T.BoundaryComp) (e : T.RedEdge) : ℝ :=
  Sym2.lift ⟨fun i j ↦ w i + w j, fun _ _ ↦ add_comm _ _⟩ (T.edgeEnds e)

theorem edgeWeight_def (w : EuclideanSpace ℝ T.BoundaryComp) (e : T.RedEdge) :
    T.edgeWeight w e =
      Sym2.lift ⟨fun i j ↦ w i + w j, fun _ _ ↦ add_comm _ _⟩ (T.edgeEnds e) := by rfl

@[simp, grind =]
theorem edgeWeight_hexEdge (w : EuclideanSpace ℝ T.BoundaryComp)
    (f : T.surface.Face) (k : Fin 3) :
    T.edgeWeight w (T.hexEdge f k) =
      w (T.hexCorner f (triNext k)) + w (T.hexCorner f (triPrev k)) := by
  rw [edgeWeight_def, T.edgeEnds_hexEdge]; rfl

@[simp]
theorem edgeWeight_zero (e : T.RedEdge) :
    T.edgeWeight (0 : EuclideanSpace ℝ T.BoundaryComp) e = 0 := by
  simp only [edgeWeight_def]
  generalize T.edgeEnds e = p
  induction p using Sym2.ind with
  | _ i j => simp

@[simp]
theorem edgeWeight_add (u v : EuclideanSpace ℝ T.BoundaryComp) (e : T.RedEdge) :
    T.edgeWeight (u + v) e = T.edgeWeight u e + T.edgeWeight v e := by
  simp only [edgeWeight_def]
  generalize T.edgeEnds e = p
  induction p using Sym2.ind with
  | _ i j => simp; ring

@[simp]
theorem edgeWeight_smul (c : ℝ) (w : EuclideanSpace ℝ T.BoundaryComp) (e : T.RedEdge) :
    T.edgeWeight (c • w) e = c * T.edgeWeight w e := by
  simp only [edgeWeight_def]
  generalize T.edgeEnds e = p
  induction p using Sym2.ind with
  | _ i j => simp; ring

theorem edgeWeight_const (c : ℝ) (e : T.RedEdge) :
    T.edgeWeight ((EuclideanSpace.equiv T.BoundaryComp ℝ).symm (fun _ ↦ c)) e = 2 * c := by
  simp only [edgeWeight_def]
  generalize T.edgeEnds e = p
  induction p using Sym2.ind with
  | _ i j => simp; ring

/-- Continuous linear functional `w ↦ T.edgeWeight w e` on `EuclideanSpace ℝ T.BoundaryComp`. -/
noncomputable def edgeWeightCLM (e : T.RedEdge) : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ T.edgeWeight w e
      map_add' := fun u v ↦ T.edgeWeight_add u v e
      map_smul' := fun c w ↦ by simp }

@[simp]
theorem edgeWeightCLM_apply (e : T.RedEdge) (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.edgeWeightCLM e w = T.edgeWeight w e := by rfl

theorem edgeWeight_continuous (e : T.RedEdge) :
    Continuous (fun w : EuclideanSpace ℝ T.BoundaryComp ↦ T.edgeWeight w e) :=
  (T.edgeWeightCLM e).continuous

theorem abs_edgeWeight_sub_le (e : T.RedEdge) (w z : EuclideanSpace ℝ T.BoundaryComp) :
    |T.edgeWeight w e - T.edgeWeight z e| ≤ 2 * ‖w - z‖ := by
  simp only [edgeWeight_def]
  generalize T.edgeEnds e = p
  induction p using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk]
    have hi : |w i - z i| ≤ ‖w - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) i
    have hj : |w j - z j| ≤ ‖w - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) j
    calc |(w i + w j) - (z i + z j)|
        = |(w i - z i) + (w j - z j)| := by ring_nf
      _ ≤ |w i - z i| + |w j - z j| := abs_add_le _ _
      _ ≤ ‖w - z‖ + ‖w - z‖ := add_le_add hi hj
      _ = 2 * ‖w - z‖ := by ring

/-- **Guo's vertex scaling relation**: `l` is a vertex scaling of `l_tilde` with discrete
conformal factor `w` when $\cosh(l_e/2) = e^{w_i + w_j} \cosh(\tilde{l}_e/2)$ for every red
edge `e = {i, j}`. -/
def IsVertexScaling (l l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) : Prop :=
  ∀ e : T.RedEdge,
    Real.cosh (l e / 2) = Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2)

@[simp, grind =]
theorem isVertexScaling_iff (l l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.IsVertexScaling l l_tilde w ↔ ∀ e : T.RedEdge,
      Real.cosh (l e / 2) = Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2) := Iff.rfl

/-- Vertex-scaled metric `w * l_tilde`, sending `e` to
$2\,\mathrm{arcosh}(e^{w_i + w_j} \cosh(\tilde{l}_e/2))$. -/
noncomputable def vertexScale (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (e : T.RedEdge) : ℝ :=
  2 * Real.arcosh (Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2))

theorem vertexScale_def (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) (e : T.RedEdge) :
    T.vertexScale l_tilde w e =
      2 * Real.arcosh (Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2)) := by rfl

/-- The **admissible space** $\mathcal{W}(\tilde{l})$ of discrete conformal factors `w` for which
$e^{w_i + w_j} \cosh(\tilde{l}_e/2) > 1$ for every red edge `e = {i, j}`. -/
def admissibleSpace (l_tilde : T.RedEdge → ℝ) : Set (EuclideanSpace ℝ T.BoundaryComp) :=
  {w | ∀ e : T.RedEdge, 1 < Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2)}

theorem mem_admissibleSpace_iff (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    w ∈ T.admissibleSpace l_tilde ↔
      ∀ e : T.RedEdge, 1 < Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2) := Iff.rfl

/-- **Half-space intersection characterization of $\mathcal{W}$** (Guo):
$\mathcal{W} = \bigcap_{e \in E} \{w \mid w_i + w_j > -\ln\cosh(\tilde{l}_e / 2)\}$. -/
theorem admissibleSpace_eq_iInter (l_tilde : T.RedEdge → ℝ) :
    T.admissibleSpace l_tilde =
      ⋂ e : T.RedEdge, {w | -Real.log (Real.cosh (l_tilde e / 2)) < T.edgeWeight w e} := by
  ext w
  simp only [mem_admissibleSpace_iff, mem_iInter, Set.mem_ofPred_eq]
  refine forall_congr' fun e ↦ ?_
  have hcosh : 0 < Real.cosh (l_tilde e / 2) := Real.cosh_pos _
  conv_rhs => rw [neg_lt_iff_pos_add, ← Real.exp_lt_exp, Real.exp_zero, Real.exp_add,
    Real.exp_log hcosh]

theorem mem_admissibleSpace_iff_log (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    w ∈ T.admissibleSpace l_tilde ↔
      ∀ e : T.RedEdge, -Real.log (Real.cosh (l_tilde e / 2)) < T.edgeWeight w e := by
  rw [T.admissibleSpace_eq_iInter, mem_iInter]
  rfl

/-- The admissible space $\mathcal{W}(\tilde{l})$ is open in $\mathbb{R}^B$. -/
theorem isOpen_admissibleSpace (l_tilde : T.RedEdge → ℝ) :
    IsOpen (T.admissibleSpace l_tilde) := by
  rw [T.admissibleSpace_eq_iInter]
  exact isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const (T.edgeWeight_continuous e)

/-- The admissible space $\mathcal{W}(\tilde{l})$ is convex in $\mathbb{R}^B$. -/
theorem convex_admissibleSpace (l_tilde : T.RedEdge → ℝ) :
    Convex ℝ (T.admissibleSpace l_tilde) := by
  rw [T.admissibleSpace_eq_iInter]
  refine convex_iInter fun e x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, edgeWeight_add, edgeWeight_smul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx
    · have h1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 := mul_lt_mul_of_pos_left hy hb_pos
      have hsum : a * (-Real.log (Real.cosh (l_tilde e / 2))) +
          b * (-Real.log (Real.cosh (l_tilde e / 2))) =
          -Real.log (Real.cosh (l_tilde e / 2)) := by
        calc a * (-Real.log (Real.cosh (l_tilde e / 2))) +
              b * (-Real.log (Real.cosh (l_tilde e / 2)))
            = (a + b) * (-Real.log (Real.cosh (l_tilde e / 2))) := by ring
          _ = -Real.log (Real.cosh (l_tilde e / 2)) := by rw [hab, one_mul]
      linarith

/-- For any discrete hyperbolic metric `l_tilde`, `0 ∈ T.admissibleSpace l_tilde`. -/
theorem zero_mem_admissibleSpace {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde) :
    (0 : EuclideanSpace ℝ T.BoundaryComp) ∈ T.admissibleSpace l_tilde := by
  intro e
  rw [edgeWeight_zero, Real.exp_zero, one_mul]
  exact Real.one_lt_cosh.mpr (half_pos (hl e)).ne'

/-- When `w ∈ T.admissibleSpace l_tilde`, `T.vertexScale l_tilde w` is a discrete hyperbolic
metric satisfying `T.IsVertexScaling (T.vertexScale l_tilde w) l_tilde w`. -/
theorem isDiscreteMetric_vertexScale {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) :
    T.IsDiscreteMetric (T.vertexScale l_tilde w) := fun e ↦
  mul_pos two_pos (Real.arcosh_pos (hw e))

theorem isVertexScaling_vertexScale {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) :
    T.IsVertexScaling (T.vertexScale l_tilde w) l_tilde w := fun e ↦ by
  simp only [vertexScale_def]
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.cosh_arcosh (hw e).le

theorem cosh_half_vertexScale {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) (e : T.RedEdge) :
    Real.cosh (T.vertexScale l_tilde w e / 2) =
      Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2) :=
  T.isVertexScaling_vertexScale hw e

/-- Uniqueness of vertex scaling: if `l` is a discrete metric satisfying
`T.IsVertexScaling l l_tilde w`, then `w ∈ T.admissibleSpace l_tilde` and
`l = T.vertexScale l_tilde w`. -/
theorem eq_vertexScale_of_isVertexScaling {l l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hl : T.IsDiscreteMetric l)
    (hvs : T.IsVertexScaling l l_tilde w) :
    w ∈ T.admissibleSpace l_tilde ∧ l = T.vertexScale l_tilde w := by
  have hw : w ∈ T.admissibleSpace l_tilde := fun e ↦ by
    rw [← hvs e]
    exact Real.one_lt_cosh.mpr (half_pos (hl e)).ne'
  refine ⟨hw, funext fun e ↦ ?_⟩
  have hhalf : l e / 2 = Real.arcosh (Real.exp (T.edgeWeight w e) * Real.cosh (l_tilde e / 2)) := by
    rw [← hvs e, Real.arcosh_cosh (half_pos (hl e)).le]
  rw [vertexScale_def, ← hhalf]; ring

theorem vertexScale_zero {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde) :
    T.vertexScale l_tilde 0 = l_tilde := by
  ext e
  rw [vertexScale_def, edgeWeight_zero, Real.exp_zero, one_mul,
    Real.arcosh_cosh (half_pos (hl e)).le]
  ring

/-! ### 3. Frontier of $\mathcal{W}(\tilde{l})$ and Compact Trapping Boxes -/

/-- The topological frontier $\partial \mathcal{W}(\tilde{l})$ is nonempty for every discrete
hyperbolic metric $\tilde{l}$. -/
theorem frontier_admissibleSpace_nonempty {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) :
    (frontier (T.admissibleSpace l_tilde)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hcl : IsClosed (T.admissibleSpace l_tilde) := by
    rw [← frontier_subset_iff_isClosed, h]; exact Set.empty_subset _
  have hclopen : IsClopen (T.admissibleSpace l_tilde) := ⟨hcl, T.isOpen_admissibleSpace l_tilde⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact Set.notMem_empty _ (hemp ▸ T.zero_mem_admissibleSpace hl)
  · let e₀ : T.RedEdge := Classical.arbitrary T.RedEdge
    let c : ℝ := -(|Real.log (Real.cosh (l_tilde e₀ / 2))| + 1)
    let w : EuclideanSpace ℝ T.BoundaryComp :=
      (EuclideanSpace.equiv T.BoundaryComp ℝ).symm (fun _ ↦ c)
    have hw : w ∈ T.admissibleSpace l_tilde := by rw [huniv]; trivial
    have hlt := (T.mem_admissibleSpace_iff_log l_tilde w).mp hw e₀
    rw [T.edgeWeight_const] at hlt
    have habs : -|Real.log (Real.cosh (l_tilde e₀ / 2))| ≤
        -Real.log (Real.cosh (l_tilde e₀ / 2)) := by
      linarith [le_abs_self (Real.log (Real.cosh (l_tilde e₀ / 2))),
        neg_le_abs (Real.log (Real.cosh (l_tilde e₀ / 2)))]
    have hc_def : c = -(|Real.log (Real.cosh (l_tilde e₀ / 2))| + 1) := rfl
    linarith [abs_nonneg (Real.log (Real.cosh (l_tilde e₀ / 2)))]

/-- Every point on $\partial \mathcal{W}(\tilde{l})$ lies on at least one bounding hyperplane
$\partial_e \mathcal{W} = \{z \mid z_i + z_j = -\ln\cosh(\tilde{l}_e/2)\}$. -/
theorem exists_edgeWeight_eq_of_mem_frontier {l_tilde : T.RedEdge → ℝ}
    {z : EuclideanSpace ℝ T.BoundaryComp} (hz : z ∈ frontier (T.admissibleSpace l_tilde)) :
    ∃ e : T.RedEdge, T.edgeWeight z e = -Real.log (Real.cosh (l_tilde e / 2)) := by
  have hz_cl : z ∈ closure (T.admissibleSpace l_tilde) := hz.1
  have hz_not : z ∉ T.admissibleSpace l_tilde := by
    rw [← (T.isOpen_admissibleSpace l_tilde).interior_eq]; exact hz.2
  rw [T.mem_admissibleSpace_iff_log] at hz_not
  push Not at hz_not
  obtain ⟨e, he_le⟩ := hz_not
  have hsub : T.admissibleSpace l_tilde ⊆
      {x | -Real.log (Real.cosh (l_tilde e / 2)) ≤ T.edgeWeight x e} := fun x hx ↦
    ((T.mem_admissibleSpace_iff_log l_tilde x).mp hx e).le
  have hclosed : IsClosed {x : EuclideanSpace ℝ T.BoundaryComp |
      -Real.log (Real.cosh (l_tilde e / 2)) ≤ T.edgeWeight x e} :=
    isClosed_le continuous_const (T.edgeWeight_continuous e)
  have he_ge : -Real.log (Real.cosh (l_tilde e / 2)) ≤ T.edgeWeight z e :=
    closure_minimal hsub hclosed hz_cl
  exact ⟨e, le_antisymm he_le he_ge⟩

/-- If $d(w, \partial \mathcal{W}) < \epsilon$, then some red edge $e = \{i, j\}$ satisfies
$w_i + w_j < -\ln\cosh(\tilde{l}_e / 2) + 2\epsilon$. -/
theorem exists_edgeWeight_lt_of_infDist_lt {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {w : EuclideanSpace ℝ T.BoundaryComp} {ε : ℝ}
    (hdist : Metric.infDist w (frontier (T.admissibleSpace l_tilde)) < ε) :
    ∃ e : T.RedEdge, T.edgeWeight w e < -Real.log (Real.cosh (l_tilde e / 2)) + 2 * ε := by
  obtain ⟨z, hz_fr, hzw⟩ :=
    (Metric.infDist_lt_iff (T.frontier_admissibleSpace_nonempty hl)).mp hdist
  obtain ⟨e, hze⟩ := T.exists_edgeWeight_eq_of_mem_frontier hz_fr
  refine ⟨e, ?_⟩
  have hdiff : T.edgeWeight w e - T.edgeWeight z e ≤ 2 * ‖w - z‖ :=
    (le_abs_self _).trans (T.abs_edgeWeight_sub_le e w z)
  rw [dist_eq_norm] at hzw
  linarith

/-- Any closed ball intersected with strict interior half-spaces
$\{w \mid \|w\| \le R \land \forall e,\, -\ln\cosh(\tilde{l}_e/2) + \delta \le w_i + w_j\}$
($\delta > 0$) is a compact subset of $\mathcal{W}(\tilde{l})$. -/
theorem isCompact_trappingBox (l_tilde : T.RedEdge → ℝ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {w : EuclideanSpace ℝ T.BoundaryComp |
      ‖w‖ ≤ R ∧ ∀ e : T.RedEdge, -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight w e} ∧
    {w : EuclideanSpace ℝ T.BoundaryComp |
      ‖w‖ ≤ R ∧ ∀ e : T.RedEdge, -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight w e} ⊆
      T.admissibleSpace l_tilde := by
  let S : Set (EuclideanSpace ℝ T.BoundaryComp) :=
    {w | ‖w‖ ≤ R ∧
      ∀ e : T.RedEdge, -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight w e}
  have hS_eq : S = Metric.closedBall 0 R ∩
      ⋂ e : T.RedEdge, {w | -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight w e} := by
    ext w; simp [S, Metric.mem_closedBall, dist_zero_right]
  have hclosed : IsClosed (⋂ e : T.RedEdge,
      {w | -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight w e}) :=
    isClosed_iInter fun e ↦ isClosed_le continuous_const (T.edgeWeight_continuous e)
  refine ⟨?_, fun w hw ↦ (T.mem_admissibleSpace_iff_log l_tilde w).mpr fun e ↦ by
    linarith [hw.2 e]⟩
  change IsCompact S
  rw [hS_eq]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ T.BoundaryComp) R).inter_right hclosed

end IdealTriangulation

end Papers.arxiv_2110_01142

end
