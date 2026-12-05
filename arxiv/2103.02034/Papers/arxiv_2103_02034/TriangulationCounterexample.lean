module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nastaran Haghparast, Morteza Hasanvand,
   Yumiko Ohno, "The existence of uniform hypergraphs for which interpolation property of
   complete coloring fails", arXiv:2103.02034, https://arxiv.org/abs/2103.02034. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompleteColoring
public import PaperLib.Combinatorics.SurfaceEmbedding.FaceHypergraph

import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Tactic.FinCases

/-!
# Counterexample to the Matsumoto--Ohno Complete-Coloring Interpolation Conjecture

Formalization of Section 4 (`\label{thm:triangulation}`) and the disproof of the Section 1
conjecture of Matsumoto and Ohno (2020, `\label{conj}`) from Haghparast, Hasanvand, and Ohno
(`arXiv:2103.02034`). We construct the 12-vertex planar triangulation `tri12Graph` (`20` faces,
`tri12SurfaceEmbedding`), compute `χ = 3` (`tri12Coloring3`) and `ψ = 6` (`tri12Coloring6`) for
its `3`-uniform face hypergraph `tri12FaceHypergraph`, prove no complete `5`-coloring exists
(`tri12_not_hasCompleteColoring_five`), and lift the witness to refute `MatsumotoOhnoConjecture`.

## Main declarations

* `Papers.«arxiv-2103.02034».tri12Graph`, `Papers.«arxiv-2103.02034».tri12SurfaceEmbedding`,
  `Papers.«arxiv-2103.02034».tri12SurfaceEmbedding_isPlanarTriangulation`,
  `Papers.«arxiv-2103.02034».tri12SurfaceEmbedding_faceVertices_injective`: 12-vertex,
  20-face planar triangulation with pairwise distinct face vertex sets.
* `Papers.«arxiv-2103.02034».tri12FaceHypergraph`,
  `Papers.«arxiv-2103.02034».tri12FaceHypergraph_isUniform`,
  `Papers.«arxiv-2103.02034».tri12FaceHypergraph_order`,
  `Papers.«arxiv-2103.02034».tri12FaceHypergraph_size`: `3`-uniform face hypergraph (`n = 12`,
  `m = 20`).
* `Papers.«arxiv-2103.02034».tri12Coloring3`, `Papers.«arxiv-2103.02034».tri12Coloring6`,
  `Papers.«arxiv-2103.02034».tri12FaceHypergraph_strongChromaticNumber`,
  `Papers.«arxiv-2103.02034».tri12FaceHypergraph_achromaticNumber`: explicit `3`- and
  `6`-colorings (`χ = 3`, `ψ = 6`).
* `Papers.«arxiv-2103.02034».octGraph`, `Papers.«arxiv-2103.02034».octahedron_pair_le_two`,
  `Papers.«arxiv-2103.02034».tri12_not_hasCompleteColoring_five`,
  `Papers.«arxiv-2103.02034».tri12_not_hasCompleteInterpolation`,
  `Papers.«arxiv-2103.02034».thm_triangulation`: octahedron pair lemma and Theorem
  `\label{thm:triangulation}`.
* `Papers.«arxiv-2103.02034».MatsumotoOhnoConjecture`,
  `Papers.«arxiv-2103.02034».not_matsumotoOhnoConjecture`: conjecture (`\label{conj}`) and
  universe-polymorphic disproof.

## Source correspondence

* Section 1 (`\label{conj}`, `Manuscript.tex`):
  `MatsumotoOhnoConjecture`, `not_matsumotoOhnoConjecture`.
* Section 4 (`\label{thm:triangulation}`, `12-face-hypergraph-c3.pdf`,
  `12-face-hypergraph-c6.pdf`, `Manuscript.tex`): `tri12Graph`,
  `tri12SurfaceEmbedding`, `tri12FaceHypergraph`, `tri12Coloring3`, `tri12Coloring6`,
  `octahedron_pair_le_two`, `tri12_not_hasCompleteColoring_five`,
  `tri12_not_hasCompleteInterpolation`, `thm_triangulation`.

## Formalization notes

None for the formalized theorems. In the proof of `\label{thm:triangulation}` (Case C), the
vertical reflection fixing `{v₁, w₂, w₆, v₄}` while exchanging `c₄ ↔ c₅` also exchanges
`c₁ ↔ c₃` to preserve inner normalization on `{w₁, w₂, w₃}`; here we handle Case C alongside
Case B.
-/

public section

namespace Papers.arxiv_2103_02034

open SimpleGraph Hypergraph TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### 12-Vertex Planar Triangulation and Face Hypergraph -/

private def tri12FaceTriple (f : Fin 20) : Fin 12 × Fin 12 × Fin 12 :=
  match f.1 with
  | 0  => (0, 1, 2)   | 1  => (0, 3, 1)   | 2  => (1, 4, 2)   | 3  => (0, 2, 5)
  | 4  => (0, 5, 3)   | 5  => (1, 3, 4)   | 6  => (2, 4, 5)   | 7  => (3, 7, 4)
  | 8  => (4, 7, 8)   | 9  => (4, 8, 5)   | 10 => (5, 8, 6)   | 11 => (3, 5, 6)
  | 12 => (3, 6, 7)   | 13 => (6, 10, 7)  | 14 => (7, 10, 11) | 15 => (7, 11, 8)
  | 16 => (8, 11, 9)  | 17 => (6, 8, 9)   | 18 => (6, 9, 10)  | _  => (9, 11, 10)

private def tri12CornerPair (f : Fin 20) (k : Fin 3) : Fin 12 × Fin 12 :=
  let (a, b, c) := tri12FaceTriple f
  match k with | 0 => (a, b) | 1 => (b, c) | 2 => (c, a)

private def tri12FaceVerts (f : Fin 20) : Set (Fin 12) :=
  {(tri12CornerPair f 0).1, (tri12CornerPair f 1).1, (tri12CornerPair f 2).1}

private def tri12Nbrs (u : Fin 12) : List (Fin 12) :=
  match u.1 with
  | 0  => [1, 2, 3, 5]         | 1  => [0, 2, 3, 4]         | 2  => [0, 1, 4, 5]
  | 3  => [0, 1, 4, 5, 6, 7]   | 4  => [1, 2, 3, 5, 7, 8]   | 5  => [0, 2, 3, 4, 6, 8]
  | 6  => [3, 5, 7, 8, 9, 10]  | 7  => [3, 4, 6, 8, 10, 11] | 8  => [4, 5, 6, 7, 9, 11]
  | 9  => [6, 8, 10, 11]       | 10 => [6, 7, 9, 11]        | _  => [7, 8, 9, 10]

/-- The 12-vertex, 30-edge simple graph underlying the Section 4 planar triangulation
(`0..2` outer triangle, `3..5` middle ring, `6..8` inner ring, `9..11` core triangle). -/
def tri12Graph : SimpleGraph (Fin 12) where
  Adj u v := v ∈ tri12Nbrs u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private lemma dart_eq_of_toProd {d₁ d₂ : tri12Graph.Dart} (h : d₁.toProd = d₂.toProd) :
    d₁ = d₂ := by cases d₁; cases d₂; simp only at h; subst h; rfl

private lemma tri12CornerPair_adj_bool :
    ((List.finRange 20).all fun f ↦ (List.finRange 3).all fun k ↦
      (tri12Nbrs (tri12CornerPair f k).1).contains (tri12CornerPair f k).2) = true := by decide

private def tri12SideFn (f : Fin 20) (k : Fin 3) : tri12Graph.Dart :=
  ⟨tri12CornerPair f k, List.contains_iff_mem.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tri12CornerPair_adj_bool f (List.mem_finRange f))
    k (List.mem_finRange k))⟩

private lemma tri12TgtSide_bool :
    ((List.finRange 20).all fun f ↦ (List.finRange 3).all fun k ↦
      (tri12CornerPair f k).2 == (tri12CornerPair f (finRotate 3 k)).1) = true := by decide

private lemma tri12CornerPair_tgt_side (f : Fin 20) (k : Fin 3) :
    (tri12CornerPair f k).2 = (tri12CornerPair f (finRotate 3 k)).1 :=
  (beq_iff_eq (α := Fin 12)).mp (List.all_eq_true.mp
    (List.all_eq_true.mp tri12TgtSide_bool f (List.mem_finRange f)) k (List.mem_finRange k))

private def tri12Complex : PolygonalComplex.{0, 0, 0} where
  graph := tri12Graph.toSerreGraph
  Face := Fin 20
  sides := fun _ ↦ 3
  sides_pos := fun _ ↦ by decide
  side := tri12SideFn
  tgt_side := tri12CornerPair_tgt_side

private def tri12FindCorner (u v : Fin 12) : Option (Fin 20 × Fin 3) :=
  ((List.finRange 20).flatMap fun f ↦ (List.finRange 3).map fun k ↦ (f, k)).find?
    fun p ↦ tri12CornerPair p.1 p.2 == (u, v)

private lemma tri12FindCorner_left_bool :
    ((List.finRange 20).all fun f ↦ (List.finRange 3).all fun k ↦
      let p := tri12CornerPair f k; tri12FindCorner p.1 p.2 == some (f, k)) = true := by decide

private lemma tri12FindCorner_right_bool :
    ((List.finRange 12).all fun u ↦ (tri12Nbrs u).all fun v ↦
      match tri12FindCorner u v with
      | some p => tri12CornerPair p.1 p.2 == (u, v)
      | none => false) = true := by decide

private lemma tri12FindCorner_right {u v : Fin 12} (h : tri12Graph.Adj u v) :
    ∃ fk : Fin 20 × Fin 3,
      tri12FindCorner u v = some fk ∧ tri12CornerPair fk.1 fk.2 = (u, v) := by
  have hv := List.all_eq_true.mp
    (List.all_eq_true.mp tri12FindCorner_right_bool u (List.mem_finRange u)) v h
  cases hfind : tri12FindCorner u v with
  | none => simp [hfind] at hv
  | some fk => simp only [hfind, beq_iff_eq] at hv; exact ⟨fk, rfl, hv⟩

private lemma tri12Complex_bijective_outgoing : Function.Bijective tri12Complex.outgoing := by
  let inv (d : tri12Graph.Dart) : tri12Complex.Corner :=
    match tri12FindCorner d.fst d.snd with
    | some p => ⟨(p.1 : tri12Complex.Face), p.2⟩
    | none => ⟨(0 : Fin 20), (0 : Fin 3)⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨(f : Fin 20), (k : Fin 3)⟩
    have hf := beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp tri12FindCorner_left_bool f (List.mem_finRange f))
      k (List.mem_finRange k))
    dsimp only [inv]; rw [tri12Complex.outgoing_def]
    change (match tri12FindCorner (tri12CornerPair f k).1 (tri12CornerPair f k).2 with
      | some p => (⟨(p.1 : tri12Complex.Face), p.2⟩ : tri12Complex.Corner)
      | none => ⟨(0 : Fin 20), (0 : Fin 3)⟩) = ⟨(f : tri12Complex.Face), k⟩
    rw [hf]
  · rintro ⟨⟨(u : Fin 12), (v : Fin 12)⟩, hadj⟩
    obtain ⟨⟨f, k⟩, hfind, hpair⟩ := tri12FindCorner_right hadj
    dsimp only [inv]
    change tri12Complex.outgoing (match tri12FindCorner u v with
      | some p => (⟨(p.1 : tri12Complex.Face), p.2⟩ : tri12Complex.Corner)
      | none => ⟨(0 : Fin 20), (0 : Fin 3)⟩) = ⟨(u, v), hadj⟩
    rw [hfind, tri12Complex.outgoing_def]; exact dart_eq_of_toProd hpair

private def tri12NextLinkPair (p : Fin 12 × Fin 12) : Fin 12 × Fin 12 :=
  match tri12FindCorner p.1 p.2 with
  | some (f, k) => let q := tri12CornerPair f ((finRotate 3).symm k); (q.2, q.1)
  | none => p

private def tri12BaseNeighbor (x : Fin 12) : Fin 12 := ![1, 0, 0, 0, 1, 0, 3, 3, 4, 6, 6, 7] x

private lemma tri12BaseNeighbor_adj_bool :
    ((List.finRange 12).all fun x ↦
      (tri12Nbrs x).contains (tri12BaseNeighbor x)) = true := by decide

private lemma tri12NextLinkPair_fst_bool :
    ((List.finRange 12).all fun u ↦ (tri12Nbrs u).all fun v ↦
      (tri12NextLinkPair (u, v)).1 == u) = true := by decide

private lemma tri12NextLinkPair_reach_bool :
    ((List.finRange 12).all fun u ↦ (tri12Nbrs u).all fun v ↦
      (List.finRange 6).any fun n ↦
        (tri12NextLinkPair^[n.1]) (u, tri12BaseNeighbor u) == (u, v)) = true := by decide

private lemma tri12Complex_sideCount_eq_one (d : tri12Complex.graph.E) :
    tri12Complex.sideCount d = 1 := by
  have _ : Finite tri12Complex.Face := inferInstanceAs (Finite (Fin 20))
  have _ : Finite tri12Complex.Corner := inferInstance
  rw [tri12Complex.sideCount_def]
  obtain ⟨c, hc⟩ := tri12Complex_bijective_outgoing.2 d
  have _ : Unique {y : tri12Complex.Corner // tri12Complex.outgoing y = d} :=
    ⟨⟨⟨c, hc⟩⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (tri12Complex_bijective_outgoing.1 (hy.trans hc.symm))⟩
  exact Nat.card_unique

private lemma tri12Complex_hasSurfaceLink (v : tri12Complex.graph.V) :
    tri12Complex.HasSurfaceLink v := by
  let x : Fin 12 := v
  have _ : Finite tri12Complex.Face := inferInstanceAs (Finite (Fin 20))
  have _ : Finite tri12Complex.Corner := inferInstance
  change tri12Complex.HasSurfaceLink x; rw [tri12Complex.hasSurfaceLink_iff]
  refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
    rw [tri12Complex.linkDegree_eq_sideCount_rev_add_sideCount,
      tri12Complex_sideCount_eq_one, tri12Complex_sideCount_eq_one]⟩
  have stepPair {p : Fin 12 × Fin 12} (hp : tri12Graph.Adj p.1 p.2) (hx : p.1 = x)
      (a : (tri12Complex.vertexLink x).V) (ha : a.1.toProd = p) :
      ∃ b : (tri12Complex.vertexLink x).V,
        b.1.toProd = tri12NextLinkPair p ∧ Nonempty ((tri12Complex.vertexLink x).Path a b) := by
    obtain ⟨⟨f, k⟩, hfind, hpair⟩ := tri12FindCorner_right hp
    let fc : tri12Complex.Face := f
    have hside : tri12Complex.side fc k = ⟨p, hp⟩ := dart_eq_of_toProd hpair
    have hnextEq : tri12NextLinkPair p =
        ((tri12Complex.side fc ((finRotate 3).symm k)).symm).toProd := by
      simp only [tri12NextLinkPair, hfind]; rfl
    have hfst : ((tri12Complex.side fc ((finRotate 3).symm k)).symm).fst = x := by
      have hp1 := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp
        tri12NextLinkPair_fst_bool p.1 (List.mem_finRange _)) p.2 hp)
      exact ((show ((tri12Complex.side fc ((finRotate 3).symm k)).symm).toProd.1 = p.1 from
        hnextEq ▸ hp1)).trans hx
    refine ⟨⟨(tri12Complex.side fc ((finRotate 3).symm k)).symm, hfst⟩, hnextEq.symm,
      tri12Complex.nonempty_vertexLink_path
        ⟨⟨fc, k⟩, (tri12Complex.src_outgoing ⟨fc, k⟩).symm.trans
          ((congrArg tri12Complex.graph.src (tri12Complex.outgoing_def ⟨fc, k⟩)).trans
            (by rw [hside]; exact hx))⟩
        ((dart_eq_of_toProd (ha.trans hpair.symm)).trans (tri12Complex.outgoing_def ⟨fc, k⟩).symm)
        (congrArg tri12Complex.graph.rev (tri12Complex.incoming_def ⟨fc, k⟩).symm)⟩
  let a₀ : (tri12Complex.vertexLink x).V := ⟨⟨(x, tri12BaseNeighbor x),
    List.contains_iff_mem.mp (List.all_eq_true.mp tri12BaseNeighbor_adj_bool x
      (List.mem_finRange x))⟩, rfl⟩
  have hiter : ∀ n : ℕ, ∃ b : (tri12Complex.vertexLink x).V,
      b.1.toProd = (tri12NextLinkPair^[n]) (x, tri12BaseNeighbor x) ∧
        Nonempty ((tri12Complex.vertexLink x).Path a₀ b) := by
    intro n; induction n with
    | zero => exact ⟨a₀, rfl, ⟨@Quiver.Path.nil _ (tri12Complex.vertexLink x).toQuiver a₀⟩⟩
    | succ n ih =>
      obtain ⟨b, hbProd, ⟨hbPath⟩⟩ := ih
      obtain ⟨c, hcProd, ⟨hcPath⟩⟩ := stepPair b.1.adj b.2 b rfl
      exact ⟨c, by rw [Function.iterate_succ_apply', ← hbProd]; exact hcProd,
        ⟨hbPath.comp hcPath⟩⟩
  refine ((tri12Complex.vertexLink x).connected_iff).2
    ⟨⟨a₀⟩, (tri12Complex.vertexLink x).preconnected_of_forall_nonempty_path a₀ fun b ↦ ?_⟩
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tri12NextLinkPair_reach_bool b.1.fst (List.mem_finRange _))
    b.1.snd b.1.adj)
  obtain ⟨c, hcProd, hcPath⟩ := hiter n.1; have hbeq := beq_iff_eq.mp hn
  rw [show b.1.toProd.1 = x from b.2] at hbeq
  exact (Subtype.ext (dart_eq_of_toProd
    (hcProd.trans (hbeq.trans (Prod.ext b.2.symm rfl))))) ▸ hcPath

private lemma tri12Graph_toSerreGraph_connected : tri12Graph.toSerreGraph.Connected := by
  let Γ := tri12Graph.toSerreGraph; let _ : Quiver Γ.V := Γ.toQuiver
  refine Γ.connected_iff.mpr ⟨⟨(0 : Fin 12)⟩,
    Γ.preconnected_of_forall_nonempty_path (0 : Fin 12) fun (v : Fin 12) ↦ ?_⟩
  let mk (a b : Fin 12) (h : b ∈ tri12Nbrs a) : Quiver.Path (V := Γ.V) a b :=
    (Γ.dart ⟨(a, b), h⟩).toPath
  match v with
  | 0 => exact ⟨.nil⟩ | 1 => exact ⟨mk 0 1 (by decide)⟩ | 2 => exact ⟨mk 0 2 (by decide)⟩
  | 3 => exact ⟨mk 0 3 (by decide)⟩ | 5 => exact ⟨mk 0 5 (by decide)⟩
  | 4 => exact ⟨(mk 0 1 (by decide)).comp (mk 1 4 (by decide))⟩
  | 6 => exact ⟨(mk 0 3 (by decide)).comp (mk 3 6 (by decide))⟩
  | 7 => exact ⟨(mk 0 3 (by decide)).comp (mk 3 7 (by decide))⟩
  | 8 => exact ⟨(mk 0 5 (by decide)).comp (mk 5 8 (by decide))⟩
  | 9  => exact ⟨((mk 0 3 (by decide)).comp (mk 3 6 (by decide))).comp (mk 6 9 (by decide))⟩
  | 10 => exact ⟨((mk 0 3 (by decide)).comp (mk 3 6 (by decide))).comp (mk 6 10 (by decide))⟩
  | 11 => exact ⟨((mk 0 5 (by decide)).comp (mk 5 8 (by decide))).comp (mk 8 11 (by decide))⟩

/-- The closed 2-cell planar triangulation embedding of `tri12Graph` with 20 consistently
oriented triangular faces (`Fin 20`). -/
def tri12SurfaceEmbedding : tri12Graph.SurfaceEmbedding.{0, 0} where
  Face := Fin 20
  sides := fun _ ↦ 3
  sides_pos := fun _ ↦ by decide
  side := tri12SideFn
  tgt_side := tri12CornerPair_tgt_side
  connected := tri12Graph_toSerreGraph_connected
  hasSurfaceLink := tri12Complex_hasSurfaceLink
  isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun d ↦ by
    have _ : Finite tri12Complex.Face := inferInstanceAs (Finite (Fin 20))
    have _ : Finite tri12Complex.Corner := inferInstance
    let d' : tri12Complex.graph.E := d; change tri12Complex.linkDegree d' = 2
    rw [tri12Complex.linkDegree_eq_sideCount_rev_add_sideCount,
      tri12Complex_sideCount_eq_one, tri12Complex_sideCount_eq_one]

/-- Every face of `tri12SurfaceEmbedding` has `3` sides. -/
@[simp, grind =]
theorem tri12SurfaceEmbedding_sides (f : tri12SurfaceEmbedding.Face) :
    tri12SurfaceEmbedding.sides f = 3 := (rfl)

private lemma mem_tri12FaceVerts_iff (g : Fin 20) (v : Fin 12) :
    v ∈ tri12FaceVerts g ↔ ∃ k : Fin 3, (tri12CornerPair g k).1 = v := by
  simp only [tri12FaceVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  · rintro ⟨k, rfl⟩; fin_cases k <;> simp

private lemma mem_image_tri12FaceVerts_iff {C : Type*} (c : Fin 12 → C) (g : Fin 20) (x : C) :
    x ∈ c '' tri12FaceVerts g ↔ ∃ k : Fin 3, c (tri12CornerPair g k).1 = x := by
  simp only [Set.mem_image, mem_tri12FaceVerts_iff]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, hx⟩ ↦ ⟨k, hx⟩, fun ⟨k, hk⟩ ↦ ⟨_, ⟨k, rfl⟩, hk⟩⟩

private lemma tri12SurfaceEmbedding_faceVertices_eq (f : tri12SurfaceEmbedding.Face) :
    tri12SurfaceEmbedding.faceVertices f = tri12FaceVerts f := by
  let g : Fin 20 := f; change tri12SurfaceEmbedding.faceVertices f = tri12FaceVerts g
  ext v; rw [tri12SurfaceEmbedding.mem_faceVertices_iff, mem_tri12FaceVerts_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast (tri12SurfaceEmbedding_sides f), hi⟩,
    fun ⟨k, hk⟩ ↦ ⟨k.cast (tri12SurfaceEmbedding_sides f).symm, hk⟩⟩

private lemma tri12Graph_adj_iff_corner_bool :
    ((List.finRange 12).all fun u ↦ (List.finRange 12).all fun v ↦
      (tri12Nbrs u).contains v ==
        (u != v && (List.finRange 20).any fun f ↦
          ((List.finRange 3).any fun i ↦ (tri12CornerPair f i).1 == u) &&
          ((List.finRange 3).any fun j ↦ (tri12CornerPair f j).1 == v))) = true := by decide

/-- Adjacency characterization for `tri12Graph` in terms of shared faces of
`tri12SurfaceEmbedding`. -/
@[simp, grind =]
theorem tri12Graph_adj_iff (u v : Fin 12) :
    tri12Graph.Adj u v ↔
      u ≠ v ∧ ∃ f : tri12SurfaceEmbedding.Face,
        u ∈ tri12SurfaceEmbedding.faceVertices f ∧ v ∈ tri12SurfaceEmbedding.faceVertices f := by
  have hbool : (tri12Nbrs u).contains v = true ↔
      (u != v && (List.finRange 20).any fun f ↦
        ((List.finRange 3).any fun i ↦ (tri12CornerPair f i).1 == u) &&
        ((List.finRange 3).any fun j ↦ (tri12CornerPair f j).1 == v)) = true := by
    rw [beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp
      tri12Graph_adj_iff_corner_bool u (List.mem_finRange u)) v (List.mem_finRange v))]
  simp only [List.contains_eq_mem, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
    List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at hbool
  change v ∈ tri12Nbrs u ↔ _; rw [hbool]; constructor
  · rintro ⟨hne, (g : Fin 20), ⟨i, hi⟩, ⟨j, hj⟩⟩; let f : tri12SurfaceEmbedding.Face := g
    exact ⟨hne, f, (tri12SurfaceEmbedding_faceVertices_eq f).symm ▸
      (mem_tri12FaceVerts_iff g u).mpr ⟨i, hi⟩,
      (tri12SurfaceEmbedding_faceVertices_eq f).symm ▸
      (mem_tri12FaceVerts_iff g v).mpr ⟨j, hj⟩⟩
  · rintro ⟨hne, (g : Fin 20), hu', hv'⟩; let f : tri12SurfaceEmbedding.Face := g
    rw [show tri12SurfaceEmbedding.faceVertices f = tri12FaceVerts g from
      tri12SurfaceEmbedding_faceVertices_eq f, mem_tri12FaceVerts_iff] at hu' hv'
    exact ⟨hne, g, hu', hv'⟩

private lemma tri12CornerPair_inj_bool :
    ((List.finRange 20).all fun f ↦ (List.finRange 3).all fun i ↦ (List.finRange 3).all fun j ↦
      if (tri12CornerPair f i).1 == (tri12CornerPair f j).1 then i == j else true) = true := by
  decide

/-- `tri12SurfaceEmbedding` is a planar triangulation (`V = 12`, `E = 30`, `F = 20`, Euler
characteristic `2`, genus `0`, and strong triangular faces). -/
theorem tri12SurfaceEmbedding_isPlanarTriangulation :
    tri12SurfaceEmbedding.IsPlanarTriangulation := by
  have hχ : tri12SurfaceEmbedding.eulerChar = 2 := by
    rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
    have hsum := tri12SurfaceEmbedding.sum_sides_eq_two_mul_edgeCard
    have hE : Nat.card tri12Graph.toSerreGraph.GeomEdge = 30 := by
      rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet]
      have h60 : (∑ᶠ f : tri12SurfaceEmbedding.Face, tri12SurfaceEmbedding.sides f) = 60 := by
        change (∑ᶠ _f : Fin 20, 3) = 60; rw [finsum_eq_sum_of_fintype]; decide
      omega
    change (Nat.card (Fin 12) : ℤ) -
      Nat.card tri12Graph.toSerreGraph.GeomEdge + Nat.card (Fin 20) = 2
    rw [Nat.card_fin 12, hE, Nat.card_fin 20]; decide
  have hstrong : tri12SurfaceEmbedding.IsStrong := by
    rw [SurfaceEmbedding.isStrong_iff]; rintro (f₀ : Fin 20)
    let f : tri12SurfaceEmbedding.Face := f₀; refine ⟨le_rfl, fun i j hij ↦ ?_⟩
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      tri12CornerPair_inj_bool f₀ (List.mem_finRange f₀))
      (i.cast (tri12SurfaceEmbedding_sides f)) (List.mem_finRange _))
      (j.cast (tri12SurfaceEmbedding_sides f)) (List.mem_finRange _)
    have heq : (tri12CornerPair f₀ (i.cast (tri12SurfaceEmbedding_sides f))).1 =
        (tri12CornerPair f₀ (j.cast (tri12SurfaceEmbedding_sides f))).1 := hij
    simp only [heq, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h3
    exact Fin.ext (congrArg Fin.val h3)
  rw [SurfaceEmbedding.isPlanarTriangulation_iff, SurfaceEmbedding.isTriangulation_iff']
  exact ⟨SurfaceEmbedding.isPlanar_of_eulerChar_eq_two hχ, hstrong, tri12SurfaceEmbedding_sides⟩

private def tri12FaceSubBool (f₁ f₂ : Fin 20) : Bool :=
  (List.finRange 3).all fun i ↦ (List.finRange 3).any fun j ↦
    (tri12CornerPair f₁ i).1 == (tri12CornerPair f₂ j).1

private lemma tri12FaceVerts_inj_lo_bool :
    ((List.finRange 10).all fun a ↦ (List.finRange 20).all fun b ↦
      a.1 == b.1 || !tri12FaceSubBool ⟨a.1, by omega⟩ b) = true := by decide

private lemma tri12FaceVerts_inj_hi_bool :
    ((List.finRange 10).all fun a ↦ (List.finRange 20).all fun b ↦
      (a.1 + 10) == b.1 || !tri12FaceSubBool ⟨a.1 + 10, by omega⟩ b) = true := by decide

/-- Distinct faces of `tri12SurfaceEmbedding` have distinct boundary vertex sets (so the
hyperedges of `tri12FaceHypergraph` correspond bijectively to the 20 faces). -/
theorem tri12SurfaceEmbedding_faceVertices_injective :
    Function.Injective tri12SurfaceEmbedding.faceVertices := by
  intro f₁ f₂ hf; let g₁ : Fin 20 := f₁; let g₂ : Fin 20 := f₂
  rw [tri12SurfaceEmbedding_faceVertices_eq f₁, tri12SurfaceEmbedding_faceVertices_eq f₂] at hf
  have hsub : tri12FaceSubBool g₁ g₂ = true := by
    rw [tri12FaceSubBool, List.all_eq_true]; intro i _
    obtain ⟨j, hj⟩ := (mem_tri12FaceVerts_iff g₂ _).mp
      (hf ▸ (mem_tri12FaceVerts_iff g₁ _).mpr ⟨i, rfl⟩)
    exact List.any_eq_true.mpr ⟨j, List.mem_finRange j, beq_iff_eq.mpr hj.symm⟩
  by_cases h10 : g₁.1 < 10
  · have hb := List.all_eq_true.mp (List.all_eq_true.mp tri12FaceVerts_inj_lo_bool
      ⟨g₁.1, h10⟩ (List.mem_finRange _)) g₂ (List.mem_finRange _)
    rw [show (⟨(⟨g₁.1, h10⟩ : Fin 10).1, by omega⟩ : Fin 20) = g₁ from rfl, hsub,
      Bool.not_true, Bool.or_false, beq_iff_eq] at hb; exact Fin.ext hb
  · let a : Fin 10 := ⟨g₁.1 - 10, by omega⟩
    have hb := List.all_eq_true.mp (List.all_eq_true.mp tri12FaceVerts_inj_hi_bool
      a (List.mem_finRange _)) g₂ (List.mem_finRange _)
    rw [show (⟨a.1 + 10, by omega⟩ : Fin 20) = g₁ from Fin.ext (by simp [a]; omega), hsub,
      Bool.not_true, Bool.or_false, beq_iff_eq] at hb
    exact Fin.ext (by simp [a] at hb; omega)

/-- The `3`-uniform face hypergraph of the 12-vertex planar triangulation
`tri12SurfaceEmbedding`. -/
def tri12FaceHypergraph : Hypergraph (Fin 12) := tri12SurfaceEmbedding.faceHypergraph

/-- Definitional unfolding of `tri12FaceHypergraph`. -/
lemma tri12FaceHypergraph_def :
    tri12FaceHypergraph = tri12SurfaceEmbedding.faceHypergraph := (rfl)

private lemma tri12FaceHypergraph_edgeSet_eq :
    tri12FaceHypergraph.edgeSet = Set.range tri12FaceVerts := by
  ext e
  rw [tri12FaceHypergraph_def, SurfaceEmbedding.mem_faceHypergraph_edgeSet_iff, Set.mem_range]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, (tri12SurfaceEmbedding_faceVertices_eq f).symm.trans hf⟩,
    fun ⟨(g : Fin 20), hg⟩ ↦ let f : tri12SurfaceEmbedding.Face := g
      ⟨f, (tri12SurfaceEmbedding_faceVertices_eq f).trans hg⟩⟩

private lemma tri12FaceVerts_ncard (g : Fin 20) : (tri12FaceVerts g).ncard = 3 := by
  let f : tri12SurfaceEmbedding.Face := g
  rw [← tri12SurfaceEmbedding_faceVertices_eq f,
    tri12SurfaceEmbedding_isPlanarTriangulation.isTriangulation.isStrong.ncard_faceVertices,
    tri12SurfaceEmbedding_sides]

/-- `tri12FaceHypergraph` is `3`-uniform. -/
theorem tri12FaceHypergraph_isUniform : tri12FaceHypergraph.IsUniform 3 :=
  tri12SurfaceEmbedding_isPlanarTriangulation.isUniform_faceHypergraph

/-- `tri12FaceHypergraph` has order `12`. -/
@[simp, grind =]
theorem tri12FaceHypergraph_order : tri12FaceHypergraph.order = 12 :=
  (tri12SurfaceEmbedding.faceHypergraph_order).trans (Nat.card_fin 12)

/-- `tri12FaceHypergraph` has size `20` (20 hyperedges). -/
@[simp, grind =]
theorem tri12FaceHypergraph_size : tri12FaceHypergraph.size = 20 :=
  (tri12SurfaceEmbedding.faceHypergraph_size_of_injective
    tri12SurfaceEmbedding_faceVertices_injective).trans (Nat.card_fin 20)

private lemma tri12FaceHypergraph_isRainbow_iff_fin {C : Type*} (c : Fin 12 → C) :
    tri12FaceHypergraph.IsRainbowColoring c ↔
      ∀ f : Fin 20, ∀ i j : Fin 3, i ≠ j →
        c (tri12CornerPair f i).1 ≠ c (tri12CornerPair f j).1 := by
  rw [Hypergraph.isRainbowColoring_iff, tri12FaceHypergraph_edgeSet_eq]; constructor
  · intro hc f i j hij heq
    have hveq : (tri12CornerPair f i).1 = (tri12CornerPair f j).1 :=
      hc _ ⟨f, rfl⟩ ((mem_tri12FaceVerts_iff f _).mpr ⟨i, rfl⟩)
        ((mem_tri12FaceVerts_iff f _).mpr ⟨j, rfl⟩) heq
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      tri12CornerPair_inj_bool f (List.mem_finRange f)) i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simp only [hveq, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h3; exact hij h3
  · rintro h _ ⟨f, rfl⟩ u hu v hv heq
    rw [mem_tri12FaceVerts_iff] at hu hv; obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    exact if hij : i = j then hij ▸ rfl else absurd heq (h f i j hij)

/-! ### Complete 3-Coloring, Complete 6-Coloring, and Exact Invariants `χ = 3`, `ψ = 6` -/

/-- Explicit complete `3`-coloring of `tri12FaceHypergraph` (shifted by `-1` from Figure
`12-face-hypergraph-c3.pdf`): `{1,5,7,9} ↦ 0`, `{0,4,6,11} ↦ 1`, `{2,3,8,10} ↦ 2`. -/
def tri12Coloring3 : Fin 12 → Fin 3 := ![1, 0, 2, 2, 1, 0, 1, 0, 2, 0, 2, 1]

/-- Definitional unfolding of `tri12Coloring3`. -/
lemma tri12Coloring3_def : tri12Coloring3 = ![1, 0, 2, 2, 1, 0, 1, 0, 2, 0, 2, 1] := (rfl)

private def tri12IsRainbowBool {C : Type*} [BEq C] (c : Fin 12 → C) : Bool :=
  (List.finRange 20).all fun f ↦ (List.finRange 3).all fun i ↦ (List.finRange 3).all fun j ↦
    if i == j then true else c (tri12CornerPair f i).1 != c (tri12CornerPair f j).1

private lemma tri12_isRainbow_of_bool {C : Type*} [BEq C] [LawfulBEq C] {c : Fin 12 → C}
    (h : tri12IsRainbowBool c = true) : tri12FaceHypergraph.IsRainbowColoring c := by
  rw [tri12FaceHypergraph_isRainbow_iff_fin]; intro f i j hij
  simpa [hij] using List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h f (List.mem_finRange f)) i (List.mem_finRange i)) j
    (List.mem_finRange j)

private lemma tri12_surjective_of_bool {t : ℕ} {c : Fin 12 → Fin t}
    (h : ((List.finRange t).all fun a ↦ (List.finRange 12).any fun v ↦ c v == a) = true) :
    Function.Surjective c := fun a ↦ by
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a))
  exact ⟨v, beq_iff_eq.mp hv⟩

/-- `tri12Coloring3` is a complete `3`-coloring of `tri12FaceHypergraph`. -/
theorem tri12Coloring3_isCompleteColoring :
    tri12FaceHypergraph.IsCompleteColoring 3 3 tri12Coloring3 := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin
    tri12SurfaceEmbedding.faceHypergraph_vertexSet (tri12_surjective_of_bool (by decide))
    (tri12_isRainbow_of_bool (by decide)) fun _ _ ↦
      ⟨tri12FaceVerts 0, tri12FaceHypergraph_edgeSet_eq ▸ ⟨0, rfl⟩, fun a _ ↦ ?_⟩
  rw [tri12Coloring3_def, mem_image_tri12FaceVerts_iff]
  fin_cases a <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]

/-- `tri12FaceHypergraph` is `3`-rainbow-colorable. -/
theorem tri12FaceHypergraph_isKRainbowColorable : tri12FaceHypergraph.IsKRainbowColorable 3 :=
  tri12Coloring3_isCompleteColoring.isKRainbowColorable

/-- `tri12FaceHypergraph` admits a complete `3`-coloring. -/
theorem tri12FaceHypergraph_hasCompleteColoring_three :
    tri12FaceHypergraph.HasCompleteColoring 3 3 :=
  Hypergraph.hasCompleteColoring_of_isCompleteColoring tri12Coloring3_isCompleteColoring

/-- The strong chromatic number of `tri12FaceHypergraph` is `3`. -/
@[simp, grind =]
theorem tri12FaceHypergraph_strongChromaticNumber :
    tri12FaceHypergraph.strongChromaticNumber = 3 :=
  le_antisymm tri12Coloring3_isCompleteColoring.strongChromaticNumber_le
    (tri12FaceHypergraph_isUniform.le_strongChromaticNumber Set.finite_univ
      ⟨tri12FaceVerts 0, tri12FaceHypergraph_edgeSet_eq ▸ ⟨0, rfl⟩⟩)

/-- Explicit complete `6`-coloring of `tri12FaceHypergraph` (shifted by `-1` from Figure
`12-face-hypergraph-c6.pdf`): `{1,8} ↦ 0`, `{0,7} ↦ 1`, `{2,6} ↦ 2`, `{5,11} ↦ 3`, `{4,10} ↦ 4`,
`{3,9} ↦ 5`. -/
def tri12Coloring6 : Fin 12 → Fin 6 := ![1, 0, 2, 5, 4, 3, 2, 1, 0, 5, 4, 3]

/-- Definitional unfolding of `tri12Coloring6`. -/
lemma tri12Coloring6_def : tri12Coloring6 = ![1, 0, 2, 5, 4, 3, 2, 1, 0, 5, 4, 3] := (rfl)

private lemma tri12Coloring6_covers_bool :
    ((List.finRange 6).all fun a ↦ (List.finRange 6).all fun b ↦ (List.finRange 6).all fun d ↦
      if a == b || a == d || b == d then true else
        (List.finRange 20).any fun f ↦
          let c6 : Fin 12 → Fin 6 := ![1, 0, 2, 5, 4, 3, 2, 1, 0, 5, 4, 3]
          ((List.finRange 3).any fun i ↦ c6 (tri12CornerPair f i).1 == a) &&
          ((List.finRange 3).any fun j ↦ c6 (tri12CornerPair f j).1 == b) &&
          ((List.finRange 3).any fun k ↦ c6 (tri12CornerPair f k).1 == d)) = true := by decide

/-- `tri12Coloring6` is a complete `6`-coloring of `tri12FaceHypergraph`. -/
theorem tri12Coloring6_isCompleteColoring :
    tri12FaceHypergraph.IsCompleteColoring 3 6 tri12Coloring6 := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin
    tri12SurfaceEmbedding.faceHypergraph_vertexSet (tri12_surjective_of_bool (by decide))
    (tri12_isRainbow_of_bool (by decide)) fun s hs ↦ ?_
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hs
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tri12Coloring6_covers_bool a (List.mem_finRange a))
    b (List.mem_finRange b)) d (List.mem_finRange d)
  simp only [beq_false_of_ne hab, beq_false_of_ne had, beq_false_of_ne hbd, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨f, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩, ⟨k, hk⟩⟩ := h3
  refine ⟨tri12FaceVerts f, tri12FaceHypergraph_edgeSet_eq ▸ ⟨f, rfl⟩, fun x hx ↦ ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx; rw [tri12Coloring6_def, mem_image_tri12FaceVerts_iff]
  rcases hx with rfl | rfl | rfl <;> [exact ⟨i, hi⟩; exact ⟨j, hj⟩; exact ⟨k, hk⟩]

/-- `tri12FaceHypergraph` admits a complete `6`-coloring. -/
theorem tri12FaceHypergraph_hasCompleteColoring_six :
    tri12FaceHypergraph.HasCompleteColoring 3 6 :=
  Hypergraph.hasCompleteColoring_of_isCompleteColoring tri12Coloring6_isCompleteColoring

/-- The achromatic number of `tri12FaceHypergraph` at uniformity `3` is `6`. -/
@[simp, grind =]
theorem tri12FaceHypergraph_achromaticNumber :
    tri12FaceHypergraph.achromaticNumber 3 = 6 := by
  refine le_antisymm (tri12FaceHypergraph_isUniform.achromaticNumber_le_of_size_lt_choose
    (Hypergraph.finite_edgeSet_of_finite_vertexSet Set.finite_univ) ?_)
    (Hypergraph.le_achromaticNumber Set.finite_univ tri12FaceHypergraph_hasCompleteColoring_six)
  rw [tri12FaceHypergraph_size]; decide

/-! ### Structural Octahedron Lemma and Absence of a Complete 5-Coloring -/

/-- The octahedral graph $K_{2,2,2}$ on `Fin 6`, with three antipodal pairs `{0, 3}`, `{1, 4}`,
and `{2, 5}`. -/
def octGraph : SimpleGraph (Fin 6) where
  Adj u v := u.1 % 3 ≠ v.1 % 3
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of `octGraph`. -/
lemma octGraph_def :
    octGraph = { Adj := fun u v : Fin 6 ↦ u.1 % 3 ≠ v.1 % 3
                 symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h rfl⟩ } := (rfl)

/-- Characterization of adjacency in the octahedral graph `octGraph`. -/
@[simp, grind =]
theorem octGraph_adj (u v : Fin 6) : octGraph.Adj u v ↔ u.1 % 3 ≠ v.1 % 3 := (Iff.rfl)

/-- Structural octahedron pair lemma (Section 4): in any proper vertex coloring `c` of the
octahedron `octGraph`, every pair of distinct colors `{a, b}` appears in at most two distinct
color triads across the triangular faces (`3`-cliques) of `octGraph`. -/
theorem octahedron_pair_le_two {C : Type*} (c : Fin 6 → C)
    (hc : ∀ ⦃u v : Fin 6⦄, octGraph.Adj u v → c u ≠ c v) (a b : C) (hab : a ≠ b) :
    ({T : Set C | ∃ F : Finset (Fin 6), octGraph.IsNClique 3 F ∧
      T = c '' (F : Set (Fin 6)) ∧ a ∈ T ∧ b ∈ T}).ncard ≤ 2 := by
  classical
  let S : Set (Set C) :=
    {T : Set C | ∃ F : Finset (Fin 6), octGraph.IsNClique 3 F ∧
      T = c '' (F : Set (Fin 6)) ∧ a ∈ T ∧ b ∈ T}
  have empty_of (h : ∀ F : Finset (Fin 6), octGraph.IsNClique 3 F →
      ¬ (a ∈ c '' (F : Set (Fin 6)) ∧ b ∈ c '' (F : Set (Fin 6)))) : S.ncard ≤ 2 := by
    have hs : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨F, hF, hT, haT, hbT⟩ ↦
      h F hF ⟨hT ▸ haT, hT ▸ hbT⟩
    simp [S, hs]
  by_cases ha : ∃ u₀ : Fin 6, c u₀ = a
  swap; · exact empty_of fun _ _ ⟨⟨u, _, hu⟩, _⟩ ↦ ha ⟨u, hu⟩
  by_cases hb : ∃ v₀ : Fin 6, c v₀ = b
  swap; · exact empty_of fun _ _ ⟨_, ⟨v, _, hv⟩⟩ ↦ hb ⟨v, hv⟩
  obtain ⟨u₀, hu₀⟩ := ha; obtain ⟨v₀, hv₀⟩ := hb
  have modEq {x w₀ : Fin 6} (hw : c w₀ = c x) : x.1 % 3 = w₀.1 % 3 := by
    by_contra hne; exact hc ((octGraph_adj x w₀).mpr hne) hw.symm
  by_cases hmod : u₀.1 % 3 = v₀.1 % 3
  · refine empty_of fun F hF ⟨⟨x, hxF, hx⟩, ⟨y, hyF, hy⟩⟩ ↦ ?_
    exact (octGraph_adj x y).mp (hF.1 hxF hyF fun heq ↦ hab (hx.symm.trans (heq ▸ hy)))
      ((modEq (hu₀.trans hx.symm)).trans (hmod.trans (modEq (hv₀.trans hy.symm)).symm))
  · let k : ℕ := 3 - u₀.1 % 3 - v₀.1 % 3
    let p₁ : Fin 6 := ⟨k, by omega⟩; let p₂ : Fin 6 := ⟨k + 3, by omega⟩
    have hsub : S ⊆ ({({a, b, c p₁} : Set C), ({a, b, c p₂} : Set C)} : Set (Set C)) := by
      rintro T ⟨F, hF, hT, haT, hbT⟩
      rw [hT] at haT hbT; obtain ⟨x, hxF, hx⟩ := haT; obtain ⟨y, hyF, hy⟩ := hbT
      have hxy : x ≠ y := fun heq ↦ hab (hx.symm.trans (heq ▸ hy))
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (show ((F.erase x).erase y).card = 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyF⟩),
          Finset.card_erase_of_mem hxF, hF.2])
      have hz_mem : z ∈ (F.erase x).erase y := hz_eq ▸ Finset.mem_singleton_self z
      have hzy := (Finset.mem_erase.mp hz_mem).1
      have hzx := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).1
      have hzF := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2
      have hzm1 : z.1 % 3 ≠ u₀.1 % 3 :=
        modEq (hu₀.trans hx.symm) ▸ (octGraph_adj z x).mp (hF.1 hzF hxF hzx)
      have hzm2 : z.1 % 3 ≠ v₀.1 % 3 :=
        modEq (hv₀.trans hy.symm) ▸ (octGraph_adj z y).mp (hF.1 hzF hyF hzy)
      have hzp : z = p₁ ∨ z = p₂ := by
        rcases Nat.lt_or_ge z.1 3 with h3 | h3
        · exact Or.inl (Fin.ext (by simp [p₁, k]; omega))
        · exact Or.inr (Fin.ext (by simp [p₂, k]; omega))
      have hF_eq : F = {x, y, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hwF ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
        by_cases hwx : w = x; · exact Or.inl hwx
        · by_cases hwy : w = y; · exact Or.inr (Or.inl hwy)
          · exact Or.inr (Or.inr (Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_erase.mpr
              ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hwF⟩⟩)))
      have hTc : T = {a, b, c z} := by rw [hT, hF_eq]; ext q; simp [hx, hy]
      rcases hzp with rfl | rfl <;> simp [hTc]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))

private lemma exists_perm_fin5_triple (a b d : Fin 5) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 ∧ σ d = 2 := by
  let σ₁ := Equiv.swap a (0 : Fin 5); have h1a : σ₁ a = 0 := Equiv.swap_apply_left a 0
  have h1b0 : σ₁ b ≠ 0 := by rw [← h1a]; exact σ₁.injective.ne hab.symm
  let σ₂ := Equiv.swap (σ₁ b) (1 : Fin 5)
  have h2a : σ₂ (σ₁ a) = 0 := by rw [h1a, Equiv.swap_apply_of_ne_of_ne h1b0.symm (by decide)]
  have h2b : σ₂ (σ₁ b) = 1 := Equiv.swap_apply_left (σ₁ b) 1
  have h2d0 : σ₂ (σ₁ d) ≠ 0 := by rw [← h2a]; exact σ₂.injective.ne (σ₁.injective.ne had.symm)
  have h2d1 : σ₂ (σ₁ d) ≠ 1 := by rw [← h2b]; exact σ₂.injective.ne (σ₁.injective.ne hbd.symm)
  let σ₃ := Equiv.swap (σ₂ (σ₁ d)) (2 : Fin 5)
  exact ⟨σ₁.trans (σ₂.trans σ₃),
    by rw [Equiv.trans_apply, Equiv.trans_apply, h2a]
       exact Equiv.swap_apply_of_ne_of_ne h2d0.symm (by decide),
    by rw [Equiv.trans_apply, Equiv.trans_apply, h2b]
       exact Equiv.swap_apply_of_ne_of_ne h2d1.symm (by decide),
    by simp [σ₃]⟩

private def tri12InnerVal (c9 c10 c11 : Fin 5) (v : Fin 12) : Fin 5 :=
  ![0, 0, 0, 0, 0, 0, 2, 1, 0, c9, c10, c11] v

private def tri12InnerProper (c9 c10 c11 : Fin 5) : Bool :=
  let val := tri12InnerVal c9 c10 c11
  (List.finRange 7).all fun idx ↦
    let f : Fin 20 := ⟨idx.1 + 13, by omega⟩
    let u := val (tri12CornerPair f 0).1; let v := val (tri12CornerPair f 1).1
    let w := val (tri12CornerPair f 2).1; u != v && u != w && v != w

private def tri12CanonicalSixList : List (Fin 5 × Fin 5 × Fin 5) :=
  [(1, 3, 4), (1, 4, 3), (3, 0, 4), (3, 4, 2), (4, 0, 3), (4, 3, 2)]

private def tri12ValidSevenList : List (Fin 5 × Fin 5 × Fin 5) :=
  [(1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 3, 2)] ++ [(1, 4, 2), (3, 0, 2), (4, 0, 2)]

private lemma tri12InnerProper_split_bool :
    ((List.finRange 5).all fun a ↦ (List.finRange 5).all fun b ↦ (List.finRange 5).all fun d ↦
      if tri12InnerProper a b d then
        tri12CanonicalSixList.contains (a, b, d) || tri12ValidSevenList.contains (a, b, d)
      else true) = true := by decide

private def tri12FaceTriadBool (val : Fin 12 → Fin 5) (f : Fin 20) (a b c : Fin 5) : Bool :=
  let u := val (tri12CornerPair f 0).1; let v := val (tri12CornerPair f 1).1
  let w := val (tri12CornerPair f 2).1
  (u == a || v == a || w == a) && (u == b || v == b || w == b) && (u == c || v == c || w == c)

private lemma subset_image_tri12FaceVerts_iff (val : Fin 12 → Fin 5) (f : Fin 20)
    (a b d : Fin 5) :
    ({a, b, d} : Set (Fin 5)) ⊆ val '' tri12FaceVerts f ↔
      tri12FaceTriadBool val f a b d = true := by
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, mem_image_tri12FaceVerts_iff,
    tri12FaceTriadBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  have ex3 (x : Fin 5) :
      (∃ k : Fin 3, val (tri12CornerPair f k).1 = x) ↔
      val (tri12CornerPair f 0).1 = x ∨ val (tri12CornerPair f 1).1 = x ∨
      val (tri12CornerPair f 2).1 = x := by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
    · fin_cases k <;> [exact Or.inl hk; exact Or.inr (Or.inl hk); exact Or.inr (Or.inr hk)]
    · rintro (h | h | h) <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
  rw [ex3 a, ex3 b, ex3 d]; tauto

private def tri12InnerRecolorMap : Fin 5 × Fin 5 × Fin 5 → Fin 5 × Fin 5 × Fin 5
  | (1, 0, 2) => (3, 0, 4) | (1, 0, 3) => (4, 0, 3) | (1, 0, 4) => (3, 0, 4)
  | (1, 3, 2) => (4, 3, 2) | (1, 4, 2) => (3, 4, 2) | (3, 0, 2) => (3, 0, 4)
  | (4, 0, 2) => (4, 0, 3) | t => t

private def tri12InnerRecolorPred (t : Fin 5 × Fin 5 × Fin 5) : Bool :=
  let t' := tri12InnerRecolorMap t
  let v1 := tri12InnerVal t.1 t.2.1 t.2.2
  let v2 := tri12InnerVal t'.1 t'.2.1 t'.2.2
  tri12InnerProper t'.1 t'.2.1 t'.2.2 && tri12CanonicalSixList.contains t' &&
    (t'.1 == 3 || t'.2.1 == 3 || t'.2.2 == 3) &&
    (t'.1 == 4 || t'.2.1 == 4 || t'.2.2 == 4) &&
    (List.finRange 7).all (fun idx ↦
      let f : Fin 20 := ⟨idx.1 + 13, by omega⟩
      (List.finRange 7).any (fun idx' ↦
        tri12FaceTriadBool v2 ⟨idx'.1 + 13, by omega⟩
          (v1 (tri12CornerPair f 0).1) (v1 (tri12CornerPair f 1).1)
          (v1 (tri12CornerPair f 2).1)))

private lemma tri12InnerRecolorMap_ok_A :
    ([(1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 3, 2)] : List _).all tri12InnerRecolorPred = true := by
  decide

private lemma tri12InnerRecolorMap_ok_B :
    ([(1, 4, 2), (3, 0, 2), (4, 0, 2)] : List _).all tri12InnerRecolorPred = true := by
  decide

private lemma tri12InnerRecolorMap_ok :
    tri12ValidSevenList.all tri12InnerRecolorPred = true := by
  rw [tri12ValidSevenList, List.all_append, tri12InnerRecolorMap_ok_A, tri12InnerRecolorMap_ok_B]
  rfl

private lemma tri12_lt9_of_lt13_bool :
    ((List.finRange 13).all fun idx ↦ (List.finRange 3).all fun k ↦
      decide ((tri12CornerPair ⟨idx.1, by omega⟩ k).1.1 < 9)) = true := by decide

private lemma tri12_lt9_noninner {f : Fin 20} (hf : f.1 < 13) (k : Fin 3) :
    (tri12CornerPair f k).1.1 < 9 :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    tri12_lt9_of_lt13_bool ⟨f.1, hf⟩ (List.mem_finRange _)) k (List.mem_finRange k))

private lemma tri12_ge6_of_ge13_bool :
    ((List.finRange 7).all fun idx ↦ (List.finRange 3).all fun k ↦
      decide (6 ≤ (tri12CornerPair ⟨idx.1 + 13, by omega⟩ k).1.1)) = true := by decide

private lemma tri12_ge3_of_ge7_bool :
    ((List.finRange 13).all fun idx ↦ (List.finRange 3).all fun k ↦
      decide (3 ≤ (tri12CornerPair ⟨idx.1 + 7, by omega⟩ k).1.1)) = true := by decide

private lemma tri12InnerVal_eq_of_ge6 {d : Fin 12 → Fin 5}
    (hd8 : d 8 = 0) (hd7 : d 7 = 1) (hd6 : d 6 = 2) (idx : Fin 7) (k : Fin 3) :
    tri12InnerVal (d 9) (d 10) (d 11) (tri12CornerPair ⟨idx.1 + 13, by omega⟩ k).1 =
      d (tri12CornerPair ⟨idx.1 + 13, by omega⟩ k).1 := by
  have hge := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tri12_ge6_of_ge13_bool
    idx (List.mem_finRange idx)) k (List.mem_finRange k))
  generalize (tri12CornerPair ⟨idx.1 + 13, by omega⟩ k).1 = v at hge ⊢
  fin_cases v <;> (try exact absurd hge (by decide)) <;> simp [tri12InnerVal, hd6, hd7, hd8]

private lemma tri12_image_eq_univ {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c) :
    c '' tri12FaceHypergraph.vertexSet = Set.univ := by
  have hnc : (c '' tri12FaceHypergraph.vertexSet).ncard = 5 := by
    rw [Set.ncard_def, hc.1, ENat.toNat_natCast]
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hnc]) Set.finite_univ

private lemma tri12_cov_finset {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c) {S : Finset (Fin 5)} (hS : S.card = 3) :
    ∃ g : Fin 20, (S : Set (Fin 5)) = c '' tri12FaceVerts g := by
  have hsub : (S : Set (Fin 5)) ⊆ c '' tri12FaceHypergraph.vertexSet :=
    tri12_image_eq_univ hc ▸ Set.subset_univ _
  have hsnc : (S : Set (Fin 5)).ncard = 3 := by rw [Set.ncard_coe_finset, hS]
  obtain ⟨e, he, hce⟩ := hc.2.2 S hsub S.finite_toSet hsnc
  rw [tri12FaceHypergraph_edgeSet_eq] at he; obtain ⟨g, rfl⟩ := he
  have hcard_g : (c '' tri12FaceVerts g).ncard = 3 := by
    rw [(hc.2.1 _ (tri12FaceHypergraph_edgeSet_eq ▸ ⟨g, rfl⟩)).ncard_image,
      tri12FaceVerts_ncard g]
  exact ⟨g, Set.eq_of_subset_of_ncard_le hce (by rw [hsnc, hcard_g]) ((Set.toFinite _).image c)⟩

private def tri12SubstInner (c : Fin 12 → Fin 5) (t : Fin 5 × Fin 5 × Fin 5)
    (v : Fin 12) : Fin 5 :=
  if v.1 = 9 then t.1 else if v.1 = 10 then t.2.1 else if v.1 = 11 then t.2.2 else c v

private lemma tri12FaceTriadBool_inner_eq {d : Fin 12 → Fin 5}
    (hd8 : d 8 = 0) (hd7 : d 7 = 1) (hd6 : d 6 = 2) (idx : Fin 7) (a b e : Fin 5) :
    tri12FaceTriadBool (tri12InnerVal (d 9) (d 10) (d 11)) ⟨idx.1 + 13, by omega⟩ a b e =
      tri12FaceTriadBool d ⟨idx.1 + 13, by omega⟩ a b e := by
  simp only [tri12FaceTriadBool, tri12InnerVal_eq_of_ge6 hd8 hd7 hd6]

private lemma tri12InnerRecolorPred_spec {t : Fin 5 × Fin 5 × Fin 5}
    (h : tri12InnerRecolorPred t = true) :
    let t' := tri12InnerRecolorMap t
    tri12InnerProper t'.1 t'.2.1 t'.2.2 = true ∧ t' ∈ tri12CanonicalSixList ∧
    (t'.1 = 3 ∨ t'.2.1 = 3 ∨ t'.2.2 = 3) ∧
    (t'.1 = 4 ∨ t'.2.1 = 4 ∨ t'.2.2 = 4) ∧
    ∀ idx : Fin 7, ∃ idx' : Fin 7,
      tri12FaceTriadBool (tri12InnerVal t'.1 t'.2.1 t'.2.2) ⟨idx'.1 + 13, by omega⟩
        (tri12InnerVal t.1 t.2.1 t.2.2 (tri12CornerPair ⟨idx.1 + 13, by omega⟩ 0).1)
        (tri12InnerVal t.1 t.2.1 t.2.2 (tri12CornerPair ⟨idx.1 + 13, by omega⟩ 1).1)
        (tri12InnerVal t.1 t.2.1 t.2.2 (tri12CornerPair ⟨idx.1 + 13, by omega⟩ 2).1) = true := by
  simp only [tri12InnerRecolorPred, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    Bool.or_eq_true, or_assoc, beq_iff_eq, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    forall_true_left, true_and] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma recolor_inner_both_three_four {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c)
    (h8 : c 8 = 0) (h7 : c 7 = 1) (h6 : c 6 = 2) :
    ∃ c' : Fin 12 → Fin 5,
      tri12FaceHypergraph.IsCompleteColoring 3 5 c' ∧
      c' 8 = 0 ∧ c' 7 = 1 ∧ c' 6 = 2 ∧
      (c' 9, c' 10, c' 11) ∈ tri12CanonicalSixList := by
  have hrain := (tri12FaceHypergraph_isRainbow_iff_fin c).mp hc.2.1
  have hin : tri12InnerProper (c 9) (c 10) (c 11) = true := by
    rw [tri12InnerProper, List.all_eq_true]; intro idx _
    have h01 := hrain ⟨idx.1 + 13, by omega⟩ 0 1 (by decide)
    have h02 := hrain ⟨idx.1 + 13, by omega⟩ 0 2 (by decide)
    have h12 := hrain ⟨idx.1 + 13, by omega⟩ 1 2 (by decide)
    rw [← tri12InnerVal_eq_of_ge6 h8 h7 h6 idx 0] at h01 h02
    rw [← tri12InnerVal_eq_of_ge6 h8 h7 h6 idx 1] at h01 h12
    rw [← tri12InnerVal_eq_of_ge6 h8 h7 h6 idx 2] at h02 h12
    simp [h01, h02, h12]
  have hsplit := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    tri12InnerProper_split_bool (c 9) (List.mem_finRange _))
    (c 10) (List.mem_finRange _)) (c 11) (List.mem_finRange _)
  simp only [hin, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hsplit
  rcases hsplit with hsix | hseven
  · exact ⟨c, hc, h8, h7, h6, hsix⟩
  · obtain ⟨hprop', hmem6, hhas3, hhas4, hcov⟩ := tri12InnerRecolorPred_spec
      (List.all_eq_true.mp tri12InnerRecolorMap_ok (c 9, c 10, c 11) hseven)
    let t' := tri12InnerRecolorMap (c 9, c 10, c 11); let c' := tri12SubstInner c t'
    have hc'8 : c' 8 = 0 := h8; have hc'7 : c' 7 = 1 := h7; have hc'6 : c' 6 = 2 := h6
    have hc'9 : c' 9 = t'.1 := rfl; have hc'10 : c' 10 = t'.2.1 := rfl
    have hc'11 : c' 11 = t'.2.2 := rfl
    have hc'surj : Function.Surjective c' := fun y ↦ by
      fin_cases y <;> [exact ⟨8, hc'8⟩; exact ⟨7, hc'7⟩; exact ⟨6, hc'6⟩;
        (rcases hhas3 with h | h | h <;> [exact ⟨9, h⟩; exact ⟨10, h⟩; exact ⟨11, h⟩]);
        (rcases hhas4 with h | h | h <;> [exact ⟨9, h⟩; exact ⟨10, h⟩; exact ⟨11, h⟩])]
    have h_ag : ∀ f : Fin 20, f.1 < 13 → ∀ k : Fin 3,
        c' (tri12CornerPair f k).1 = c (tri12CornerPair f k).1 := fun f hf k ↦ by
      have hlt := tri12_lt9_noninner hf k
      simp only [c', tri12SubstInner, show (tri12CornerPair f k).1.1 ≠ 9 by omega,
        show (tri12CornerPair f k).1.1 ≠ 10 by omega,
        show (tri12CornerPair f k).1.1 ≠ 11 by omega, ↓reduceIte]
    have hc'rain : tri12FaceHypergraph.IsRainbowColoring c' := by
      rw [tri12FaceHypergraph_isRainbow_iff_fin]; intro f i j hij
      by_cases hf : f.1 < 13
      · rw [h_ag f hf i, h_ag f hf j]; exact hrain f i j hij
      · let idx : Fin 7 := ⟨f.1 - 13, by omega⟩
        have hrow := List.all_eq_true.mp hprop' idx (List.mem_finRange idx)
        simp only [Bool.and_eq_true, bne_iff_ne] at hrow
        rw [← (Fin.ext (by simp [idx]; omega) : (⟨idx.1 + 13, by omega⟩ : Fin 20) = f),
          ← tri12InnerVal_eq_of_ge6 hc'8 hc'7 hc'6 idx i,
          ← tri12InnerVal_eq_of_ge6 hc'8 hc'7 hc'6 idx j, hc'9, hc'10, hc'11]
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
        | 0, 1 => exact hrow.1.1 | 1, 0 => exact hrow.1.1.symm
        | 0, 2 => exact hrow.1.2 | 2, 0 => exact hrow.1.2.symm
        | 1, 2 => exact hrow.2   | 2, 1 => exact hrow.2.symm
    have hc'comp : tri12FaceHypergraph.IsCompleteColoring 3 5 c' := by
      refine Hypergraph.isCompleteColoring_of_surjective_fin
        tri12SurfaceEmbedding.faceHypergraph_vertexSet hc'surj hc'rain fun s hs ↦ ?_
      obtain ⟨g, hsg⟩ := tri12_cov_finset hc hs
      by_cases hf : g.1 < 13
      · refine ⟨tri12FaceVerts g, tri12FaceHypergraph_edgeSet_eq ▸ ⟨g, rfl⟩, fun y hy ↦ ?_⟩
        rw [hsg] at hy; obtain ⟨v, hv, rfl⟩ := hy
        obtain ⟨k, rfl⟩ := (mem_tri12FaceVerts_iff g v).mp hv
        exact ⟨_, (mem_tri12FaceVerts_iff g _).mpr ⟨k, rfl⟩, h_ag g hf k⟩
      · let idx : Fin 7 := ⟨g.1 - 13, by omega⟩
        obtain ⟨idx', htri⟩ := hcov idx; let f' : Fin 20 := ⟨idx'.1 + 13, by omega⟩
        rw [tri12InnerVal_eq_of_ge6 h8 h7 h6 idx 0, tri12InnerVal_eq_of_ge6 h8 h7 h6 idx 1,
          tri12InnerVal_eq_of_ge6 h8 h7 h6 idx 2, ← hc'9, ← hc'10, ← hc'11,
          tri12FaceTriadBool_inner_eq hc'8 hc'7 hc'6 idx'] at htri
        refine ⟨tri12FaceVerts f', tri12FaceHypergraph_edgeSet_eq ▸ ⟨f', rfl⟩,
          Set.Subset.trans ?_ ((subset_image_tri12FaceVerts_iff c' f' _ _ _).mpr htri)⟩
        rw [hsg, ← (Fin.ext (by simp [idx]; omega) : (⟨idx.1 + 13, by omega⟩ : Fin 20) = g)]
        rintro _ ⟨v, hv, rfl⟩; obtain ⟨k, rfl⟩ := (mem_tri12FaceVerts_iff _ v).mp hv
        fin_cases k <;>
          [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    exact ⟨c', hc'comp, hc'8, hc'7, hc'6, hmem6⟩

private def tri12Rot : Equiv.Perm (Fin 12) where
  toFun := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]
  invFun := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10]
  left_inv := fun v ↦ by fin_cases v <;> rfl
  right_inv := fun v ↦ by fin_cases v <;> rfl

private def tri12RotFace : Fin 20 → Fin 20 :=
  ![0, 2, 3, 1, 5, 6, 4, 9, 10, 11, 12, 7, 8, 15, 16, 17, 18, 13, 14, 19]

private def tri12RotFaceInv : Fin 20 → Fin 20 :=
  ![0, 3, 1, 2, 6, 4, 5, 11, 12, 7, 8, 9, 10, 17, 18, 13, 14, 15, 16, 19]

private lemma tri12RotFace_spec_bool :
    ((List.finRange 20).all fun f ↦
      tri12RotFaceInv (tri12RotFace f) == f && tri12RotFace (tri12RotFaceInv f) == f &&
      (List.finRange 3).all fun k ↦ (List.finRange 3).any fun k' ↦
        tri12Rot (tri12CornerPair f k).1 ==
          (tri12CornerPair (tri12RotFace f) k').1) = true := by decide

private lemma tri12Rot_faceVerts (g : Fin 20) :
    tri12Rot '' tri12FaceVerts g = tri12FaceVerts (tri12RotFace g) := by
  have hg := List.all_eq_true.mp tri12RotFace_spec_bool g (List.mem_finRange g)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    List.any_eq_true, true_and, beq_iff_eq] at hg
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_tri12FaceVerts_iff g v).mp hv; obtain ⟨k', hk'⟩ := hg.2 k
    exact (mem_tri12FaceVerts_iff (tri12RotFace g) _).mpr ⟨k', hk'.symm⟩
  · rw [tri12Rot.injective.injOn.ncard_image, tri12FaceVerts_ncard g,
      tri12FaceVerts_ncard (tri12RotFace g)]

private lemma isCompleteColoring_comp_rot {t : ℕ} {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 t c) :
    tri12FaceHypergraph.IsCompleteColoring 3 t (c ∘ tri12Rot) := by
  have himgV : (c ∘ tri12Rot) '' tri12FaceHypergraph.vertexSet =
      c '' tri12FaceHypergraph.vertexSet := by
    rw [tri12FaceHypergraph_def, tri12SurfaceEmbedding.faceHypergraph_vertexSet, Set.image_comp,
      Set.image_univ, Equiv.range_eq_univ, Set.image_univ]
  refine ⟨himgV ▸ hc.1, ?_, fun S hS hSf hSc ↦ ?_⟩
  · rintro _ hedge u hu v hv heq; rw [tri12FaceHypergraph_edgeSet_eq] at hedge
    obtain ⟨g, rfl⟩ := hedge
    exact tri12Rot.injective (@hc.2.1 (tri12FaceVerts (tri12RotFace g))
      (tri12FaceHypergraph_edgeSet_eq ▸ ⟨tri12RotFace g, rfl⟩)
      (tri12Rot u) (tri12Rot_faceVerts g ▸ ⟨u, hu, rfl⟩)
      (tri12Rot v) (tri12Rot_faceVerts g ▸ ⟨v, hv, rfl⟩) heq)
  · obtain ⟨_, hedge, hsub⟩ := hc.2.2 S (himgV ▸ hS) hSf hSc
    rw [tri12FaceHypergraph_edgeSet_eq] at hedge; obtain ⟨g', rfl⟩ := hedge
    have hinv : tri12RotFace (tri12RotFaceInv g') = g' :=
      beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp
        (List.all_eq_true.mp tri12RotFace_spec_bool g' (List.mem_finRange g'))).1).2
    refine ⟨tri12FaceVerts (tri12RotFaceInv g'),
      by rw [tri12FaceHypergraph_edgeSet_eq]; exact ⟨tri12RotFaceInv g', rfl⟩, ?_⟩
    rw [Set.image_comp, tri12Rot_faceVerts, hinv]; exact hsub

private lemma isCompleteColoring_comp_rot_symm {t : ℕ} {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 t c) :
    tri12FaceHypergraph.IsCompleteColoring 3 t (c ∘ tri12Rot.symm) :=
  (isCompleteColoring_comp_rot (isCompleteColoring_comp_rot hc)).congr fun v _ ↦
    congrArg c (by fin_cases v <;> rfl)

private lemma normalize_canonical_inner {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c)
    (h8 : c 8 = 0) (h7 : c 7 = 1) (h6 : c 6 = 2) :
    ∃ c' : Fin 12 → Fin 5,
      tri12FaceHypergraph.IsCompleteColoring 3 5 c' ∧
      c' 8 = 0 ∧ c' 7 = 1 ∧ c' 6 = 2 ∧ c' 9 = 1 ∧ c' 10 = 4 ∧ c' 11 = 3 := by
  obtain ⟨c₁, hc₁, h18, h17, h16, hsix⟩ := recolor_inner_both_three_four hc h8 h7 h6
  let swap34 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
  let cycF : Equiv.Perm (Fin 5) :=
    { toFun := ![1, 2, 0, 3, 4], invFun := ![2, 0, 1, 3, 4]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  have hswap {d} (hd : tri12FaceHypergraph.IsCompleteColoring 3 5 d) :=
    hd.comp_of_injOn swap34.injective.injOn
  have hrot {d} (hd : tri12FaceHypergraph.IsCompleteColoring 3 5 d) :=
    (isCompleteColoring_comp_rot hd).comp_of_injOn cycF.injective.injOn
  have hrots {d} (hd : tri12FaceHypergraph.IsCompleteColoring 3 5 d) :=
    (isCompleteColoring_comp_rot_symm hd).comp_of_injOn cycF.symm.injective.injOn
  simp only [tri12CanonicalSixList, List.mem_cons, List.not_mem_nil, or_false] at hsix
  rcases hsix with h | h | h | h | h | h <;>
    obtain ⟨h9, h10, h11⟩ : c₁ 9 = _ ∧ c₁ 10 = _ ∧ c₁ 11 = _ := by simpa [Prod.ext_iff] using h
  · refine ⟨swap34 ∘ c₁, hswap hc₁, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp [swap34];
       (first | rw [h18] | rw [h17] | rw [h16] | rw [h9] | rw [h10] | rw [h11]); decide)
  · exact ⟨c₁, hc₁, h18, h17, h16, h9, h10, h11⟩
  · refine ⟨cycF ∘ c₁ ∘ tri12Rot, hrot hc₁, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp [cycF, tri12Rot];
       (first | rw [h18] | rw [h17] | rw [h16] | rw [h9] | rw [h10] | rw [h11]); decide)
  · refine ⟨swap34 ∘ (cycF.symm ∘ c₁ ∘ tri12Rot.symm), hswap (hrots hc₁), ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;>
      (dsimp [swap34, cycF, tri12Rot];
       (first | rw [h18] | rw [h17] | rw [h16] | rw [h9] | rw [h10] | rw [h11]); decide)
  · refine ⟨swap34 ∘ (cycF ∘ c₁ ∘ tri12Rot), hswap (hrot hc₁), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp [swap34, cycF, tri12Rot];
       (first | rw [h18] | rw [h17] | rw [h16] | rw [h9] | rw [h10] | rw [h11]); decide)
  · refine ⟨cycF.symm ∘ c₁ ∘ tri12Rot.symm, hrots hc₁, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp [cycF, tri12Rot];
       (first | rw [h18] | rw [h17] | rw [h16] | rw [h9] | rw [h10] | rw [h11]); decide)

private def outerOctVertex : Fin 6 → Fin 12 := ![0, 1, 2, 4, 5, 3]

private lemma outerOctVertex_adj_common_face_bool :
    ((List.finRange 6).all fun u ↦ (List.finRange 6).all fun v ↦
      if u.1 % 3 == v.1 % 3 then true else
        (List.finRange 20).any fun f ↦
          ((List.finRange 3).any fun i ↦ (tri12CornerPair f i).1 == outerOctVertex u) &&
          ((List.finRange 3).any fun j ↦
            (tri12CornerPair f j).1 == outerOctVertex v)) = true := by decide

private def outerOctFace : Fin 7 → Finset (Fin 6)
  | 0 => {0, 1, 2} | 1 => {0, 5, 1} | 2 => {1, 3, 2} | 3 => {0, 2, 4}
  | 4 => {0, 4, 5} | 5 => {1, 5, 3} | 6 => {2, 3, 4}

private def outerOctFacePred (idx : Fin 7) : Bool :=
  let F := outerOctFace idx
  F.card == 3 &&
  ((List.finRange 6).all fun u ↦ (List.finRange 6).all fun v ↦
    if u ∈ F ∧ v ∈ F ∧ u ≠ v then u.1 % 3 != v.1 % 3 else true) &&
  ((List.finRange 6).all fun u ↦ if u ∈ F then
    (List.finRange 3).any fun k ↦ (tri12CornerPair ⟨idx.1, by omega⟩ k).1 == outerOctVertex u
    else true) &&
  ((List.finRange 3).all fun k ↦ (List.finRange 6).any fun u ↦
    decide (u ∈ F) && outerOctVertex u == (tri12CornerPair ⟨idx.1, by omega⟩ k).1)

private lemma outerOctFace_spec_lo :
    ((List.finRange 4).all fun i ↦ outerOctFacePred ⟨i.1, by omega⟩) = true := by decide

private lemma outerOctFace_spec_hi :
    ((List.finRange 3).all fun i ↦ outerOctFacePred ⟨i.1 + 4, by omega⟩) = true := by decide

private lemma outerOctFace_spec (idx : Fin 7) : outerOctFacePred idx = true := by
  by_cases h : idx.1 < 4
  · exact List.all_eq_true.mp outerOctFace_spec_lo ⟨idx.1, h⟩ (List.mem_finRange _)
  · let i : Fin 3 := ⟨idx.1 - 4, by omega⟩
    have hb := List.all_eq_true.mp outerOctFace_spec_hi i (List.mem_finRange _)
    exact (Fin.ext (by simp [i]; omega) : (⟨i.1 + 4, by omega⟩ : Fin 7) = idx) ▸ hb

private lemma outer_face_pair_le_two {c : Fin 12 → Fin 5}
    (hrain : tri12FaceHypergraph.IsRainbowColoring c) (a b : Fin 5) (hab : a ≠ b) :
    ({T : Set (Fin 5) | ∃ idx : Fin 7,
      T = c '' tri12FaceVerts ⟨idx.1, by omega⟩ ∧ a ∈ T ∧ b ∈ T}).ncard ≤ 2 := by
  have hc_oct : ∀ ⦃u v : Fin 6⦄, octGraph.Adj u v →
      c (outerOctVertex u) ≠ c (outerOctVertex v) := fun u v huv ↦ by
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp outerOctVertex_adj_common_face_bool
      u (List.mem_finRange u)) v (List.mem_finRange v)
    simp only [beq_false_of_ne ((octGraph_adj u v).mp huv), Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨f, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h2
    have hune : outerOctVertex u ≠ outerOctVertex v := fun _ ↦
      octGraph.ne_of_adj huv (by fin_cases u <;> fin_cases v <;> simp_all [outerOctVertex])
    exact hrain.ne_of_mem_edge (tri12FaceHypergraph_edgeSet_eq ▸ ⟨f, rfl⟩)
      ((mem_tri12FaceVerts_iff f _).mpr ⟨i, hi⟩) ((mem_tri12FaceVerts_iff f _).mpr ⟨j, hj⟩) hune
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
    (octahedron_pair_le_two (c ∘ outerOctVertex) hc_oct a b hab)
  rintro T ⟨idx, rfl, haT, hbT⟩
  have hspec := outerOctFace_spec idx
  simp only [outerOctFacePred, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    forall_true_left] at hspec
  obtain ⟨⟨⟨hcard, hpair⟩, h1⟩, h2⟩ := hspec
  refine ⟨outerOctFace idx, ⟨fun u hu v hv huv ↦ ?_, hcard⟩, ?_, haT, hbT⟩
  · have hp := hpair u v; split_ifs at hp with hcnd
    · exact (octGraph_adj u v).mpr (bne_iff_ne.mp hp)
    · exact absurd ⟨hu, hv, huv⟩ hcnd
  · ext x; simp only [Set.mem_image, mem_tri12FaceVerts_iff, Finset.mem_coe, Function.comp_apply]
    constructor
    · rintro ⟨v, ⟨k, rfl⟩, rfl⟩
      obtain ⟨u, _, hu⟩ := List.any_eq_true.mp (h2 k)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
      exact ⟨u, hu.1, by rw [hu.2]⟩
    · rintro ⟨u, hu, rfl⟩
      have h1u := h1 u
      simp only [hu, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at h1u
      obtain ⟨k, hk⟩ := h1u; exact ⟨_, ⟨k, hk⟩, rfl⟩

private def innerForbiddenTriads : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0, 2, 3), (1, 2, 3), (2, 3, 4), (0, 1, 4), (0, 2, 4), (0, 3, 4)]

private lemma inner_not_eq_triad_bool :
    (innerForbiddenTriads.all fun t ↦ (List.finRange 7).all fun idx ↦
      !tri12FaceTriadBool (tri12InnerVal 1 4 3) ⟨idx.1 + 13, by omega⟩ t.1 t.2.1 t.2.2) =
    true := by decide

private lemma mid_23_check_bool :
    ((List.finRange 6).all fun idx ↦ (List.finRange 3).all fun k₁ ↦ (List.finRange 3).all fun k₂ ↦
      let u := (tri12CornerPair ⟨idx.1 + 7, by omega⟩ k₁).1
      let v := (tri12CornerPair ⟨idx.1 + 7, by omega⟩ k₂).1
      u == 3 || u == 5 || u == 6 || u == 7 || u == 8 ||
        (u == 4 && (v == 3 || v == 4 || v == 5 || v == 7 || v == 8))) = true := by decide

private lemma mid_04_check_bool :
    ((List.finRange 6).all fun idx ↦ (List.finRange 3).all fun k₁ ↦ (List.finRange 3).all fun k₂ ↦
      let u := (tri12CornerPair ⟨idx.1 + 7, by omega⟩ k₁).1
      let v := (tri12CornerPair ⟨idx.1 + 7, by omega⟩ k₂).1
      u == 4 || u == 5 || u == 6 || u == 7 || u == 8 ||
        (u == 3 && (v == 3 || v == 4 || v == 5 || v == 6 || v == 7))) = true := by decide

private lemma exists_mid_triad {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c)
    {T₁ T₂ T₃ : Finset (Fin 5)} (hpw : T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃)
    (hc3 : T₁.card = 3 ∧ T₂.card = 3 ∧ T₃.card = 3)
    {a b : Fin 5} (hab : a ≠ b)
    (hab_in : (a ∈ T₁ ∧ b ∈ T₁) ∧ (a ∈ T₂ ∧ b ∈ T₂) ∧ (a ∈ T₃ ∧ b ∈ T₃))
    (hnot_in : ∀ T, (T = T₁ ∨ T = T₂ ∨ T = T₃) → ∀ idx : Fin 7,
      (T : Set (Fin 5)) ≠ c '' tri12FaceVerts ⟨idx.1 + 13, by omega⟩) :
    ∃ idx : Fin 6, ∃ T, (T = T₁ ∨ T = T₂ ∨ T = T₃) ∧
      (T : Set (Fin 5)) = c '' tri12FaceVerts ⟨idx.1 + 7, by omega⟩ := by
  let outerSet : Set (Set (Fin 5)) :=
    {T : Set (Fin 5) | ∃ idx : Fin 7,
      T = c '' tri12FaceVerts ⟨idx.1, by omega⟩ ∧ a ∈ T ∧ b ∈ T}
  have hout_le : outerSet.ncard ≤ 2 := outer_face_pair_le_two hc.2.1 a b hab
  by_contra hno_mid; push Not at hno_mid
  have hmem (T : Finset (Fin 5)) (hT : T = T₁ ∨ T = T₂ ∨ T = T₃) (hTc : T.card = 3)
      (habT : a ∈ T ∧ b ∈ T) : (T : Set (Fin 5)) ∈ outerSet := by
    obtain ⟨g, hf⟩ := tri12_cov_finset hc hTc
    by_cases hf7 : g.1 < 7
    · exact ⟨⟨g.1, hf7⟩, hf, hf ▸ Finset.mem_coe.mpr habT.1, hf ▸ Finset.mem_coe.mpr habT.2⟩
    · exfalso; by_cases hf13 : g.1 < 13
      · let idx : Fin 6 := ⟨g.1 - 7, by omega⟩
        exact hno_mid idx T hT ((Fin.ext (by simp [idx]; omega) :
          (⟨idx.1 + 7, by omega⟩ : Fin 20) = g) ▸ hf)
      · let idx : Fin 7 := ⟨g.1 - 13, by omega⟩
        exact hnot_in T hT idx ((Fin.ext (by simp [idx]; omega) :
          (⟨idx.1 + 13, by omega⟩ : Fin 20) = g) ▸ hf)
  have hsub : ({(T₁ : Set (Fin 5)), (T₂ : Set (Fin 5)), (T₃ : Set (Fin 5))} :
      Set (Set (Fin 5))) ⊆ outerSet := by
    rintro X (rfl | rfl | rfl)
    · exact hmem T₁ (Or.inl rfl) hc3.1 hab_in.1
    · exact hmem T₂ (Or.inr (Or.inl rfl)) hc3.2.1 hab_in.2.1
    · exact hmem T₃ (Or.inr (Or.inr rfl)) hc3.2.2 hab_in.2.2
  have h3_eq : ({(T₁ : Set (Fin 5)), (T₂ : Set (Fin 5)), (T₃ : Set (Fin 5))} :
      Set (Set (Fin 5))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [Finset.coe_injective.ne hpw.1,
      Finset.coe_injective.ne hpw.2.1]), Set.ncard_pair (Finset.coe_injective.ne hpw.2.2)]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite outerSet); omega

private lemma mid_or_color_of_pair {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c)
    {T₁ T₂ T₃ : Finset (Fin 5)} (hpw : T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃)
    (hc3 : T₁.card = 3 ∧ T₂.card = 3 ∧ T₃.card = 3)
    {a b : Fin 5} (hab : a ≠ b)
    (hab_in : (a ∈ T₁ ∧ b ∈ T₁) ∧ (a ∈ T₂ ∧ b ∈ T₂) ∧ (a ∈ T₃ ∧ b ∈ T₃))
    (hnot_in : ∀ T, (T = T₁ ∨ T = T₂ ∨ T = T₃) → ∀ idx : Fin 7,
      (T : Set (Fin 5)) ≠ c '' tri12FaceVerts ⟨idx.1 + 13, by omega⟩) :
    ∃ idx : Fin 6, ∃ k₁ k₂ : Fin 3,
      c (tri12CornerPair ⟨idx.1 + 7, by omega⟩ k₁).1 = a ∧
      c (tri12CornerPair ⟨idx.1 + 7, by omega⟩ k₂).1 = b := by
  obtain ⟨idx, T, hT, hmid⟩ := exists_mid_triad hc hpw hc3 hab hab_in hnot_in
  have hin {x} (hx : x ∈ T) := (mem_image_tri12FaceVerts_iff c ⟨idx.1 + 7, by omega⟩ x).mp
    (hmid ▸ Finset.mem_coe.mpr hx)
  have ha := hin (by rcases hT with rfl | rfl | rfl <;> [exact hab_in.1.1; exact hab_in.2.1.1;
    exact hab_in.2.2.1])
  have hb := hin (by rcases hT with rfl | rfl | rfl <;> [exact hab_in.1.2; exact hab_in.2.1.2;
    exact hab_in.2.2.2])
  exact ⟨idx, ha.choose, hb.choose, ha.choose_spec, hb.choose_spec⟩

private def tri12OuterVal (v3 v4 v5 c0 c1 c2 : Fin 5) : Fin 12 → Fin 5 :=
  ![c0, c1, c2, v3, v4, v5, 2, 1, 0, 1, 4, 3]

private def tri12Outer7 (v3 v4 v5 c0 c1 c2 : Fin 5) : Fin 7 → Fin 5 × Fin 5 × Fin 5
  | 0 => (c0, c1, c2) | 1 => (c0, v3, c1) | 2 => (c1, v4, c2) | 3 => (c0, c2, v5)
  | 4 => (c0, v5, v3) | 5 => (c1, v3, v4) | 6 => (c2, v4, v5)

private def tri12Outer7TriadBool (t : Fin 5 × Fin 5 × Fin 5) (a b d : Fin 5) : Bool :=
  (t.1 == a || t.2.1 == a || t.2.2 == a) && (t.1 == b || t.2.1 == b || t.2.2 == b) &&
    (t.1 == d || t.2.1 == d || t.2.2 == d)

private def tri12RestNoTriadCheck (v3 v4 v5 : Fin 5)
    (req : List (Fin 5 × Fin 5 × Fin 5)) : Bool :=
  let val := tri12OuterVal v3 v4 v5 0 0 0
  (List.finRange 13).all fun idx ↦ req.all fun t ↦
    !tri12FaceTriadBool val ⟨idx.1 + 7, by omega⟩ t.1 t.2.1 t.2.2

private def tri12OuterContraCheck (v3 v4 v5 : Fin 5)
    (req : List (Fin 5 × Fin 5 × Fin 5)) : Bool :=
  (List.finRange 5).all fun c0 ↦ (List.finRange 5).all fun c1 ↦ (List.finRange 5).all fun c2 ↦
    let f7 := tri12Outer7 v3 v4 v5 c0 c1 c2
    let rain := (List.finRange 7).all fun idx ↦
      let t := f7 idx; t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2
    let hasAll := req.all fun t ↦ (List.finRange 7).any fun idx ↦
      tri12Outer7TriadBool (f7 idx) t.1 t.2.1 t.2.2
    !(rain && hasAll)

private lemma tri12Outer7_eq {c : Fin 12 → Fin 5} {v3 v4 v5 : Fin 5}
    (h3 : c 3 = v3) (h4 : c 4 = v4) (h5 : c 5 = v5) (idx : Fin 7) :
    tri12Outer7 v3 v4 v5 (c 0) (c 1) (c 2) idx =
      (c (tri12CornerPair ⟨idx.1, by omega⟩ 0).1,
       c (tri12CornerPair ⟨idx.1, by omega⟩ 1).1,
       c (tri12CornerPair ⟨idx.1, by omega⟩ 2).1) := by
  fin_cases idx <;> simp [tri12Outer7, tri12CornerPair, tri12FaceTriple, h3, h4, h5]

private lemma tri12OuterVal_eq_of_ge3 {c : Fin 12 → Fin 5} {v3 v4 v5 : Fin 5}
    (h3 : c 3 = v3) (h4 : c 4 = v4) (h5 : c 5 = v5) (h6 : c 6 = 2) (h7 : c 7 = 1) (h8 : c 8 = 0)
    (h9 : c 9 = 1) (h10 : c 10 = 4) (h11 : c 11 = 3) {u : Fin 12} (hu : 3 ≤ u.1) :
    tri12OuterVal v3 v4 v5 0 0 0 u = c u := by
  fin_cases u <;> (try exact absurd hu (by decide)) <;>
    simp [tri12OuterVal, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private lemma outer_case_contra {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c)
    (h6 : c 6 = 2) (h7 : c 7 = 1) (h8 : c 8 = 0)
    (h9 : c 9 = 1) (h10 : c 10 = 4) (h11 : c 11 = 3)
    {v3 v4 v5 : Fin 5} (h3 : c 3 = v3) (h4 : c 4 = v4) (h5 : c 5 = v5)
    (req : List (Fin 5 × Fin 5 × Fin 5))
    (hreq_ne : (req.all fun t ↦ t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2) = true)
    (hrest : tri12RestNoTriadCheck v3 v4 v5 req = true)
    (hcontra : tri12OuterContraCheck v3 v4 v5 req = true) : False := by
  have hrain := (tri12FaceHypergraph_isRainbow_iff_fin c).mp hc.2.1
  have hrain7 : ((List.finRange 7).all fun idx ↦
      let t := tri12Outer7 v3 v4 v5 (c 0) (c 1) (c 2) idx
      t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2) = true := by
    rw [List.all_eq_true]; intro idx _; rw [tri12Outer7_eq h3 h4 h5 idx]
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨hrain ⟨idx.1, by omega⟩ 0 1 (by decide), hrain ⟨idx.1, by omega⟩ 0 2 (by decide)⟩,
      hrain ⟨idx.1, by omega⟩ 1 2 (by decide)⟩
  have hhas7 : (req.all fun t ↦ (List.finRange 7).any fun idx ↦
      tri12Outer7TriadBool (tri12Outer7 v3 v4 v5 (c 0) (c 1) (c 2) idx) t.1 t.2.1 t.2.2) =
      true := by
    rw [List.all_eq_true]; intro ⟨a, b, d⟩ ht
    have hne := List.all_eq_true.mp hreq_ne (a, b, d) ht
    simp only [Bool.and_eq_true, bne_iff_ne] at hne; obtain ⟨⟨hab, had⟩, hbd⟩ := hne
    obtain ⟨g, hg⟩ := tri12_cov_finset hc (Finset.card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩)
    have htri : tri12FaceTriadBool c g a b d = true :=
      (subset_image_tri12FaceVerts_iff c g a b d).mp
        (by rw [← hg, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton])
    by_cases hg7 : g.1 < 7
    · refine List.any_eq_true.mpr ⟨⟨g.1, hg7⟩, List.mem_finRange _, ?_⟩
      rw [tri12Outer7_eq h3 h4 h5 ⟨g.1, hg7⟩]; exact htri
    · exfalso; let idx : Fin 13 := ⟨g.1 - 7, by omega⟩
      have hno := Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hrest idx (List.mem_finRange idx)) (a, b, d) ht)
      have hagree (k : Fin 3) := tri12OuterVal_eq_of_ge3 h3 h4 h5 h6 h7 h8 h9 h10 h11
        (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tri12_ge3_of_ge7_bool
          idx (List.mem_finRange idx)) k (List.mem_finRange k)))
      rw [← (Fin.ext (by simp [idx]; omega) : (⟨idx.1 + 7, by omega⟩ : Fin 20) = g)] at htri
      simp only [tri12FaceTriadBool, hagree 0, hagree 1, hagree 2] at hno
      simp only [tri12FaceTriadBool] at htri
      exact Bool.false_ne_true (hno.symm.trans htri)
  have hbot := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    hcontra (c 0) (List.mem_finRange _)) (c 1) (List.mem_finRange _)) (c 2) (List.mem_finRange _)
  dsimp only at hbot; rw [hrain7, hhas7] at hbot; cases hbot

private lemma canonical_case_false {c : Fin 12 → Fin 5}
    (hc : tri12FaceHypergraph.IsCompleteColoring 3 5 c)
    (h8 : c 8 = 0) (h7 : c 7 = 1) (h6 : c 6 = 2)
    (h9 : c 9 = 1) (h10 : c 10 = 4) (h11 : c 11 = 3) : False := by
  have hrain := (tri12FaceHypergraph_isRainbow_iff_fin c).mp hc.2.1
  have hnot_in : ∀ a b d : Fin 5, (a, b, d) ∈ innerForbiddenTriads → ∀ idx : Fin 7,
      (({a, b, d} : Finset (Fin 5)) : Set (Fin 5)) ≠
        c '' tri12FaceVerts ⟨idx.1 + 13, by omega⟩ := fun a b d ht idx heq ↦ by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at heq
    have hinner := Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp
      (List.all_eq_true.mp inner_not_eq_triad_bool (a, b, d) ht) idx (List.mem_finRange idx))
    have hsub : ({a, b, d} : Set (Fin 5)) ⊆
        tri12InnerVal 1 4 3 '' tri12FaceVerts ⟨idx.1 + 13, by omega⟩ := by
      rw [heq]; rintro _ ⟨v, hv, rfl⟩; obtain ⟨k, rfl⟩ := (mem_tri12FaceVerts_iff _ v).mp hv
      exact ⟨_, (mem_tri12FaceVerts_iff _ _).mpr ⟨k, rfl⟩,
        by rw [← h9, ← h10, ← h11, tri12InnerVal_eq_of_ge6 h8 h7 h6 idx k]⟩
    exact Bool.false_ne_true
      (hinner.symm.trans ((subset_image_tri12FaceVerts_iff _ _ _ _ _).mp hsub))
  have h3_ne_1 : c 3 ≠ 1 := h7 ▸ hrain 12 0 2 (by decide)
  have h3_ne_2 : c 3 ≠ 2 := h6 ▸ hrain 12 0 1 (by decide)
  have h4_ne_0 : c 4 ≠ 0 := h8 ▸ hrain 8 0 2 (by decide)
  have h4_ne_1 : c 4 ≠ 1 := h7 ▸ hrain 8 0 1 (by decide)
  have h5_ne_0 : c 5 ≠ 0 := h8 ▸ hrain 10 0 1 (by decide)
  have h5_ne_2 : c 5 ≠ 2 := h6 ▸ hrain 10 0 2 (by decide)
  have h3_ne_4 : c 3 ≠ c 4 := hrain 7 0 2 (by decide)
  have h3_ne_5 : c 3 ≠ c 5 := hrain 11 0 1 (by decide)
  have h4_ne_5 : c 4 ≠ c 5 := hrain 9 0 2 (by decide)
  have h5_or_3 : c 5 = 3 ∨ c 3 = 3 := by
    obtain ⟨idx, k₁, k₂, hk₁, hk₂⟩ := mid_or_color_of_pair hc (T₁ := {0, 2, 3}) (T₂ := {1, 2, 3})
      (T₃ := {2, 3, 4}) (a := 3) (b := 2) (by decide) (by decide) (by decide) (by decide)
      fun T hT idx ↦ by rcases hT with rfl | rfl | rfl <;> exact hnot_in _ _ _ (by decide) idx
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp mid_23_check_bool
      idx (List.mem_finRange idx)) k₁ (List.mem_finRange k₁)) k₂ (List.mem_finRange k₂)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ((((h | h) | h) | h) | h) | ⟨h, h2⟩
    · exact Or.inr (h ▸ hk₁)
    · exact Or.inl (h ▸ hk₁)
    all_goals first
      | (rcases h2 with (((h2 | h2) | h2) | h2) | h2 <;> simp_all) | simp_all
  have h5_or_4 : c 5 = 4 ∨ c 4 = 4 := by
    obtain ⟨idx, k₁, k₂, hk₁, hk₂⟩ := mid_or_color_of_pair hc (T₁ := {0, 1, 4}) (T₂ := {0, 2, 4})
      (T₃ := {0, 3, 4}) (a := 4) (b := 0) (by decide) (by decide) (by decide) (by decide)
      fun T hT idx ↦ by rcases hT with rfl | rfl | rfl <;> exact hnot_in _ _ _ (by decide) idx
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp mid_04_check_bool
      idx (List.mem_finRange idx)) k₁ (List.mem_finRange k₁)) k₂ (List.mem_finRange k₂)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ((((h | h) | h) | h) | h) | ⟨h, h0⟩
    · exact Or.inr (h ▸ hk₁)
    · exact Or.inl (h ▸ hk₁)
    all_goals first
      | (rcases h0 with (((h0 | h0) | h0) | h0) | h0 <;> simp_all) | simp_all
  rcases (by omega : c 5 = 1 ∨ c 5 = 3 ∨ c 5 = 4) with h5 | h5 | h5
  · exact outer_case_contra hc h6 h7 h8 h9 h10 h11
      (h5_or_3.resolve_left (by simp [h5])) (h5_or_4.resolve_left (by simp [h5])) h5
      [(0, 3, 4), (2, 3, 4)] (by decide) (by decide) (by decide)
  · have h4 : c 4 = 4 := h5_or_4.resolve_left (by simp [h5])
    have h3 : c 3 = 0 := by have := h5 ▸ h3_ne_5; have := h4 ▸ h3_ne_4; omega
    exact outer_case_contra hc h6 h7 h8 h9 h10 h11 h3 h4 h5
      [(2, 3, 4), (0, 2, 4)] (by decide) (by decide) (by decide)
  · have h3 : c 3 = 3 := h5_or_3.resolve_left (by simp [h5])
    have h4 : c 4 = 2 := by have := h3 ▸ h3_ne_4.symm; have := h5 ▸ h4_ne_5; omega
    exact outer_case_contra hc h6 h7 h8 h9 h10 h11 h3 h4 h5
      [(0, 1, 4), (0, 2, 3), (0, 3, 4)] (by decide) (by decide) (by decide)

/-- `tri12FaceHypergraph` admits no complete `5`-coloring. -/
theorem tri12_not_hasCompleteColoring_five :
    ¬ tri12FaceHypergraph.HasCompleteColoring 3 5 := by
  intro h5
  obtain ⟨c, hc⟩ := (Hypergraph.hasCompleteColoring_iff_fin (by decide : 1 ≤ 5)).mp h5
  have hrain := (tri12FaceHypergraph_isRainbow_iff_fin c).mp hc.2.1
  obtain ⟨σ, hσ8, hσ7, hσ6⟩ := exists_perm_fin5_triple (c 8) (c 7) (c 6)
    (hrain 15 2 0 (by decide)) (hrain 13 2 0 (by decide)) (hrain 17 1 0 (by decide))
  obtain ⟨c', hc', h'8, h'7, h'6, h'9, h'10, h'11⟩ :=
    normalize_canonical_inner (hc.comp_of_injOn σ.injective.injOn) hσ8 hσ7 hσ6
  exact canonical_case_false hc' h'8 h'7 h'6 h'9 h'10 h'11

/-- `tri12FaceHypergraph` fails the complete-coloring interpolation property at `k = 3`: it has
`χ = 3` and `ψ = 6` (`3 < 5 < 6`), yet admits no complete `5`-coloring. -/
theorem tri12_not_hasCompleteInterpolation :
    ¬ tri12FaceHypergraph.HasCompleteInterpolation 3 := by
  intro hinterp
  exact tri12_not_hasCompleteColoring_five
    (hinterp 3 5 tri12FaceHypergraph_hasCompleteColoring_three
      tri12FaceHypergraph_strongChromaticNumber.le (by decide)
      (by rw [tri12FaceHypergraph_achromaticNumber]; decide))

/-- Theorem (`\label{thm:triangulation}`, Section 4): there exists a `3`-uniform, `3`-colorable
face hypergraph of order `12`, obtained from a planar triangulation, admitting a complete
`6`-coloring but no complete `5`-coloring. -/
theorem thm_triangulation :
    ∃ (V : Type) (G : SimpleGraph V) (Φ : G.SurfaceEmbedding.{0, 0}),
      Φ.IsPlanarTriangulation ∧
      Function.Injective Φ.faceVertices ∧
      Φ.faceHypergraph.IsUniform 3 ∧
      Φ.faceHypergraph.IsKRainbowColorable 3 ∧
      Φ.faceHypergraph.order = 12 ∧
      Φ.faceHypergraph.HasCompleteColoring 3 6 ∧
      ¬ Φ.faceHypergraph.HasCompleteColoring 3 5 :=
  ⟨Fin 12, tri12Graph, tri12SurfaceEmbedding, tri12SurfaceEmbedding_isPlanarTriangulation,
    tri12SurfaceEmbedding_faceVertices_injective, tri12FaceHypergraph_isUniform,
    tri12FaceHypergraph_isKRainbowColorable, tri12FaceHypergraph_order,
    tri12FaceHypergraph_hasCompleteColoring_six, tri12_not_hasCompleteColoring_five⟩

/-! ### Matsumoto--Ohno Conjecture (`\label{conj}`) and Disproof -/

/-- Matsumoto--Ohno Conjecture (2020, `\label{conj}`): every `3`-uniform, `3`-colorable face
hypergraph of a planar triangulation admits a complete `t`-coloring for every integer `t`
satisfying `χ(H) ≤ t ≤ ψ(H)`. -/
def MatsumotoOhnoConjecture.{u, w} : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (Φ : G.SurfaceEmbedding.{u, w}),
    Φ.IsPlanarTriangulation → Function.Injective Φ.faceVertices →
      Φ.faceHypergraph.IsUniform 3 → Φ.faceHypergraph.IsKRainbowColorable 3 →
        ∀ t : ℕ, Φ.faceHypergraph.strongChromaticNumber ≤ t →
          t ≤ Φ.faceHypergraph.achromaticNumber 3 →
            Φ.faceHypergraph.HasCompleteColoring 3 t

/-- Definitional unfolding of `MatsumotoOhnoConjecture`. -/
lemma matsumotoOhnoConjecture_def.{u, w} :
    MatsumotoOhnoConjecture.{u, w} ↔
      ∀ {V : Type u} (G : SimpleGraph V) (Φ : G.SurfaceEmbedding.{u, w}),
        Φ.IsPlanarTriangulation → Function.Injective Φ.faceVertices →
          Φ.faceHypergraph.IsUniform 3 → Φ.faceHypergraph.IsKRainbowColorable 3 →
            ∀ t : ℕ, Φ.faceHypergraph.strongChromaticNumber ≤ t →
              t ≤ Φ.faceHypergraph.achromaticNumber 3 →
                Φ.faceHypergraph.HasCompleteColoring 3 t :=
  (Iff.rfl)

private lemma transport_isRainbowColoring {V W C : Type*} (e : V ≃ W)
    {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (hE : H₂.edgeSet = (fun s ↦ e '' s) '' H₁.edgeSet) (c : W → C) :
    H₂.IsRainbowColoring c ↔ H₁.IsRainbowColoring (c ∘ e) := by
  rw [Hypergraph.isRainbowColoring_def, Hypergraph.isRainbowColoring_def, hE]
  refine ⟨fun hc s hs u hu v hv h ↦
      e.injective (hc _ ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ h), ?_⟩
  rintro hc _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h; exact congrArg e (hc s hs hu hv h)

private lemma transport_isKRainbowColorable {V W : Type*} (e : V ≃ W)
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (hV₁ : H₁.vertexSet = Set.univ)
    (hV₂ : H₂.vertexSet = Set.univ) (hE : H₂.edgeSet = (fun s ↦ e '' s) '' H₁.edgeSet)
    (t : ℕ) : H₂.IsKRainbowColorable t ↔ H₁.IsKRainbowColorable t := by
  rw [Hypergraph.isKRainbowColorable_def, Hypergraph.isKRainbowColorable_def, hV₁, hV₂]
  simp only [Set.image_univ]; constructor
  · rintro ⟨c, hi, hr⟩
    exact ⟨c ∘ e, fun _ ⟨v, hv⟩ ↦ hv ▸ hi ⟨e v, rfl⟩,
      (transport_isRainbowColoring e hE c).mp hr⟩
  · rintro ⟨c, hi, hr⟩
    refine ⟨c ∘ e.symm, fun _ ⟨w, hw⟩ ↦ hw ▸ hi ⟨e.symm w, rfl⟩,
      (transport_isRainbowColoring e hE (c ∘ e.symm)).mpr ?_⟩
    convert hr using 1; ext v; simp

private lemma transport_isCompleteColoring {V W C : Type*} (e : V ≃ W)
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (hV₁ : H₁.vertexSet = Set.univ)
    (hV₂ : H₂.vertexSet = Set.univ) (hE : H₂.edgeSet = (fun s ↦ e '' s) '' H₁.edgeSet)
    (k t : ℕ) (c : W → C) :
    H₂.IsCompleteColoring k t c ↔ H₁.IsCompleteColoring k t (c ∘ e) := by
  rw [Hypergraph.isCompleteColoring_def, Hypergraph.isCompleteColoring_def, hV₁, hV₂]
  simp only [Set.image_univ]
  have hrng : Set.range (c ∘ e) = Set.range c := by
    ext y; exact ⟨fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩, fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simp [hw]⟩⟩
  rw [hrng, transport_isRainbowColoring e hE c]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₄_congr fun S _ _ _ ↦ ?_
  rw [hE]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hsub⟩ ↦ ⟨s, hs, by rwa [← Set.image_comp] at hsub⟩,
    fun ⟨s, hs, hsub⟩ ↦ ⟨e '' s, ⟨s, hs, rfl⟩, by rwa [← Set.image_comp]⟩⟩

private lemma transport_hasCompleteColoring {V W : Type*} (e : V ≃ W)
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (hV₁ : H₁.vertexSet = Set.univ)
    (hV₂ : H₂.vertexSet = Set.univ) (hE : H₂.edgeSet = (fun s ↦ e '' s) '' H₁.edgeSet)
    (k t : ℕ) : H₂.HasCompleteColoring k t ↔ H₁.HasCompleteColoring k t := by
  rw [Hypergraph.hasCompleteColoring_def, Hypergraph.hasCompleteColoring_def]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c ∘ e, (transport_isCompleteColoring e hV₁ hV₂ hE k t c).mp hc⟩
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ e.symm, (transport_isCompleteColoring e hV₁ hV₂ hE k t (c ∘ e.symm)).mpr ?_⟩
    convert hc using 1; ext v; simp

/-- Disproof of the Matsumoto--Ohno Conjecture (`\label{conj}`) across arbitrary universe levels
`u` and `w`, obtained by lifting `tri12Graph` and `tri12SurfaceEmbedding` to `ULift.{u} (Fin 12)`
and `ULift.{w} (Fin 20)`. -/
theorem not_matsumotoOhnoConjecture.{u, w} : ¬ MatsumotoOhnoConjecture.{u, w} := by
  intro hconj; rw [matsumotoOhnoConjecture_def] at hconj
  let G' : SimpleGraph (ULift.{u} (Fin 12)) :=
    { Adj := fun x y ↦ tri12Graph.Adj x.down y.down
      symm := ⟨fun _ _ h ↦ tri12Graph.adj_symm h⟩
      loopless := ⟨fun _ h ↦ tri12Graph.loopless.irrefl _ h⟩ }
  let eG : tri12Graph ≃g G' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let Φ₁ : G'.SurfaceEmbedding.{u, 0} := eG.mapSurfaceEmbedding tri12SurfaceEmbedding
  let eF : ULift.{w} Φ₁.Face ≃ Φ₁.Face := Equiv.ulift
  let Φ' : G'.SurfaceEmbedding.{u, w} := Φ₁.reindexFace eF
  have hPT : Φ'.IsPlanarTriangulation := by
    have htri := tri12SurfaceEmbedding_isPlanarTriangulation
    dsimp only [Φ']; rw [SurfaceEmbedding.reindexFace_isPlanarTriangulation_iff,
      SurfaceEmbedding.isPlanarTriangulation_iff, SurfaceEmbedding.isPlanar_iff,
      SurfaceEmbedding.isTriangulation_iff']
    exact ⟨⟨(eG.mapSurfaceEmbedding_isOrientable_iff _).mpr htri.isPlanar.isOrientable,
      (eG.mapSurfaceEmbedding_genus _).trans htri.isPlanar.genus_eq_zero⟩,
      (eG.mapSurfaceEmbedding_isStrong_iff _).mpr htri.isTriangulation.isStrong,
      fun f ↦ (eG.mapSurfaceEmbedding_sides _ f).trans (htri.isTriangulation.sides_eq f)⟩
  have hreidx_fv (f' : Φ'.Face) : Φ'.faceVertices f' = Φ₁.faceVertices (eF f') := by
    have hv (i : Fin (Φ'.sides f')) : Φ'.faceVertex f' i = Φ₁.faceVertex (eF f') i :=
      (Φ'.faceVertex_def f' i).trans ((congrArg (fun d : G'.Dart ↦ d.fst)
        (Φ₁.reindexFace_side eF f' i)).trans (Φ₁.faceVertex_def (eF f') i).symm)
    ext v; rw [SurfaceEmbedding.mem_faceVertices_iff,
      @SurfaceEmbedding.mem_faceVertices_iff _ _ Φ₁ (eF f') v]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hv i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hv i).trans hi⟩⟩
  have hinj : Function.Injective Φ'.faceVertices := fun f₁ f₂ hf ↦ by
    have h1 : Φ'.faceVertices f₁ = eG '' tri12SurfaceEmbedding.faceVertices (eF f₁) :=
      (hreidx_fv f₁).trans (eG.mapSurfaceEmbedding_faceVertices _ _)
    have h2 : Φ'.faceVertices f₂ = eG '' tri12SurfaceEmbedding.faceVertices (eF f₂) :=
      (hreidx_fv f₂).trans (eG.mapSurfaceEmbedding_faceVertices _ _)
    exact eF.injective (tri12SurfaceEmbedding_faceVertices_injective
      ((Set.image_injective.mpr eG.injective) (h1.symm.trans (hf.trans h2))))
  have hface_hg := SurfaceEmbedding.reindexFace_faceHypergraph Φ₁ eF
  have hE : Φ₁.faceHypergraph.edgeSet =
      (fun s ↦ eG.toEquiv '' s) '' tri12FaceHypergraph.edgeSet := by
    ext e; simp only [SurfaceEmbedding.mem_faceHypergraph_edgeSet_iff, Set.mem_image,
      tri12FaceHypergraph_def]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨_, ⟨f, rfl⟩, (eG.mapSurfaceEmbedding_faceVertices _ f).symm⟩
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, eG.mapSurfaceEmbedding_faceVertices _ f⟩
  have hV₁ := tri12SurfaceEmbedding.faceHypergraph_vertexSet
  have hV₂ := Φ₁.faceHypergraph_vertexSet
  have hKR : Φ'.faceHypergraph.IsKRainbowColorable 3 := by
    rw [hface_hg, transport_isKRainbowColorable eG.toEquiv hV₁ hV₂ hE]
    exact tri12FaceHypergraph_isKRainbowColorable
  have hχ : Φ'.faceHypergraph.strongChromaticNumber = 3 := by
    rw [hface_hg, Hypergraph.strongChromaticNumber_def]
    simp only [transport_isKRainbowColorable eG.toEquiv hV₁ hV₂ hE]
    exact (Hypergraph.strongChromaticNumber_def _).symm.trans
      tri12FaceHypergraph_strongChromaticNumber
  have hψ : Φ'.faceHypergraph.achromaticNumber 3 = 6 := by
    rw [hface_hg, Hypergraph.achromaticNumber_def]
    simp only [transport_hasCompleteColoring eG.toEquiv hV₁ hV₂ hE]
    exact (Hypergraph.achromaticNumber_def _ _).symm.trans tri12FaceHypergraph_achromaticNumber
  have h5' := hconj G' Φ' hPT hinj hPT.isUniform_faceHypergraph hKR 5 (by omega) (by omega)
  rw [hface_hg, transport_hasCompleteColoring eG.toEquiv hV₁ hV₂ hE] at h5'
  exact tri12_not_hasCompleteColoring_five h5'

end Papers.arxiv_2103_02034
