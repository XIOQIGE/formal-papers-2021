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

public import Papers.arxiv_2110_01142.IdealTriangulation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Concrete Ideal Triangulation Witnesses ($\Sigma_{1,1}$ and $\Sigma_{0,3}$)

Explicit non-degenerate combinatorial ideal triangulations over `TauCeti.SurfaceModel` realizing
the one-holed torus $\Sigma_{1,1}$ ($n = 1$ boundary component with self-loop red edges, 2 hexagons,
3 red edges, $\chi = -1$) and the pair of pants $\Sigma_{0,3}$ ($n = 3$ boundary components,
2 hexagons, 3 red edges, $\chi = -1$).

## Main declarations

- `Papers.arxiv_2110_01142.oneHoledTorus`: ideal triangulation of $\Sigma_{1,1}$ with 1 boundary
  component, 3 red interior edges, and 2 hexagonal faces.
- `Papers.arxiv_2110_01142.oneHoledTorus_card_face`,
  `Papers.arxiv_2110_01142.oneHoledTorus_card_redEdge`,
  `Papers.arxiv_2110_01142.oneHoledTorus_card_boundaryComp`,
  `Papers.arxiv_2110_01142.oneHoledTorus_eulerChar`: cardinalities and Euler characteristic of
  `oneHoledTorus`.
- `Papers.arxiv_2110_01142.pairOfPants`: ideal triangulation of $\Sigma_{0,3}$ with 3 boundary
  components, 3 red interior edges, and 2 hexagonal faces.
- `Papers.arxiv_2110_01142.pairOfPants_card_face`,
  `Papers.arxiv_2110_01142.pairOfPants_card_redEdge`,
  `Papers.arxiv_2110_01142.pairOfPants_card_boundaryComp`,
  `Papers.arxiv_2110_01142.pairOfPants_eulerChar`: cardinalities and Euler characteristic of
  `pairOfPants`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.01142`):
- Section 1.1 (Setup, `main.tex:121-155`): concrete non-degenerate witnesses of compact connected
  surfaces with nonempty boundary equipped with hexagonal ideal triangulations, illustrating both
  single-boundary self-loop red edges ($\Sigma_{1,1}$) and multi-component boundaries
  ($\Sigma_{0,3}$).

## Formalization Notes

None in this module.
-/

public section

open TauCeti

namespace Papers.arxiv_2110_01142

open scoped IdealTriangulation

/-! ### 1. Shared Two-Hexagon Surface Model Infrastructure -/

private abbrev mkHexGraph (srcTrue tgtTrue : Fin 9 → Fin 6) : SerreGraph.{0, 0} where
  V := Fin 6
  E := Fin 9 × Bool
  src d := cond d.2 (srcTrue d.1) (tgtTrue d.1)
  rev d := (d.1, !d.2)
  rev_rev := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  rev_ne := fun ⟨_, b⟩ h ↦ by cases b <;> cases h

private def hexGraphGeomEdgeEquiv (srcTrue tgtTrue : Fin 9 → Fin 6) :
    (mkHexGraph srcTrue tgtTrue).GeomEdge ≃ Fin 9 where
  toFun := SerreGraph.GeomEdge.lift (mkHexGraph srcTrue tgtTrue) Prod.fst fun _ ↦ rfl
  invFun i := (mkHexGraph srcTrue tgtTrue).toGeomEdge (i, true)
  left_inv x := by
    obtain ⟨⟨i, b⟩, rfl⟩ := (mkHexGraph srcTrue tgtTrue).toGeomEdge_surjective x
    rw [SerreGraph.GeomEdge.lift_toGeomEdge]
    refine ((mkHexGraph srcTrue tgtTrue).toGeomEdge_eq_toGeomEdge_iff).2 ?_
    cases b
    · exact .inr rfl
    · exact .inl rfl
  right_inv _ := by simp

private theorem hexGraphGeomEdgeEquiv_toGeomEdge (srcTrue tgtTrue : Fin 9 → Fin 6)
    (e : (mkHexGraph srcTrue tgtTrue).E) :
    hexGraphGeomEdgeEquiv srcTrue tgtTrue ((mkHexGraph srcTrue tgtTrue).toGeomEdge e) = e.1 :=
  SerreGraph.GeomEdge.lift_toGeomEdge (mkHexGraph srcTrue tgtTrue) Prod.fst (fun _ ↦ rfl) e

private abbrev mkTwoHexComplex (srcTrue tgtTrue : Fin 9 → Fin 6)
    (sideFn : Fin 2 → Fin 6 → Fin 9 × Bool)
    (hclosed : ∀ (f : Fin 2) (i : Fin 6),
      (mkHexGraph srcTrue tgtTrue).tgt (sideFn f i) =
        (mkHexGraph srcTrue tgtTrue).src (sideFn f (finRotate 6 i))) :
    PolygonalComplex.{0, 0, 0} where
  graph := mkHexGraph srcTrue tgtTrue
  Face := Fin 2
  sides _ := 6
  sides_pos _ := by decide
  side f i := sideFn f i
  tgt_side := hclosed

private theorem sideCount_mkTwoHexComplex (srcTrue tgtTrue : Fin 9 → Fin 6)
    (sideFn : Fin 2 → Fin 6 → Fin 9 × Bool)
    (hclosed : ∀ (f : Fin 2) (i : Fin 6),
      (mkHexGraph srcTrue tgtTrue).tgt (sideFn f i) =
        (mkHexGraph srcTrue tgtTrue).src (sideFn f (finRotate 6 i)))
    (e : (mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).graph.E) :
    (mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).sideCount e =
      Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = e} := by
  let C := mkTwoHexComplex srcTrue tgtTrue sideFn hclosed
  have hdef : ∀ c : C.Corner, C.outgoing c = sideFn c.1 c.2 := fun _ ↦ C.outgoing_def _
  let eq : {c : C.Corner // C.outgoing c = e} ≃
      {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = e} :=
    { toFun c := ⟨c.1, (hdef c.1).symm.trans c.2⟩
      invFun c := ⟨c.1, (hdef c.1).trans c.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [PolygonalComplex.sideCount_def, Nat.card_congr eq, Nat.card_eq_fintype_card]

private theorem linkDegree_mkTwoHexComplex (srcTrue tgtTrue : Fin 9 → Fin 6)
    (sideFn : Fin 2 → Fin 6 → Fin 9 × Bool)
    (hclosed : ∀ (f : Fin 2) (i : Fin 6),
      (mkHexGraph srcTrue tgtTrue).tgt (sideFn f i) =
        (mkHexGraph srcTrue tgtTrue).src (sideFn f (finRotate 6 i)))
    (e : (mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).graph.E) :
    (mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).linkDegree e =
      Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = (e.1, !e.2)} +
        Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = e} := by
  let C := mkTwoHexComplex srcTrue tgtTrue sideFn hclosed
  have : Finite C.Corner := inferInstanceAs (Finite ((_ : Fin 2) × Fin 6))
  have : Finite {c : C.Corner // C.outgoing c = C.graph.rev e} := Subtype.finite
  have : Finite {c : C.Corner // C.outgoing c = e} := Subtype.finite
  rw [C.linkDegree_eq_sideCount_rev_add_sideCount e,
    sideCount_mkTwoHexComplex, sideCount_mkTwoHexComplex]

private theorem nonempty_graphPath_refl (Γ : SerreGraph.{0, 0}) (a : Γ.V) :
    Nonempty (Γ.Path a a) := ⟨.nil⟩

private theorem nonempty_graphPath_step (Γ : SerreGraph.{0, 0}) {a b c : Γ.V}
    (e : Γ.E) (hsrc : Γ.src e = b) (htgt : Γ.tgt e = c)
    (hp : Nonempty (Γ.Path a b)) : Nonempty (Γ.Path a c) := by
  obtain ⟨p⟩ := hp
  exact ⟨p.cons ⟨e, hsrc, htgt⟩⟩

private theorem mkTwoHex_linkStep {srcTrue tgtTrue : Fin 9 → Fin 6}
    {sideFn : Fin 2 → Fin 6 → Fin 9 × Bool}
    {hclosed : ∀ (f : Fin 2) (i : Fin 6),
      (mkHexGraph srcTrue tgtTrue).tgt (sideFn f i) =
        (mkHexGraph srcTrue tgtTrue).src (sideFn f (finRotate 6 i))}
    {x : Fin 6}
    {a b : ((mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).vertexLink x).V}
    (d : ((mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).vertexLink x).V)
    (f : Fin 2) (i : Fin 6)
    (h1 : Nonempty (((mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).vertexLink x).Path a b))
    (hc : (mkHexGraph srcTrue tgtTrue).src (sideFn f i) = x)
    (hb : b.1 = sideFn f i)
    (hd : d.1 = (mkHexGraph srcTrue tgtTrue).rev (sideFn f ((finRotate 6).symm i))) :
    Nonempty (((mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).vertexLink x).Path a d) := by
  let C := mkTwoHexComplex srcTrue tgtTrue sideFn hclosed
  obtain ⟨p1⟩ := h1
  obtain ⟨p2⟩ := C.nonempty_vertexLink_path
    ⟨⟨f, i⟩, (C.src_outgoing ⟨f, i⟩).symm.trans
      ((congrArg C.graph.src (C.outgoing_def ⟨f, i⟩)).trans hc)⟩
    (hb.trans (C.outgoing_def ⟨f, i⟩).symm)
    (hd.trans (congrArg C.graph.rev (C.incoming_def ⟨f, i⟩).symm))
  exact ⟨p1.comp p2⟩

private theorem hasSurfaceLink_mkTwoHexComplex (srcTrue tgtTrue : Fin 9 → Fin 6)
    (sideFn : Fin 2 → Fin 6 → Fin 9 × Bool)
    (hclosed : ∀ (f : Fin 2) (i : Fin 6),
      (mkHexGraph srcTrue tgtTrue).tgt (sideFn f i) =
        (mkHexGraph srcTrue tgtTrue).src (sideFn f (finRotate 6 i)))
    (v : Fin 6) (e₁ e₂ : Fin 9 × Bool)
    (hne : e₁ ≠ e₂)
    (hsrc₁ : (mkHexGraph srcTrue tgtTrue).src e₁ = v)
    (hsrc₂ : (mkHexGraph srcTrue tgtTrue).src e₂ = v)
    (hpath : ∀ (b : Fin 9 × Bool) (hb : (mkHexGraph srcTrue tgtTrue).src b = v),
      Nonempty (((mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).vertexLink v).Path
        ⟨e₁, hsrc₁⟩ ⟨b, hb⟩))
    (hdeg₁ : Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = (e₁.1, !e₁.2)} +
      Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = e₁} = 1)
    (hdeg₂ : Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = (e₂.1, !e₂.2)} +
      Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = e₂} = 1)
    (hdeg_other : ∀ e : Fin 9 × Bool, (mkHexGraph srcTrue tgtTrue).src e = v →
      e ≠ e₁ → e ≠ e₂ →
      Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = (e.1, !e.2)} +
        Fintype.card {c : (_ : Fin 2) × Fin 6 // sideFn c.1 c.2 = e} = 2) :
    (mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).HasSurfaceLink v := by
  let C := mkTwoHexComplex srcTrue tgtTrue sideFn hclosed
  refine (C.hasSurfaceLink_iff v).2 ⟨inferInstance,
    (C.vertexLink v).connected_iff.2 ⟨⟨⟨e₁, hsrc₁⟩⟩,
      SerreGraph.preconnected_of_forall_nonempty_path _ ⟨e₁, hsrc₁⟩ fun ⟨b, hb⟩ ↦ hpath b hb⟩,
    .inr ⟨e₁, e₂, hne, hsrc₁, hsrc₂,
      (linkDegree_mkTwoHexComplex srcTrue tgtTrue sideFn hclosed e₁).trans hdeg₁,
      (linkDegree_mkTwoHexComplex srcTrue tgtTrue sideFn hclosed e₂).trans hdeg₂,
      fun e he he₁ he₂ ↦
        (linkDegree_mkTwoHexComplex srcTrue tgtTrue sideFn hclosed e).trans
          (hdeg_other e he he₁ he₂)⟩⟩

private theorem eulerChar_mkTwoHexComplex (srcTrue tgtTrue : Fin 9 → Fin 6)
    (sideFn : Fin 2 → Fin 6 → Fin 9 × Bool)
    (hclosed : ∀ (f : Fin 2) (i : Fin 6),
      (mkHexGraph srcTrue tgtTrue).tgt (sideFn f i) =
        (mkHexGraph srcTrue tgtTrue).src (sideFn f (finRotate 6 i))) :
    (mkTwoHexComplex srcTrue tgtTrue sideFn hclosed).eulerChar = -1 := by
  rw [PolygonalComplex.eulerChar_def,
    Nat.card_congr (hexGraphGeomEdgeEquiv srcTrue tgtTrue),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  norm_num

private noncomputable def redEdgeEquivFin3 (T : IdealTriangulation)
    (eqG : T.surface.graph.GeomEdge ≃ Fin 9)
    (hbd : ∀ e : T.surface.graph.E,
      e ∈ T.surface.boundaryDarts ↔ (eqG (T.surface.graph.toGeomEdge e)).val < 6) :
    T.RedEdge ≃ Fin 3 where
  toFun e := ⟨(eqG e.1).val - 6, by
    obtain ⟨d, hd⟩ := T.surface.graph.toGeomEdge_surjective e.1
    have hnot : d ∉ T.surface.boundaryDarts := e.2 d hd
    have hge : ¬ (eqG (T.surface.graph.toGeomEdge d)).val < 6 := (hbd d).not.mp hnot
    rw [hd] at hge
    have hlt := (eqG e.1).isLt
    omega⟩
  invFun k := ⟨eqG.symm ⟨k.val + 6, by omega⟩, fun d hd ↦ by
    have hk : eqG (T.surface.graph.toGeomEdge d) = ⟨k.val + 6, by omega⟩ :=
      (congrArg eqG hd).trans (eqG.apply_symm_apply _)
    have hi : (eqG (T.surface.graph.toGeomEdge d)).val = k.val + 6 := congrArg Fin.val hk
    exact (hbd d).not.mpr (by omega)⟩
  left_inv e := Subtype.ext <| eqG.injective <| Fin.ext <| by
    obtain ⟨d, hd⟩ := T.surface.graph.toGeomEdge_surjective e.1
    have hnot : d ∉ T.surface.boundaryDarts := e.2 d hd
    have hge : ¬ (eqG (T.surface.graph.toGeomEdge d)).val < 6 := (hbd d).not.mp hnot
    rw [hd] at hge
    simp only [Equiv.apply_symm_apply]
    omega
  right_inv k := Fin.ext <| by
    simp only [Equiv.apply_symm_apply]
    omega

/-! ### 2. One-Holed Torus $\Sigma_{1,1}$ ($n = 1$) -/

private def torusSrc : Fin 9 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 1 | 7 => 3 | 8 => 5

private def torusTgt : Fin 9 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 0
  | 6 => 4 | 7 => 0 | 8 => 2

private def torusSide : Fin 2 → Fin 6 → Fin 9 × Bool
  | 0, i => [(0, true), (6, true), (4, true), (8, true), (2, true), (7, true)][i]
  | 1, i => [(1, true), (8, false), (5, true), (7, false), (3, true), (6, false)][i]

private theorem torusClosed (f : Fin 2) (i : Fin 6) :
    (mkHexGraph torusSrc torusTgt).tgt (torusSide f i) =
      (mkHexGraph torusSrc torusTgt).src (torusSide f (finRotate 6 i)) := by
  fin_cases f <;> fin_cases i <;> rfl

private abbrev torusComplex : PolygonalComplex.{0, 0, 0} :=
  mkTwoHexComplex torusSrc torusTgt torusSide torusClosed

private theorem torusConnected : torusComplex.graph.Connected := by
  let Γ := torusComplex.graph
  refine (SerreGraph.connected_iff Γ).2
    ⟨⟨0⟩, SerreGraph.preconnected_of_forall_nonempty_path Γ 0 fun v ↦ ?_⟩
  have p0 := nonempty_graphPath_refl Γ 0
  have p1 := nonempty_graphPath_step Γ (0, true) rfl rfl p0
  have p2 := nonempty_graphPath_step Γ (1, true) rfl rfl p1
  have p3 := nonempty_graphPath_step Γ (2, true) rfl rfl p2
  have p4 := nonempty_graphPath_step Γ (3, true) rfl rfl p3
  have p5 := nonempty_graphPath_step Γ (4, true) rfl rfl p4
  fin_cases v
  exacts [p0, p1, p2, p3, p4, p5]

private theorem torusHasSurfaceLink (v : Fin 6) : torusComplex.HasSurfaceLink v := by
  fin_cases v
  · refine hasSurfaceLink_mkTwoHexComplex torusSrc torusTgt torusSide torusClosed
      0 (0, true) (5, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (torusComplex.vertexLink 0) ⟨(0, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(7, false), rfl⟩ 0 0 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(5, false), rfl⟩ 1 3 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q0, q2, q1]
  · refine hasSurfaceLink_mkTwoHexComplex torusSrc torusTgt torusSide torusClosed
      1 (1, true) (0, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (torusComplex.vertexLink 1) ⟨(1, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(6, true), rfl⟩ 1 0 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(0, false), rfl⟩ 0 1 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]
  · refine hasSurfaceLink_mkTwoHexComplex torusSrc torusTgt torusSide torusClosed
      2 (2, true) (1, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (torusComplex.vertexLink 2) ⟨(2, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(8, false), rfl⟩ 0 4 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(1, false), rfl⟩ 1 1 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]
  · refine hasSurfaceLink_mkTwoHexComplex torusSrc torusTgt torusSide torusClosed
      3 (3, true) (2, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (torusComplex.vertexLink 3) ⟨(3, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(7, true), rfl⟩ 1 4 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(2, false), rfl⟩ 0 5 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]
  · refine hasSurfaceLink_mkTwoHexComplex torusSrc torusTgt torusSide torusClosed
      4 (4, true) (3, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (torusComplex.vertexLink 4) ⟨(4, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(6, false), rfl⟩ 0 2 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(3, false), rfl⟩ 1 5 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]
  · refine hasSurfaceLink_mkTwoHexComplex torusSrc torusTgt torusSide torusClosed
      5 (5, true) (4, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (torusComplex.vertexLink 5) ⟨(5, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(8, true), rfl⟩ 1 2 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(4, false), rfl⟩ 0 3 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]

private abbrev torusSurface : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := torusComplex
  connected := torusConnected
  hasSurfaceLink := torusHasSurfaceLink

private theorem torus_mem_boundaryDarts_iff (e : torusSurface.graph.E) :
    e ∈ torusSurface.boundaryDarts ↔ e.1.val < 6 := by
  obtain ⟨i, b⟩ := e
  rw [SurfaceModel.mem_boundaryDarts_iff, sideCount_mkTwoHexComplex, sideCount_mkTwoHexComplex]
  fin_cases i <;> cases b <;> decide

/-- Concrete ideal triangulation of the one-holed torus $\Sigma_{1,1}$ ($n = 1$ boundary component,
3 self-loop red edges, 2 hexagons, 6 vertices, $\chi = -1$). -/
def oneHoledTorus : IdealTriangulation where
  surface := torusSurface
  sides_eq_six _ := rfl
  even_mem_boundaryDarts f k := by
    fin_cases f <;> fin_cases k <;> exact (torus_mem_boundaryDarts_iff _).2 (by decide)
  odd_notMem_boundaryDarts f k := by
    fin_cases f <;> fin_cases k <;> exact (torus_mem_boundaryDarts_iff _).not.2 (by decide)

/-- `oneHoledTorus` has 2 hexagonal faces. -/
theorem oneHoledTorus_card_face : Fintype.card oneHoledTorus.surface.Face = 2 := by
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_fin 2

/-- `oneHoledTorus` has 3 red interior edges. -/
theorem oneHoledTorus_card_redEdge : Fintype.card oneHoledTorus.RedEdge = 3 := by
  let eqG : oneHoledTorus.surface.graph.GeomEdge ≃ Fin 9 :=
    hexGraphGeomEdgeEquiv torusSrc torusTgt
  refine (Fintype.card_congr (redEdgeEquivFin3 oneHoledTorus eqG fun e ↦ ?_)).trans
    (Fintype.card_fin 3)
  rw [show eqG (oneHoledTorus.surface.graph.toGeomEdge e) = e.1 from
    hexGraphGeomEdgeEquiv_toGeomEdge torusSrc torusTgt e]
  exact torus_mem_boundaryDarts_iff e

/-- `oneHoledTorus` has 1 boundary component ($n = 1$). -/
theorem oneHoledTorus_card_boundaryComp : Fintype.card oneHoledTorus.BoundaryComp = 1 := by
  have hb0 : ((0, true) : torusSurface.graph.E) ∈ oneHoledTorus.surface.boundaryDarts :=
    (torus_mem_boundaryDarts_iff (0, true)).2 (by decide)
  have hb1 : ((1, true) : torusSurface.graph.E) ∈ oneHoledTorus.surface.boundaryDarts :=
    (torus_mem_boundaryDarts_iff (1, true)).2 (by decide)
  have hb2 : ((2, true) : torusSurface.graph.E) ∈ oneHoledTorus.surface.boundaryDarts :=
    (torus_mem_boundaryDarts_iff (2, true)).2 (by decide)
  have hb3 : ((3, true) : torusSurface.graph.E) ∈ oneHoledTorus.surface.boundaryDarts :=
    (torus_mem_boundaryDarts_iff (3, true)).2 (by decide)
  have hb4 : ((4, true) : torusSurface.graph.E) ∈ oneHoledTorus.surface.boundaryDarts :=
    (torus_mem_boundaryDarts_iff (4, true)).2 (by decide)
  have h01 := oneHoledTorus.toBoundaryComp_eq_of_boundaryDart hb0
  have h12 := oneHoledTorus.toBoundaryComp_eq_of_boundaryDart hb1
  have h23 := oneHoledTorus.toBoundaryComp_eq_of_boundaryDart hb2
  have h34 := oneHoledTorus.toBoundaryComp_eq_of_boundaryDart hb3
  have h45 := oneHoledTorus.toBoundaryComp_eq_of_boundaryDart hb4
  have hall : ∀ v : Fin 6,
      oneHoledTorus.toBoundaryComp v = oneHoledTorus.toBoundaryComp (0 : Fin 6) := by
    intro v
    fin_cases v
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
    · exact (((h01.trans h12).trans h23).trans h34).symm
    · exact ((((h01.trans h12).trans h23).trans h34).trans h45).symm
  refine Fintype.card_eq_one_iff.2 ⟨oneHoledTorus.toBoundaryComp (0 : Fin 6), fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Quotient.exists_rep x
  exact hall v

/-- `oneHoledTorus` has Euler characteristic $\chi(\Sigma_{1,1}) = 6 - 9 + 2 = -1$. -/
theorem oneHoledTorus_eulerChar : oneHoledTorus.surface.eulerChar = -1 :=
  eulerChar_mkTwoHexComplex torusSrc torusTgt torusSide torusClosed

/-! ### 3. Pair of Pants $\Sigma_{0,3}$ ($n = 3$) -/

private def pantsSrc : Fin 9 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 1 | 7 => 3 | 8 => 5

private def pantsTgt : Fin 9 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  | 6 => 2 | 7 => 4 | 8 => 0

private def pantsSide : Fin 2 → Fin 6 → Fin 9 × Bool
  | 0, i => [(0, true), (6, true), (2, true), (7, true), (4, true), (8, true)][i]
  | 1, i => [(1, true), (8, false), (5, true), (7, false), (3, true), (6, false)][i]

private theorem pantsClosed (f : Fin 2) (i : Fin 6) :
    (mkHexGraph pantsSrc pantsTgt).tgt (pantsSide f i) =
      (mkHexGraph pantsSrc pantsTgt).src (pantsSide f (finRotate 6 i)) := by
  fin_cases f <;> fin_cases i <;> rfl

private abbrev pantsComplex : PolygonalComplex.{0, 0, 0} :=
  mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed

private theorem pantsConnected : pantsComplex.graph.Connected := by
  let Γ := pantsComplex.graph
  refine (SerreGraph.connected_iff Γ).2
    ⟨⟨0⟩, SerreGraph.preconnected_of_forall_nonempty_path Γ 0 fun v ↦ ?_⟩
  have p0 := nonempty_graphPath_refl Γ 0
  have p1 := nonempty_graphPath_step Γ (0, true) rfl rfl p0
  have p2 := nonempty_graphPath_step Γ (6, true) rfl rfl p1
  have p3 := nonempty_graphPath_step Γ (2, true) rfl rfl p2
  have p4 := nonempty_graphPath_step Γ (7, true) rfl rfl p3
  have p5 := nonempty_graphPath_step Γ (4, true) rfl rfl p4
  fin_cases v
  exacts [p0, p1, p2, p3, p4, p5]

private theorem pantsHasSurfaceLink (v : Fin 6) : pantsComplex.HasSurfaceLink v := by
  fin_cases v
  · refine hasSurfaceLink_mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed
      0 (0, true) (1, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (pantsComplex.vertexLink 0) ⟨(0, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(8, false), rfl⟩ 0 0 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(1, false), rfl⟩ 1 1 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q0, q2, q1]
  · refine hasSurfaceLink_mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed
      1 (1, true) (0, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (pantsComplex.vertexLink 1) ⟨(1, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(6, true), rfl⟩ 1 0 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(0, false), rfl⟩ 0 1 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]
  · refine hasSurfaceLink_mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed
      2 (2, true) (3, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (pantsComplex.vertexLink 2) ⟨(2, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(6, false), rfl⟩ 0 2 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(3, false), rfl⟩ 1 5 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q0, q2, q1]
  · refine hasSurfaceLink_mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed
      3 (3, true) (2, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (pantsComplex.vertexLink 3) ⟨(3, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(7, true), rfl⟩ 1 4 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(2, false), rfl⟩ 0 3 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]
  · refine hasSurfaceLink_mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed
      4 (4, true) (5, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (pantsComplex.vertexLink 4) ⟨(4, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(7, false), rfl⟩ 0 4 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(5, false), rfl⟩ 1 3 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q0, q2, q1]
  · refine hasSurfaceLink_mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed
      5 (5, true) (4, false) (by decide) rfl rfl (fun ⟨i, b⟩ hb ↦ ?_)
      (by decide) (by decide)
      (fun ⟨i, b⟩ hb h1 h2 ↦ by fin_cases i <;> cases b <;> revert hb h1 h2 <;> decide)
    have q0 := nonempty_graphPath_refl (pantsComplex.vertexLink 5) ⟨(5, true), rfl⟩
    have q1 := mkTwoHex_linkStep ⟨(8, true), rfl⟩ 1 2 q0 rfl rfl rfl
    have q2 := mkTwoHex_linkStep ⟨(4, false), rfl⟩ 0 5 q1 rfl rfl rfl
    fin_cases i <;> cases b <;> cases hb
    exacts [q2, q0, q1]

private abbrev pantsSurface : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := pantsComplex
  connected := pantsConnected
  hasSurfaceLink := pantsHasSurfaceLink

private theorem pants_mem_boundaryDarts_iff (e : pantsSurface.graph.E) :
    e ∈ pantsSurface.boundaryDarts ↔ e.1.val < 6 := by
  obtain ⟨i, b⟩ := e
  rw [SurfaceModel.mem_boundaryDarts_iff, sideCount_mkTwoHexComplex, sideCount_mkTwoHexComplex]
  fin_cases i <;> cases b <;> decide

/-- Concrete ideal triangulation of the pair of pants $\Sigma_{0,3}$ ($n = 3$ boundary components,
3 red edges, 2 hexagons, 6 vertices, $\chi = -1$). -/
def pairOfPants : IdealTriangulation where
  surface := pantsSurface
  sides_eq_six _ := rfl
  even_mem_boundaryDarts f k := by
    fin_cases f <;> fin_cases k <;> exact (pants_mem_boundaryDarts_iff _).2 (by decide)
  odd_notMem_boundaryDarts f k := by
    fin_cases f <;> fin_cases k <;> exact (pants_mem_boundaryDarts_iff _).not.2 (by decide)

/-- `pairOfPants` has 2 hexagonal faces. -/
theorem pairOfPants_card_face : Fintype.card pairOfPants.surface.Face = 2 := by
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_fin 2

/-- `pairOfPants` has 3 red interior edges. -/
theorem pairOfPants_card_redEdge : Fintype.card pairOfPants.RedEdge = 3 := by
  let eqG : pairOfPants.surface.graph.GeomEdge ≃ Fin 9 :=
    hexGraphGeomEdgeEquiv pantsSrc pantsTgt
  refine (Fintype.card_congr (redEdgeEquivFin3 pairOfPants eqG fun e ↦ ?_)).trans
    (Fintype.card_fin 3)
  rw [show eqG (pairOfPants.surface.graph.toGeomEdge e) = e.1 from
    hexGraphGeomEdgeEquiv_toGeomEdge pantsSrc pantsTgt e]
  exact pants_mem_boundaryDarts_iff e

private def pantsBoundaryIdx (v : Fin 6) : Fin 3 :=
  ⟨v.val / 2, by omega⟩

private noncomputable def pantsBoundaryCompEquiv : pairOfPants.BoundaryComp ≃ Fin 3 where
  toFun := Quotient.lift pantsBoundaryIdx fun u v huv ↦ by
    induction huv with
    | rel x y hxy =>
      obtain ⟨⟨i, b⟩, hd, rfl, rfl⟩ := hxy
      have hi : i.val < 6 := (pants_mem_boundaryDarts_iff (i, b)).1 hd
      change pantsBoundaryIdx ((mkHexGraph pantsSrc pantsTgt).src (i, b)) =
        pantsBoundaryIdx ((mkHexGraph pantsSrc pantsTgt).tgt (i, b))
      fin_cases i <;> cases b <;> revert hi <;> decide
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  invFun k := pairOfPants.toBoundaryComp (⟨2 * k.val, by omega⟩ : Fin 6)
  left_inv x := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    have h01 : pairOfPants.toBoundaryComp (0 : Fin 6) = pairOfPants.toBoundaryComp (1 : Fin 6) :=
      pairOfPants.toBoundaryComp_eq_of_boundaryDart
        ((pants_mem_boundaryDarts_iff (0, true)).2 (by decide))
    have h23 : pairOfPants.toBoundaryComp (2 : Fin 6) = pairOfPants.toBoundaryComp (3 : Fin 6) :=
      pairOfPants.toBoundaryComp_eq_of_boundaryDart
        ((pants_mem_boundaryDarts_iff (2, true)).2 (by decide))
    have h45 : pairOfPants.toBoundaryComp (4 : Fin 6) = pairOfPants.toBoundaryComp (5 : Fin 6) :=
      pairOfPants.toBoundaryComp_eq_of_boundaryDart
        ((pants_mem_boundaryDarts_iff (4, true)).2 (by decide))
    have hv : ∀ w : Fin 6,
        pairOfPants.toBoundaryComp (⟨2 * (pantsBoundaryIdx w).val, by omega⟩ : Fin 6) =
          pairOfPants.toBoundaryComp w := by
      intro w
      fin_cases w
      exacts [rfl, h01, rfl, h23, rfl, h45]
    exact hv v
  right_inv k := by
    fin_cases k <;> rfl

/-- `pairOfPants` has 3 boundary components ($n = 3$). -/
theorem pairOfPants_card_boundaryComp : Fintype.card pairOfPants.BoundaryComp = 3 := by
  rw [Fintype.card_congr pantsBoundaryCompEquiv]
  exact Fintype.card_fin 3

/-- `pairOfPants` has Euler characteristic $\chi(\Sigma_{0,3}) = 6 - 9 + 2 = -1$. -/
theorem pairOfPants_eulerChar : pairOfPants.surface.eulerChar = -1 :=
  eulerChar_mkTwoHexComplex pantsSrc pantsTgt pantsSide pantsClosed

end Papers.arxiv_2110_01142

end
