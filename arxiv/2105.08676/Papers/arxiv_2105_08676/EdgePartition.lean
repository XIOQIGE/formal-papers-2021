module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Duffy, Todd Mullen, "An
   Analogue of Quasi-Transitivity for Edge-Coloured Graphs", arXiv:2105.08676,
   https://arxiv.org/abs/2105.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# Edge Partitions and Quasi-Transitive 2-Edge-Colourings

This module formalizes under standard Lean axioms Section 1 (lines 77–163) and Section 2 Part A
(lines 180–434) of Christopher Duffy and Todd Mullen, *An Analogue of Quasi-Transitivity for
Edge-Coloured Graphs* (`arXiv:2105.08676v1`): quasi-transitive `2`-edge-colourings, minimal
`P₃`-closed edge sets `S_e`, connectedness of `G[S_e]`, edge-set partitioning, the module property
of `V(S_e)`, equivalence with `\mathcal{C}_G`-classes, exact count `2 ^ k` of quasi-transitive
`2`-edge-colourings, and connected alternating threshold/split/comparability witnesses on
`Fin (2 * k)` with `k` equivalence classes.

## Main declarations

- `IsQuasiTransitiveColoring`, `QuasiTransitiveColoring`, `IsTrivialColoring`,
  `IsProperlyQTColorable`, `IsUniquelyQTColorable`
- `FormsInducedP3`, `edgeVertices`, `edgeSubgraph`, `closedEdgeFamily`, `minClosedEdges`
- `inter_mem_closedEdgeFamily`, `existsUnique_minimal_ncard_closedEdgeFamily`,
  `connected_edgeSubgraph_minClosedEdges`, `minClosedEdges_eq_iff_mem`, `adj_of_minClosedEdges_ne`,
  `isModule_edgeVertices_minClosedEdges`
- `ColorSameRel`, `ColorEquivClass`, `colorEquivClassSet_eq_minClosedEdges`,
  `quasiTransitiveColoringEquivFun`, `card_quasiTransitiveColoring_eq_two_pow`,
  `exists_graph_card_colorEquivClass_eq`
- `figQT2ECLeftGraph`, `figQT2ECLeftColoring`,
  `isQuasiTransitiveColoring_figQT2ECLeftColoring`, `not_isTrivialColoring_figQT2ECLeftColoring`,
  `isProperlyQTColorable_figQT2ECLeftGraph`, `figQT2ECRightGraph`,
  `isTrivialColoring_of_figQT2ECRightGraph`, `not_isProperlyQTColorable_figQT2ECRightGraph`,
  `card_colorEquivClass_figQT2ECRightGraph`

## Source correspondence

Corresponds to `QT2EC_Publication_ArXiV_May_18,_2021.tex`:
- Section 1, lines 77–163: `IsQuasiTransitiveColoring`,
  `QuasiTransitiveColoring`, `IsTrivialColoring`, `IsProperlyQTColorable`,
  `IsUniquelyQTColorable`, `edgeVertices`, `edgeSubgraph`, `edgeSubgraphEdgeEquiv`,
  `figQT2ECLeftGraph`, `figQT2ECLeftColoring`,
  `isQuasiTransitiveColoring_figQT2ECLeftColoring`, `not_isTrivialColoring_figQT2ECLeftColoring`,
  `isProperlyQTColorable_figQT2ECLeftGraph`, `figQT2ECRightGraph`,
  `isTrivialColoring_of_figQT2ECRightGraph`, `not_isProperlyQTColorable_figQT2ECRightGraph`,
  `card_colorEquivClass_figQT2ECRightGraph`.
- Section 2, lines 186–288: `closedEdgeFamily`, `inter_mem_closedEdgeFamily`,
  `minClosedEdges`, `existsUnique_minimal_ncard_closedEdgeFamily`,
  `connected_edgeSubgraph_minClosedEdges`, `minClosedEdges_subset_of_mem`,
  `minClosedEdges_eq_iff_mem`, `exists_edgeSet_transversal_minClosedEdges`,
  `adj_of_minClosedEdges_ne`, `isModule_edgeVertices_minClosedEdges`.
- Section 2, lines 294–415: `ColorSameRel`, `ColorEquivClass`,
  `colorEquivClassSet_eq_minClosedEdges`, `quasiTransitiveColoringEquivFun`,
  `card_quasiTransitiveColoring_eq_two_pow`, `alternatingThresholdGraph`,
  `exists_graph_card_colorEquivClass_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08676

/-! ### 1. Quasi-Transitive 2-Edge-Colourings -/

section ColoringDefs

variable {V : Type*}

/-- A `2`-edge-colouring `c : G.EdgeLabeling Bool` of a simple graph `G` is *quasi-transitive* if
whenever two incident edges `x ~ y` and `y ~ z` receive distinct colours, `G.Adj x z` holds. -/
@[expose] def IsQuasiTransitiveColoring (G : SimpleGraph V) (c : G.EdgeLabeling Bool) : Prop :=
  ∀ ⦃x y z : V⦄ (hxy : G.Adj x y) (hyz : G.Adj y z), c.get x y hxy ≠ c.get y z hyz → G.Adj x z
/-- Definitional unfolding of `IsQuasiTransitiveColoring`. -/
lemma isQuasiTransitiveColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling Bool) :
    IsQuasiTransitiveColoring G c =
      ∀ ⦃x y z : V⦄ (hxy : G.Adj x y) (hyz : G.Adj y z),
        c.get x y hxy ≠ c.get y z hyz → G.Adj x z := rfl
/-- Logical characterization of `IsQuasiTransitiveColoring`. -/
@[grind =] theorem isQuasiTransitiveColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling Bool} :
    IsQuasiTransitiveColoring G c ↔
      ∀ ⦃x y z : V⦄ (hxy : G.Adj x y) (hyz : G.Adj y z),
        c.get x y hxy ≠ c.get y z hyz → G.Adj x z := .rfl

/-- Applying `IsQuasiTransitiveColoring` to differently coloured incident edges `x ~ y ~ z`. -/
theorem IsQuasiTransitiveColoring.adj_of_get_ne {G : SimpleGraph V} {c : G.EdgeLabeling Bool}
    (hc : IsQuasiTransitiveColoring G c) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hne : c.get x y hxy ≠ c.get y z hyz) : G.Adj x z := hc hxy hyz hne
/-- Interchanging colours via `Bool.not` preserves quasi-transitivity of an edge colouring. -/
theorem IsQuasiTransitiveColoring.compRight_not {G : SimpleGraph V} {c : G.EdgeLabeling Bool}
    (hc : IsQuasiTransitiveColoring G c) : IsQuasiTransitiveColoring G (c.compRight Bool.not) :=
  fun _ _ _ hxy hyz hne ↦ hc hxy hyz fun heq ↦ hne (by simp [heq])
/-- Interchanging colours via `Bool.not` preserves and reflects `IsQuasiTransitiveColoring`. -/
@[simp] theorem isQuasiTransitiveColoring_compRight_not {G : SimpleGraph V}
    {c : G.EdgeLabeling Bool} :
    IsQuasiTransitiveColoring G (c.compRight Bool.not) ↔ IsQuasiTransitiveColoring G c := by
  refine ⟨fun hc ↦ ?_, IsQuasiTransitiveColoring.compRight_not⟩
  have hcomp : (c.compRight Bool.not).compRight Bool.not = c := by ext x y hxy; simp
  exact hcomp ▸ hc.compRight_not

/-- Bundled quasi-transitive `2`-edge-colouring of a simple graph `G`. -/
@[ext] structure QuasiTransitiveColoring (G : SimpleGraph V) where
  /-- The underlying `Bool`-valued edge colouring of `G`. -/
  coloring : G.EdgeLabeling Bool
  /-- Certification that no induced `P₃` receives alternating colours. -/
  isQuasiTransitive : IsQuasiTransitiveColoring G coloring

/-- A `2`-edge-colouring `c : G.EdgeLabeling Bool` is *trivial* (monochromatic) if every pair of
edges of `G` receives the same colour. -/
@[expose] def IsTrivialColoring (G : SimpleGraph V) (c : G.EdgeLabeling Bool) : Prop :=
  ∀ e f : G.edgeSet, c e = c f
/-- Definitional unfolding of `IsTrivialColoring`. -/
lemma isTrivialColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling Bool) :
    IsTrivialColoring G c = ∀ e f : G.edgeSet, c e = c f := rfl
/-- Logical characterization of `IsTrivialColoring`. -/
@[grind =] theorem isTrivialColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling Bool} :
    IsTrivialColoring G c ↔ ∀ e f : G.edgeSet, c e = c f := .rfl
/-- Every trivial (monochromatic) `2`-edge-colouring is quasi-transitive. -/
theorem IsTrivialColoring.isQuasiTransitiveColoring {G : SimpleGraph V} {c : G.EdgeLabeling Bool}
    (hc : IsTrivialColoring G c) : IsQuasiTransitiveColoring G c :=
  fun _ _ _ hxy hyz hne ↦ (hne (hc ⟨_, hxy⟩ ⟨_, hyz⟩)).elim
/-- A `2`-edge-colouring fails to be trivial if and only if two edges receive distinct colours. -/
theorem not_isTrivialColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling Bool} :
    ¬ IsTrivialColoring G c ↔ ∃ e f : G.edgeSet, c e ≠ c f := by simp [IsTrivialColoring]
/-- Interchanging colours via `Bool.not` preserves and reflects triviality of an edge colouring. -/
@[simp] theorem isTrivialColoring_compRight_not {G : SimpleGraph V} {c : G.EdgeLabeling Bool} :
    IsTrivialColoring G (c.compRight Bool.not) ↔ IsTrivialColoring G c := by
  simp [IsTrivialColoring]

namespace QuasiTransitiveColoring

variable {G : SimpleGraph V}

/-- Coercion of a bundled `QuasiTransitiveColoring G` to a function `G.edgeSet → Bool`. -/
instance instCoeFun : CoeFun (QuasiTransitiveColoring G) (fun _ ↦ G.edgeSet → Bool) where
  coe c := c.coloring

/-- Canonical equivalence between `QuasiTransitiveColoring G` and the subtype of quasi-transitive
`Bool` edge labelings of `G`. -/
@[expose] def equivSubtype (G : SimpleGraph V) :
    QuasiTransitiveColoring G ≃ {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c} where
  toFun c := ⟨c.coloring, c.isQuasiTransitive⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Applying `equivSubtype G` extracts the underlying edge labeling. -/
@[simp, grind =] theorem equivSubtype_apply (c : QuasiTransitiveColoring G) :
    (equivSubtype G c : G.EdgeLabeling Bool) = c.coloring := rfl
/-- Applying `(equivSubtype G).symm` rebuilds the bundled colouring. -/
@[simp, grind =] theorem equivSubtype_symm_apply
    (c : {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c}) :
    ((equivSubtype G).symm c).coloring = c.1 := rfl
/-- Finiteness instance for `QuasiTransitiveColoring G` on a `Fintype` vertex type. -/
noncomputable instance instFintype [Fintype V] (G : SimpleGraph V) :
    Fintype (QuasiTransitiveColoring G) := by
  classical exact Fintype.ofEquiv _ (equivSubtype G).symm
/-- `Finite` instance for `QuasiTransitiveColoring G` on a `Finite` vertex type. -/
instance instFinite [Finite V] (G : SimpleGraph V) : Finite (QuasiTransitiveColoring G) := by
  cases nonempty_fintype V; infer_instance

/-- Constant (monochromatic) quasi-transitive `2`-edge-colouring assigning `b` to every edge. -/
@[expose] def const (G : SimpleGraph V) (b : Bool) : QuasiTransitiveColoring G where
  coloring := fun _ ↦ b
  isQuasiTransitive := by intro _ _ _ _ _ hne; exact (hne rfl).elim
/-- Evaluating `QuasiTransitiveColoring.const G b` on any edge yields `b`. -/
@[simp, grind =] theorem const_apply (G : SimpleGraph V) (b : Bool) (e : G.edgeSet) :
    const G b e = b := rfl
/-- Every constant colouring `QuasiTransitiveColoring.const G b` is trivial. -/
@[simp] theorem isTrivialColoring_const (G : SimpleGraph V) (b : Bool) :
    IsTrivialColoring G (const G b).coloring := fun _ _ ↦ rfl

/-- Involutive self-equivalence on `QuasiTransitiveColoring G` flipping colours via `Bool.not`. -/
@[expose] def swap : QuasiTransitiveColoring G ≃ QuasiTransitiveColoring G where
  toFun c := ⟨c.coloring.compRight Bool.not, c.isQuasiTransitive.compRight_not⟩
  invFun c := ⟨c.coloring.compRight Bool.not, c.isQuasiTransitive.compRight_not⟩
  left_inv c := by ext x y hxy; simp
  right_inv c := by ext x y hxy; simp
/-- Underlying edge labeling of `swap c`. -/
@[simp, grind =] theorem swap_coloring (c : QuasiTransitiveColoring G) :
    (swap c).coloring = c.coloring.compRight Bool.not := rfl
/-- Evaluating `swap c` on an edge negates its `Bool` colour. -/
@[simp, grind =] theorem swap_apply (c : QuasiTransitiveColoring G) (e : G.edgeSet) :
    swap c e = !(c e) := rfl
/-- Applying `swap` twice recovers the original colouring. -/
@[simp, grind =] theorem swap_swap (c : QuasiTransitiveColoring G) :
    swap (swap c) = c := swap.left_inv c
/-- `swap` is self-inverse as an equivalence. -/
@[simp] theorem swap_symm : (swap (G := G)).symm = swap := rfl
/-- `swap` preserves and reflects triviality of the underlying colouring. -/
theorem isTrivialColoring_swap_iff {c : QuasiTransitiveColoring G} :
    IsTrivialColoring G (swap c).coloring ↔ IsTrivialColoring G c.coloring :=
  isTrivialColoring_compRight_not
/-- If `c` is a non-trivial quasi-transitive colouring, then `swap c` is also non-trivial. -/
theorem not_isTrivialColoring_swap {c : QuasiTransitiveColoring G}
    (hc : ¬ IsTrivialColoring G c.coloring) : ¬ IsTrivialColoring G (swap c).coloring :=
  mt isTrivialColoring_swap_iff.mp hc
/-- If `c` is a non-trivial quasi-transitive colouring, then `swap c` is distinct from `c`. -/
theorem swap_ne_self_of_not_isTrivialColoring {c : QuasiTransitiveColoring G}
    (hc : ¬ IsTrivialColoring G c.coloring) : swap c ≠ c := by
  obtain ⟨e, _, _⟩ := not_isTrivialColoring_iff.mp hc; intro heq
  have hval : swap c e = c e := congrArg (fun d : QuasiTransitiveColoring G ↦ d e) heq
  rw [swap_apply] at hval; cases hce : c e <;> simp_all

end QuasiTransitiveColoring

/-- A simple graph `G` is *properly quasi-transitively colourable* if it admits at least one
non-trivial quasi-transitive `2`-edge-colouring. -/
@[expose] def IsProperlyQTColorable (G : SimpleGraph V) : Prop :=
  ∃ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c
/-- Definitional unfolding of `IsProperlyQTColorable`. -/
lemma isProperlyQTColorable_def (G : SimpleGraph V) :
    IsProperlyQTColorable G =
      ∃ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c := rfl
/-- Logical characterization of `IsProperlyQTColorable`. -/
@[grind =] theorem isProperlyQTColorable_iff {G : SimpleGraph V} :
    IsProperlyQTColorable G ↔
      ∃ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c := .rfl
/-- Bundled reformulation of `IsProperlyQTColorable`. -/
theorem isProperlyQTColorable_iff_exists_quasiTransitiveColoring {G : SimpleGraph V} :
    IsProperlyQTColorable G ↔
      ∃ c : QuasiTransitiveColoring G, ¬ IsTrivialColoring G c.coloring :=
  ⟨fun ⟨c, hc, hnt⟩ ↦ ⟨⟨c, hc⟩, hnt⟩, fun ⟨c, hnt⟩ ↦ ⟨c.coloring, c.isQuasiTransitive, hnt⟩⟩

/-- The edgeless graph `⊥` is not properly quasi-transitively colourable. -/
@[simp] theorem not_isProperlyQTColorable_bot : ¬ IsProperlyQTColorable (⊥ : SimpleGraph V) := by
  rintro ⟨c, _, hnt⟩; exact hnt fun ⟨z, hz⟩ ↦ by induction z using Sym2.ind; exact False.elim hz

/-- A simple graph `G` is *uniquely quasi-transitively colourable* if it admits exactly two
non-trivial quasi-transitive `2`-edge-colourings. -/
@[expose] def IsUniquelyQTColorable (G : SimpleGraph V) : Prop :=
  Nat.card {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} = 2
/-- Definitional unfolding of `IsUniquelyQTColorable`. -/
lemma isUniquelyQTColorable_def (G : SimpleGraph V) : IsUniquelyQTColorable G =
    (Nat.card {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧
      ¬ IsTrivialColoring G c} = 2) := rfl
/-- Logical characterization of `IsUniquelyQTColorable`. -/
@[grind =] theorem isUniquelyQTColorable_iff {G : SimpleGraph V} : IsUniquelyQTColorable G ↔
    Nat.card {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧
      ¬ IsTrivialColoring G c} = 2 := .rfl
/-- Every uniquely quasi-transitively colourable graph is properly quasi-transitively colourable. -/
theorem IsUniquelyQTColorable.isProperlyQTColorable {G : SimpleGraph V}
    (h : IsUniquelyQTColorable G) : IsProperlyQTColorable G := by
  rw [isUniquelyQTColorable_iff] at h
  have hne : Nonempty
      {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have h0 : Nat.card {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧
      ¬ IsTrivialColoring G c} = 0 := Nat.card_of_isEmpty
    omega
  obtain ⟨⟨c, hc, hnt⟩⟩ := hne; exact ⟨c, hc, hnt⟩

end ColoringDefs

/-! ### 2. Induced `P₃` on Edges, Endpoint Sets, Edge Subgraphs, and Minimal Closed Sets -/

section ClosedEdgeSets

variable {V : Type*}

/-- Two edges `d, f : G.edgeSet` *form an induced `P₃`* in `G` if they share a midpoint `y` and
their remaining endpoints `x` and `z` are distinct and non-adjacent in `G`. -/
@[expose] def FormsInducedP3 (G : SimpleGraph V) (d f : G.edgeSet) : Prop :=
  ∃ x y z : V, x ≠ z ∧ ¬ G.Adj x z ∧
    ∃ (hxy : G.Adj x y) (hyz : G.Adj y z), d = ⟨s(x, y), hxy⟩ ∧ f = ⟨s(y, z), hyz⟩
/-- Definitional unfolding of `FormsInducedP3`. -/
lemma formsInducedP3_def (G : SimpleGraph V) (d f : G.edgeSet) :
    FormsInducedP3 G d f =
      ∃ x y z : V, x ≠ z ∧ ¬ G.Adj x z ∧
        ∃ (hxy : G.Adj x y) (hyz : G.Adj y z), d = ⟨s(x, y), hxy⟩ ∧ f = ⟨s(y, z), hyz⟩ := rfl
/-- Logical characterization of `FormsInducedP3`. -/
@[grind =] theorem formsInducedP3_iff {G : SimpleGraph V} {d f : G.edgeSet} :
    FormsInducedP3 G d f ↔
      ∃ x y z : V, x ≠ z ∧ ¬ G.Adj x z ∧
        ∃ (hxy : G.Adj x y) (hyz : G.Adj y z), d = ⟨s(x, y), hxy⟩ ∧ f = ⟨s(y, z), hyz⟩ := .rfl

/-- `FormsInducedP3` is symmetric on `G.edgeSet`. -/
@[symm] theorem formsInducedP3_symm {G : SimpleGraph V} {d f : G.edgeSet}
    (h : FormsInducedP3 G d f) : FormsInducedP3 G f d := by
  obtain ⟨x, y, z, hxz, hnadj, hxy, hyz, hd, hf⟩ := h
  exact ⟨z, y, x, hxz.symm, fun hzx ↦ hnadj hzx.symm, hyz.symm, hxy.symm,
    hf.trans (Subtype.ext Sym2.eq_swap), hd.trans (Subtype.ext Sym2.eq_swap)⟩
/-- Symmetry equivalence for `FormsInducedP3`. -/
theorem formsInducedP3_comm {G : SimpleGraph V} {d f : G.edgeSet} :
    FormsInducedP3 G d f ↔ FormsInducedP3 G f d := ⟨formsInducedP3_symm, formsInducedP3_symm⟩

/-- Two edges forming an induced `P₃` in `G` are necessarily distinct. -/
theorem FormsInducedP3.ne {G : SimpleGraph V} {d f : G.edgeSet} (h : FormsInducedP3 G d f) :
    d ≠ f := by
  obtain ⟨x, y, z, hxz, _, hxy, _, hd, hf⟩ := h
  intro heq
  rcases Sym2.eq_iff.mp (congrArg Subtype.val (hd.symm.trans (heq.trans hf))) with
    ⟨hxy_eq, _⟩ | ⟨hxz_eq, _⟩
  · exact hxy.ne hxy_eq
  · exact hxz hxz_eq

/-- Incident edges `s(x, y)` and `s(y, z)` form an induced `P₃` iff `x ≠ z` and `¬ G.Adj x z`. -/
@[simp] theorem formsInducedP3_mk_iff {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) :
    FormsInducedP3 G ⟨s(x, y), hxy⟩ ⟨s(y, z), hyz⟩ ↔ x ≠ z ∧ ¬ G.Adj x z := by
  refine ⟨fun ⟨x', y', z', hx'z', hnadj', _, _, hd, hf⟩ ↦ ?_,
    fun ⟨hxz, hnadj⟩ ↦ ⟨x, y, z, hxz, hnadj, hxy, hyz, rfl, rfl⟩⟩
  rcases Sym2.eq_iff.mp (congrArg Subtype.val hd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases Sym2.eq_iff.mp (congrArg Subtype.val hf) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx'z', hnadj'⟩
    · exact (hyz.ne rfl).elim
  · rcases Sym2.eq_iff.mp (congrArg Subtype.val hf) with ⟨hxy_eq, _⟩ | ⟨hyz_eq, _⟩
    · exact (hxy.ne hxy_eq.symm).elim
    · exact (hx'z' hyz_eq).elim

/-- Bridge to Gallai's forcing relation: `FormsInducedP3 G d f ↔ G.ForcingAdj d f ∧ d ≠ f`. -/
theorem formsInducedP3_iff_forcingAdj_and_ne {G : SimpleGraph V} {d f : G.edgeSet} :
    FormsInducedP3 G d f ↔ G.ForcingAdj d f ∧ d ≠ f := by
  refine ⟨fun h ↦ ?_, fun ⟨hforce, hne⟩ ↦ ?_⟩
  · have hne := h.ne
    obtain ⟨x, y, z, _, hnadj, hxy, hyz, hd, hf⟩ := h
    exact ⟨Or.inr ⟨x, y, z, hxy, hyz, hnadj, congrArg Subtype.val hd, congrArg Subtype.val hf⟩,
      hne⟩
  · rcases G.forcingAdj_iff_ne.mp hforce with rfl | ⟨x, y, z, hxz, hxy, hyz, hnadj, hd, hf⟩
    · exact (hne rfl).elim
    · exact ⟨x, y, z, hxz, hnadj, hxy, hyz, Subtype.ext hd, Subtype.ext hf⟩

/-- Any quasi-transitive `2`-edge-colouring assigns equal colours along an induced `P₃`. -/
theorem IsQuasiTransitiveColoring.eq_of_formsInducedP3 {G : SimpleGraph V}
    {c : G.EdgeLabeling Bool} (hc : IsQuasiTransitiveColoring G c) {d f : G.edgeSet}
    (hp3 : FormsInducedP3 G d f) : c d = c f := by
  obtain ⟨x, y, z, _, hnadj, hxy, hyz, rfl, rfl⟩ := hp3
  by_contra hne; exact hnadj (hc hxy hyz hne)

/-- The set `V(S)` of endpoints of edges belonging to `S ⊆ G.edgeSet`. -/
@[expose] def edgeVertices (G : SimpleGraph V) (S : Set G.edgeSet) : Set V :=
  {v : V | ∃ e ∈ S, v ∈ (e : Sym2 V)}
/-- Definitional unfolding of `edgeVertices`. -/
lemma edgeVertices_def (G : SimpleGraph V) (S : Set G.edgeSet) :
    edgeVertices G S = {v : V | ∃ e ∈ S, v ∈ (e : Sym2 V)} := rfl
/-- Membership characterization for `edgeVertices G S`. -/
@[simp, grind =] theorem mem_edgeVertices_iff {G : SimpleGraph V} {S : Set G.edgeSet} {v : V} :
    v ∈ edgeVertices G S ↔ ∃ e ∈ S, v ∈ (e : Sym2 V) := .rfl
/-- Left endpoint of an edge in `S` belongs to `edgeVertices G S`. -/
theorem mem_edgeVertices_left {G : SimpleGraph V} {S : Set G.edgeSet} {u v : V} {huv : G.Adj u v}
    (h : ⟨s(u, v), huv⟩ ∈ S) : u ∈ edgeVertices G S := ⟨⟨s(u, v), huv⟩, h, Sym2.mem_mk_left u v⟩
/-- Right endpoint of an edge in `S` belongs to `edgeVertices G S`. -/
theorem mem_edgeVertices_right {G : SimpleGraph V} {S : Set G.edgeSet} {u v : V} {huv : G.Adj u v}
    (h : ⟨s(u, v), huv⟩ ∈ S) : v ∈ edgeVertices G S := ⟨⟨s(u, v), huv⟩, h, Sym2.mem_mk_right u v⟩
/-- `edgeVertices G` is monotone with respect to subset inclusion on edge sets. -/
theorem edgeVertices_mono {G : SimpleGraph V} {S T : Set G.edgeSet} (h : S ⊆ T) :
    edgeVertices G S ⊆ edgeVertices G T := fun _ ⟨e, he, hv⟩ ↦ ⟨e, h he, hv⟩
/-- The endpoint set of the empty edge set is empty. -/
@[simp] theorem edgeVertices_empty (G : SimpleGraph V) : edgeVertices G ∅ = ∅ := by ext v; simp

/-- In a connected graph `G` on a nontrivial type `V`, `edgeVertices G Set.univ = Set.univ`. -/
theorem edgeVertices_univ_of_connected {G : SimpleGraph V} [Nontrivial V] (hG : G.Connected) :
    edgeVertices G Set.univ = Set.univ := by
  refine Set.eq_univ_of_forall fun v ↦ ?_
  obtain ⟨w, hvw⟩ := exists_ne v; obtain ⟨p⟩ := hG v w
  exact mem_edgeVertices_left (huv := p.adj_snd fun hn ↦ hvw hn.eq.symm) (Set.mem_univ _)

/-- Any nonempty set of edges `S` spans at least two vertices in `edgeVertices G S`. -/
theorem two_le_ncard_edgeVertices_of_nonempty [Finite V] {G : SimpleGraph V} {S : Set G.edgeSet}
    (hS : S.Nonempty) : 2 ≤ (edgeVertices G S).ncard := by
  obtain ⟨⟨e, he⟩, hmem⟩ := hS
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  have hpair : ({u, v} : Set V) ⊆ edgeVertices G S :=
    Set.pair_subset (mem_edgeVertices_left hmem) (mem_edgeVertices_right hmem)
  exact (Set.ncard_pair huv.ne).symm.trans_le (Set.ncard_le_ncard hpair (edgeVertices G S).toFinite)

/-- The subgraph `G[S]` on vertex set `edgeVertices G S` whose edges are the edges in `S`. -/
@[expose] def edgeSubgraph (G : SimpleGraph V) (S : Set G.edgeSet) :
    SimpleGraph (edgeVertices G S) where
  Adj u v := ∃ h : G.Adj u.1 v.1, ⟨s(u.1, v.1), h⟩ ∈ S
  symm := ⟨by
    intro u v ⟨h, hS⟩; refine ⟨h.symm, ?_⟩; convert hS using 1; exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨by intro u ⟨h, _⟩; exact G.loopless.irrefl u.1 h⟩
/-- Definitional unfolding of `edgeSubgraph`. -/
lemma edgeSubgraph_def (G : SimpleGraph V) (S : Set G.edgeSet) :
    (edgeSubgraph G S).Adj =
      fun u v : edgeVertices G S ↦ ∃ h : G.Adj u.1 v.1, ⟨s(u.1, v.1), h⟩ ∈ S := rfl
/-- Adjacency characterization in `edgeSubgraph G S`. -/
@[simp, grind =] theorem edgeSubgraph_adj {G : SimpleGraph V} {S : Set G.edgeSet}
    {u v : edgeVertices G S} :
    (edgeSubgraph G S).Adj u v ↔ ∃ h : G.Adj u.1 v.1, ⟨s(u.1, v.1), h⟩ ∈ S := .rfl
/-- `edgeSubgraph G S` is a spanning subgraph of `G.induce (edgeVertices G S)`. -/
theorem edgeSubgraph_le_induce (G : SimpleGraph V) (S : Set G.edgeSet) :
    edgeSubgraph G S ≤ G.induce (edgeVertices G S) := fun _ _ ⟨h, _⟩ ↦ h
/-- Connectedness of `edgeSubgraph G S` implies connectedness of `G.induce (edgeVertices G S)`. -/
theorem connected_induce_of_connected_edgeSubgraph {G : SimpleGraph V} {S : Set G.edgeSet}
    (hconn : (edgeSubgraph G S).Connected) : (G.induce (edgeVertices G S)).Connected :=
  hconn.mono (edgeSubgraph_le_induce G S)

/-- Canonical bijection between `(edgeSubgraph G S).edgeSet` and `S`. -/
def edgeSubgraphEdgeEquiv (G : SimpleGraph V) (S : Set G.edgeSet) :
    (edgeSubgraph G S).edgeSet ≃ S where
  toFun e :=
    ⟨⟨e.1.map Subtype.val, by rcases e with ⟨z, hz⟩; induction z using Sym2.ind; exact hz.1⟩,
      by rcases e with ⟨z, hz⟩; induction z using Sym2.ind; exact hz.2⟩
  invFun s :=
    ⟨s.1.1.attachWith (fun v hv ↦ ⟨s.1, s.2, hv⟩), by
      rcases s with ⟨⟨z, hzG⟩, hzS⟩; induction z using Sym2.ind; exact ⟨hzG, hzS⟩⟩
  left_inv e := by rcases e with ⟨z, _⟩; ext1; induction z using Sym2.ind; rfl
  right_inv s := by rcases s with ⟨⟨_, _⟩, _⟩; ext1; ext1; exact Sym2.attachWith_map_subtypeVal _

/-- The family `\mathcal{S}_e` of edge subsets `S ⊆ G.edgeSet` containing `e` and closed under
`FormsInducedP3`. -/
@[expose] def closedEdgeFamily (G : SimpleGraph V) (e : G.edgeSet) : Set (Set G.edgeSet) :=
  {S : Set G.edgeSet | e ∈ S ∧ ∀ d ∉ S, ∀ s ∈ S, ¬ FormsInducedP3 G d s}
/-- Definitional unfolding of `closedEdgeFamily`. -/
lemma closedEdgeFamily_def (G : SimpleGraph V) (e : G.edgeSet) :
    closedEdgeFamily G e =
      {S : Set G.edgeSet | e ∈ S ∧ ∀ d ∉ S, ∀ s ∈ S, ¬ FormsInducedP3 G d s} := rfl
/-- Membership characterization for `closedEdgeFamily G e`. -/
@[simp, grind =] theorem mem_closedEdgeFamily_iff {G : SimpleGraph V} {e : G.edgeSet}
    {S : Set G.edgeSet} :
    S ∈ closedEdgeFamily G e ↔ e ∈ S ∧ ∀ d ∉ S, ∀ s ∈ S, ¬ FormsInducedP3 G d s := .rfl
/-- The full edge set `Set.univ` belongs to `closedEdgeFamily G e`. -/
theorem univ_mem_closedEdgeFamily (G : SimpleGraph V) (e : G.edgeSet) :
    Set.univ ∈ closedEdgeFamily G e := ⟨Set.mem_univ e, fun _ hd ↦ (hd (Set.mem_univ _)).elim⟩

/-- `\mathcal{S}_e` (`closedEdgeFamily G e`) is closed under binary intersection. -/
theorem inter_mem_closedEdgeFamily {G : SimpleGraph V} {e : G.edgeSet} {S T : Set G.edgeSet}
    (hS : S ∈ closedEdgeFamily G e) (hT : T ∈ closedEdgeFamily G e) :
    S ∩ T ∈ closedEdgeFamily G e :=
  ⟨⟨hS.1, hT.1⟩, fun d hd s hs hp3 ↦
    (not_and_or.mp hd).elim (fun hdS ↦ hS.2 d hdS s hs.1 hp3)
      (fun hdT ↦ hT.2 d hdT s hs.2 hp3)⟩

/-- `\mathcal{S}_e` (`closedEdgeFamily G e`) is closed under arbitrary set intersection. -/
theorem sInter_mem_closedEdgeFamily {G : SimpleGraph V} {e : G.edgeSet}
    {ℱ : Set (Set G.edgeSet)} (hℱ : ℱ ⊆ closedEdgeFamily G e) :
    ⋂₀ ℱ ∈ closedEdgeFamily G e := by
  refine ⟨fun S hS ↦ (hℱ hS).1, fun d hd s hs hp3 ↦ ?_⟩
  rw [Set.mem_sInter] at hd; push Not at hd
  obtain ⟨S, hS, hdS⟩ := hd; exact (hℱ hS).2 d hdS s (hs S hS) hp3

/-- The minimal `P₃`-closed edge set `S_e` containing `e`, defined as the intersection of
`closedEdgeFamily G e`. -/
@[expose] def minClosedEdges (G : SimpleGraph V) (e : G.edgeSet) : Set G.edgeSet :=
  ⋂₀ (closedEdgeFamily G e)
/-- Definitional unfolding of `minClosedEdges`. -/
lemma minClosedEdges_def (G : SimpleGraph V) (e : G.edgeSet) :
    minClosedEdges G e = ⋂₀ (closedEdgeFamily G e) := rfl
/-- `minClosedEdges G e` itself belongs to `closedEdgeFamily G e`. -/
theorem minClosedEdges_mem_closedEdgeFamily (G : SimpleGraph V) (e : G.edgeSet) :
    minClosedEdges G e ∈ closedEdgeFamily G e := sInter_mem_closedEdgeFamily Set.Subset.rfl
/-- Every edge `e` belongs to `minClosedEdges G e`. -/
@[simp] theorem self_mem_minClosedEdges {G : SimpleGraph V} (e : G.edgeSet) :
    e ∈ minClosedEdges G e := (minClosedEdges_mem_closedEdgeFamily G e).1
/-- `minClosedEdges G e` is always nonempty. -/
theorem minClosedEdges_nonempty (G : SimpleGraph V) (e : G.edgeSet) :
    (minClosedEdges G e).Nonempty := ⟨e, self_mem_minClosedEdges e⟩
/-- `minClosedEdges G e` is contained in every member `S` of `closedEdgeFamily G e`. -/
theorem minClosedEdges_subset {G : SimpleGraph V} {e : G.edgeSet} {S : Set G.edgeSet}
    (hS : S ∈ closedEdgeFamily G e) : minClosedEdges G e ⊆ S := Set.sInter_subset_of_mem hS

/-- On a finite vertex type, `minClosedEdges G e` has strictly fewer edges than any other member
`T ≠ minClosedEdges G e` of `closedEdgeFamily G e`. -/
theorem ncard_minClosedEdges_lt [Finite V] {G : SimpleGraph V} {e : G.edgeSet}
    {T : Set G.edgeSet} (hT : T ∈ closedEdgeFamily G e) (hne : T ≠ minClosedEdges G e) :
    (minClosedEdges G e).ncard < T.ncard :=
  Set.ncard_lt_ncard (ssubset_of_subset_of_ne (minClosedEdges_subset hT) hne.symm) T.toFinite

/-- Uniqueness of the member of `closedEdgeFamily G e` of minimum cardinality on a finite graph. -/
theorem existsUnique_minimal_ncard_closedEdgeFamily [Finite V] (G : SimpleGraph V)
    (e : G.edgeSet) :
    ∃! S : Set G.edgeSet,
      S ∈ closedEdgeFamily G e ∧ ∀ T ∈ closedEdgeFamily G e, S.ncard ≤ T.ncard := by
  refine ⟨minClosedEdges G e,
    ⟨minClosedEdges_mem_closedEdgeFamily G e,
      fun T hT ↦ Set.ncard_le_ncard (minClosedEdges_subset hT) T.toFinite⟩,
    fun S ⟨hS, hmin⟩ ↦ ?_⟩
  by_contra hne
  exact Nat.lt_irrefl _ ((ncard_minClosedEdges_lt hS hne).trans_le
    (hmin (minClosedEdges G e) (minClosedEdges_mem_closedEdgeFamily G e)))

/-- Membership in `minClosedEdges G e` coincides with `G.SameEdgeClass e f`. -/
theorem mem_minClosedEdges_iff_sameEdgeClass {G : SimpleGraph V} {e f : G.edgeSet} :
    f ∈ minClosedEdges G e ↔ G.SameEdgeClass e f := by
  constructor
  · intro hf
    refine minClosedEdges_subset (S := {d : G.edgeSet | G.SameEdgeClass e d})
      ⟨G.sameEdgeClass_refl e, fun d hd s hs hp3 ↦ hd ?_⟩ hf
    exact G.sameEdgeClass_trans hs
      (G.forcingAdj_symm (formsInducedP3_iff_forcingAdj_and_ne.mp hp3).1).sameEdgeClass
  · intro hsame
    rw [G.sameEdgeClass_iff_reflTransGen] at hsame
    induction hsame with
    | refl => exact self_mem_minClosedEdges e
    | @tail s d _ hsd ih =>
      rcases eq_or_ne d s with rfl | hne
      · exact ih
      · by_contra hd
        exact (minClosedEdges_mem_closedEdgeFamily G e).2 d hd s ih
          (formsInducedP3_iff_forcingAdj_and_ne.mpr ⟨G.forcingAdj_symm hsd, hne⟩)

end ClosedEdgeSets

/-! ### 3. Connectedness of `G[S_e]`, Edge Partition, Forced Chords, and Module Property -/

section PartitionAndModules

variable {V : Type*}

/-- For every edge `e : G.edgeSet`, the edge-induced subgraph `G[S_e]` is connected. -/
theorem connected_edgeSubgraph_minClosedEdges (G : SimpleGraph V) (e : G.edgeSet) :
    (edgeSubgraph G (minClosedEdges G e)).Connected := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with | _ u v =>
  let e₀ : G.edgeSet := ⟨s(u, v), hz⟩
  let H := edgeSubgraph G (minClosedEdges G e₀)
  let u' : edgeVertices G (minClosedEdges G e₀) :=
    ⟨u, mem_edgeVertices_left (self_mem_minClosedEdges e₀)⟩
  let v' : edgeVertices G (minClosedEdges G e₀) :=
    ⟨v, mem_edgeVertices_right (self_mem_minClosedEdges e₀)⟩
  have huv_adj : H.Adj u' v' := ⟨hz, self_mem_minClosedEdges e₀⟩
  let S₁ : Set G.edgeSet :=
    {f ∈ minClosedEdges G e₀ |
      ∀ (x : V) (hx : x ∈ edgeVertices G (minClosedEdges G e₀)),
        x ∈ (f : Sym2 V) → H.Reachable u' ⟨x, hx⟩}
  have hS₁_mem : S₁ ∈ closedEdgeFamily G e₀ := by
    refine ⟨⟨self_mem_minClosedEdges e₀, fun x hx hmem ↦ ?_⟩, fun d hd s hs hp3 ↦ ?_⟩
    · rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact SimpleGraph.Reachable.refl u'
      · exact huv_adj.reachable
    · have hd_min : d ∈ minClosedEdges G e₀ := by
        by_contra hd_not
        exact (minClosedEdges_mem_closedEdgeFamily G e₀).2 d hd_not s hs.1 hp3
      obtain ⟨a, b, c, _, _, hab, _, rfl, rfl⟩ := hp3
      have hb : b ∈ edgeVertices G (minClosedEdges G e₀) := mem_edgeVertices_left hs.1
      have ha : a ∈ edgeVertices G (minClosedEdges G e₀) := mem_edgeVertices_left hd_min
      have hreach_b : H.Reachable u' ⟨b, hb⟩ := hs.2 b hb (Sym2.mem_mk_left b c)
      have hadj_ba : H.Adj ⟨b, hb⟩ ⟨a, ha⟩ := by
        refine ⟨hab.symm, ?_⟩; convert hd_min using 1; exact Subtype.ext Sym2.eq_swap
      refine hd ⟨hd_min, fun x hx hmem ↦ ?_⟩
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hreach_b.trans hadj_ba.reachable
      · exact hreach_b
  have hreach : ∀ w : edgeVertices G (minClosedEdges G e₀), H.Reachable u' w := fun w ↦ by
    obtain ⟨f, hf, hw⟩ := w.2; exact (minClosedEdges_subset hS₁_mem hf).2 w.1 w.2 hw
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨u'⟩ }

/-- For every edge `e`, the induced subgraph `G.induce (edgeVertices G (minClosedEdges G e))` is
connected. -/
theorem connected_induce_edgeVertices_minClosedEdges (G : SimpleGraph V) (e : G.edgeSet) :
    (G.induce (edgeVertices G (minClosedEdges G e))).Connected :=
  connected_induce_of_connected_edgeSubgraph (connected_edgeSubgraph_minClosedEdges G e)

/-- If `d ∈ minClosedEdges G e`, then `minClosedEdges G d ⊆ minClosedEdges G e`. -/
theorem minClosedEdges_subset_of_mem {G : SimpleGraph V} {d e : G.edgeSet}
    (hd : d ∈ minClosedEdges G e) : minClosedEdges G d ⊆ minClosedEdges G e :=
  minClosedEdges_subset ⟨hd, (minClosedEdges_mem_closedEdgeFamily G e).2⟩

/-- Two edges `d` and `e` satisfy `S_d = S_e` if and only if `d ∈ S_e`. -/
theorem minClosedEdges_eq_iff_mem {G : SimpleGraph V} {d e : G.edgeSet} :
    minClosedEdges G d = minClosedEdges G e ↔ d ∈ minClosedEdges G e := by
  refine ⟨fun h ↦ h ▸ self_mem_minClosedEdges d, fun hd ↦ Set.Subset.antisymm
    (minClosedEdges_subset_of_mem hd) (minClosedEdges_subset_of_mem ?_)⟩
  rw [mem_minClosedEdges_iff_sameEdgeClass] at hd ⊢; exact G.sameEdgeClass_symm hd

/-- Any two minimal closed edge sets `S_d` and `S_e` are either equal or disjoint. -/
theorem minClosedEdges_eq_or_disjoint (G : SimpleGraph V) (d e : G.edgeSet) :
    minClosedEdges G d = minClosedEdges G e ∨
      Disjoint (minClosedEdges G d) (minClosedEdges G e) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_cases hne : (minClosedEdges G d ∩ minClosedEdges G e).Nonempty
  · obtain ⟨f, hfd, hfe⟩ := hne
    exact Or.inl ((minClosedEdges_eq_iff_mem.mpr hfd).symm.trans
      (minClosedEdges_eq_iff_mem.mpr hfe))
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Existence of a transversal subset `E' ⊆ G.edgeSet` whose sets `S_e` (`e ∈ E'`) partition
`G.edgeSet`. -/
theorem exists_edgeSet_transversal_minClosedEdges (G : SimpleGraph V) :
    ∃ E' : Set G.edgeSet,
      (⋃ e ∈ E', minClosedEdges G e) = Set.univ ∧ E'.PairwiseDisjoint (minClosedEdges G) := by
  let s : Setoid G.edgeSet := Setoid.ker (minClosedEdges G)
  refine ⟨Set.range (Quotient.out (s := s)), Set.eq_univ_of_forall fun f ↦ ?_,
    fun e₁ ⟨q₁, hq₁⟩ e₂ ⟨q₂, hq₂⟩ hne ↦ ?_⟩
  · let q : Quotient s := Quotient.mk s f
    have hout : minClosedEdges G (Quotient.out q) = minClosedEdges G f :=
      Quotient.exact (Quotient.out_eq q)
    exact Set.mem_biUnion ⟨q, rfl⟩ (hout.symm ▸ self_mem_minClosedEdges f)
  · subst hq₁ hq₂
    rcases minClosedEdges_eq_or_disjoint G (Quotient.out q₁) (Quotient.out q₂) with heq | hdisj
    · have hq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound heq
      exact (hne (congrArg Quotient.out hq)).elim
    · exact hdisj

/-- Dichromatic chord lemma: if `u ~ v` and `v ~ w` satisfy `S_{uv} ≠ S_{vw}`, then `G.Adj u w`. -/
theorem adj_of_minClosedEdges_ne {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w)
    (hne : minClosedEdges G ⟨s(u, v), huv⟩ ≠ minClosedEdges G ⟨s(v, w), hvw⟩) :
    G.Adj u w := by
  have huw_ne : u ≠ w := fun h ↦ by
    subst h
    exact hne (congrArg (minClosedEdges G) (Subtype.ext (Sym2.eq_swap : s(u, v) = s(v, u))))
  by_contra hnuw
  have hp3 : FormsInducedP3 G ⟨s(u, v), huv⟩ ⟨s(v, w), hvw⟩ :=
    (formsInducedP3_mk_iff huv hvw).mpr ⟨huw_ne, hnuw⟩
  have hmem : ⟨s(u, v), huv⟩ ∈ minClosedEdges G ⟨s(v, w), hvw⟩ := by
    by_contra hnot
    exact (minClosedEdges_mem_closedEdgeFamily G ⟨s(v, w), hvw⟩).2 _ hnot _
      (self_mem_minClosedEdges _) hp3
  exact hne (minClosedEdges_eq_iff_mem.mpr hmem)

/-- Any vertex `v ∉ V(S_e)` adjacent to some `u ∈ V(S_e)` is adjacent to every `w ∈ V(S_e)`. -/
theorem adj_all_edgeVertices_minClosedEdges_of_not_mem {G : SimpleGraph V} {e : G.edgeSet}
    {v u : V} (hv : v ∉ edgeVertices G (minClosedEdges G e))
    (hu : u ∈ edgeVertices G (minClosedEdges G e)) (hvu : G.Adj v u) :
    ∀ w ∈ edgeVertices G (minClosedEdges G e), G.Adj v w := by
  suffices ∀ (x y : edgeVertices G (minClosedEdges G e)),
      (edgeSubgraph G (minClosedEdges G e)).Walk x y → G.Adj v x.1 → G.Adj v y.1 by
    intro w hw
    obtain ⟨p⟩ := connected_edgeSubgraph_minClosedEdges G e ⟨u, hu⟩ ⟨w, hw⟩
    exact this ⟨u, hu⟩ ⟨w, hw⟩ p hvu
  intro x y p
  induction p with
  | nil => exact id
  | @cons a b _ hadj _ ih =>
    intro hva; obtain ⟨hab, hab_mem⟩ := hadj
    have hab_eq : minClosedEdges G ⟨s(a.1, b.1), hab⟩ = minClosedEdges G e :=
      minClosedEdges_eq_iff_mem.mpr hab_mem
    have hva_ne : minClosedEdges G ⟨s(v, a.1), hva⟩ ≠ minClosedEdges G ⟨s(a.1, b.1), hab⟩ :=
      fun heq ↦ hv (mem_edgeVertices_left (minClosedEdges_eq_iff_mem.mp (heq.trans hab_eq)))
    exact ih (adj_of_minClosedEdges_ne hva hab hva_ne)

/-- For every edge `e : G.edgeSet`, `edgeVertices G (minClosedEdges G e)` is a module of `G`. -/
theorem isModule_edgeVertices_minClosedEdges (G : SimpleGraph V) (e : G.edgeSet) :
    G.IsModule (edgeVertices G (minClosedEdges G e)) :=
  fun _ hv _ _ hx hy ↦
    ⟨fun hvx ↦ adj_all_edgeVertices_minClosedEdges_of_not_mem hv hx hvx _ hy,
      fun hvy ↦ adj_all_edgeVertices_minClosedEdges_of_not_mem hv hy hvy _ hx⟩

end PartitionAndModules

/-! ### 4. Equivalence Relation `\mathcal{C}_G` and Counting Colourings -/

section EquivalenceAndCounting

variable {V : Type*}

/-- The edge relation `\mathcal{C}_G`: `ColorSameRel G e f` holds when `c e = c f` in every
quasi-transitive `2`-edge-colouring `c` of `G`. -/
@[expose] def ColorSameRel (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  ∀ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c → c e = c f
/-- Definitional unfolding of `ColorSameRel`. -/
lemma colorSameRel_def (G : SimpleGraph V) (e f : G.edgeSet) :
    ColorSameRel G e f = ∀ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c → c e = c f :=
  rfl
/-- Logical characterization of `ColorSameRel`. -/
@[grind =] theorem colorSameRel_iff {G : SimpleGraph V} {e f : G.edgeSet} :
    ColorSameRel G e f ↔ ∀ c : G.EdgeLabeling Bool, IsQuasiTransitiveColoring G c → c e = c f :=
  .rfl
/-- `ColorSameRel G` is reflexive. -/
@[refl, simp] theorem colorSameRel_refl (G : SimpleGraph V) (e : G.edgeSet) :
    ColorSameRel G e e := fun _ _ ↦ rfl
/-- `ColorSameRel G` is symmetric. -/
@[symm] theorem colorSameRel_symm {G : SimpleGraph V} {e f : G.edgeSet} (h : ColorSameRel G e f) :
    ColorSameRel G f e := fun c hc ↦ (h c hc).symm
/-- `ColorSameRel G` is transitive. -/
@[trans] theorem colorSameRel_trans {G : SimpleGraph V} {e f g : G.edgeSet}
    (h₁ : ColorSameRel G e f) (h₂ : ColorSameRel G f g) : ColorSameRel G e g :=
  fun c hc ↦ (h₁ c hc).trans (h₂ c hc)
/-- `ColorSameRel G` is an equivalence relation on `G.edgeSet`. -/
theorem equivalence_colorSameRel (G : SimpleGraph V) : Equivalence (ColorSameRel G) :=
  ⟨colorSameRel_refl G, colorSameRel_symm, colorSameRel_trans⟩

/-- Setoid on `G.edgeSet` induced by `ColorSameRel G`. -/
@[expose] def colorSameSetoid (G : SimpleGraph V) : Setoid G.edgeSet where
  r := ColorSameRel G
  iseqv := equivalence_colorSameRel G
/-- Relation unfolding for `colorSameSetoid G`. -/
@[simp] theorem colorSameSetoid_r (G : SimpleGraph V) (e f : G.edgeSet) :
    (colorSameSetoid G).r e f ↔ ColorSameRel G e f := .rfl

/-- Quotient type of `\mathcal{C}_G`-equivalence classes of edges of `G`. -/
@[expose] def ColorEquivClass (G : SimpleGraph V) : Type _ := Quotient (colorSameSetoid G)
/-- `Finite` instance for `ColorEquivClass G` when `V` is finite. -/
instance instFiniteColorEquivClass [Finite V] (G : SimpleGraph V) :
    Finite (ColorEquivClass G) := by
  cases nonempty_fintype V; classical exact Quotient.finite (colorSameSetoid G)
/-- `Fintype` instance for `ColorEquivClass G` when `V` is a `Fintype`. -/
noncomputable instance instFintypeColorEquivClass [Fintype V] (G : SimpleGraph V) :
    Fintype (ColorEquivClass G) := Fintype.ofFinite (ColorEquivClass G)

/-- Equivalence class `[e]_{\mathcal{C}}` of an edge `e` as a subset of `G.edgeSet`. -/
@[expose] def colorEquivClassSet (G : SimpleGraph V) (e : G.edgeSet) : Set G.edgeSet :=
  {f | ColorSameRel G e f}
/-- Definitional unfolding of `colorEquivClassSet`. -/
lemma colorEquivClassSet_def (G : SimpleGraph V) (e : G.edgeSet) :
    colorEquivClassSet G e = {f | ColorSameRel G e f} := rfl
/-- Membership characterization for `colorEquivClassSet G e`. -/
@[simp, grind =] theorem mem_colorEquivClassSet_iff {G : SimpleGraph V} {e f : G.edgeSet} :
    f ∈ colorEquivClassSet G e ↔ ColorSameRel G e f := .rfl

private theorem isQuasiTransitiveColoring_indicator {G : SimpleGraph V} {e : G.edgeSet}
    {S : Set G.edgeSet} (hS : S ∈ closedEdgeFamily G e) [DecidablePred (· ∈ S)] :
    IsQuasiTransitiveColoring G (fun d ↦ decide (d ∈ S)) := by
  intro x y z hxy hyz hne
  let d₁ : G.edgeSet := ⟨s(x, y), hxy⟩; let d₂ : G.edgeSet := ⟨s(y, z), hyz⟩
  have hxz_ne : x ≠ z := fun h ↦ by
    subst h
    exact hne (congrArg (fun d : G.edgeSet ↦ decide (d ∈ S))
      (Subtype.ext (Sym2.eq_swap : s(x, y) = s(y, x))))
  by_contra hnxz
  have hp3 : FormsInducedP3 G d₁ d₂ := (formsInducedP3_mk_iff hxy hyz).mpr ⟨hxz_ne, hnxz⟩
  by_cases hd₁ : d₁ ∈ S <;> by_cases hd₂ : d₂ ∈ S
  · exact hne (by simp [SimpleGraph.EdgeLabeling.get, d₁, d₂, hd₁, hd₂])
  · exact hS.2 d₂ hd₂ d₁ hd₁ (formsInducedP3_symm hp3)
  · exact hS.2 d₁ hd₁ d₂ hd₂ hp3
  · exact hne (by simp [SimpleGraph.EdgeLabeling.get, d₁, d₂, hd₁, hd₂])

/-- For every graph `G` and edge `e`, `[e]_{\mathcal{C}}` equals `S_e` (`minClosedEdges G e`). -/
theorem colorEquivClassSet_eq_minClosedEdges (G : SimpleGraph V) (e : G.edgeSet) :
    colorEquivClassSet G e = minClosedEdges G e := by
  classical
  refine Set.Subset.antisymm (fun f hf ↦ ?_) ?_
  · have heq := hf _ (isQuasiTransitiveColoring_indicator (minClosedEdges_mem_closedEdgeFamily G e))
    simpa [self_mem_minClosedEdges e] using heq.symm
  · refine minClosedEdges_subset ⟨colorSameRel_refl G e, fun d hd s hs hp3 ↦ hd ?_⟩
    exact fun c hc ↦ (hs c hc).trans (hc.eq_of_formsInducedP3 hp3).symm

/-- `ColorSameRel G e f` holds if and only if `f ∈ minClosedEdges G e`. -/
theorem colorSameRel_iff_mem_minClosedEdges {G : SimpleGraph V} {e f : G.edgeSet} :
    ColorSameRel G e f ↔ f ∈ minClosedEdges G e := by
  rw [← mem_colorEquivClassSet_iff, colorEquivClassSet_eq_minClosedEdges]
/-- `ColorSameRel G e f` coincides with Gallai's `G.SameEdgeClass e f`. -/
theorem colorSameRel_iff_sameEdgeClass {G : SimpleGraph V} {e f : G.edgeSet} :
    ColorSameRel G e f ↔ G.SameEdgeClass e f := by
  rw [colorSameRel_iff_mem_minClosedEdges, mem_minClosedEdges_iff_sameEdgeClass]
/-- Canonical equivalence between `ColorEquivClass G` and Gallai's `G.EdgeClass`. -/
@[expose] def colorEquivClassEquivEdgeClass (G : SimpleGraph V) :
    ColorEquivClass G ≃ G.EdgeClass :=
  Quotient.congr (Equiv.refl G.edgeSet) fun _ _ ↦ colorSameRel_iff_sameEdgeClass
/-- `colorEquivClassEquivEdgeClass` maps `[e]_{\mathcal{C}}` to the Gallai edge class of `e`. -/
@[simp] theorem colorEquivClassEquivEdgeClass_mk (G : SimpleGraph V) (e : G.edgeSet) :
    colorEquivClassEquivEdgeClass G (Quotient.mk (colorSameSetoid G) e) =
      Quotient.mk G.edgeClassSetoid e := rfl

/-- Canonical equivalence between quasi-transitive `2`-edge-colourings of `G` and `Bool`
assignments on `ColorEquivClass G`. -/
@[expose] def quasiTransitiveColoringEquivFun (G : SimpleGraph V) :
    QuasiTransitiveColoring G ≃ (ColorEquivClass G → Bool) where
  toFun c := Quotient.lift c.coloring fun _ _ hef ↦ hef c.coloring c.isQuasiTransitive
  invFun φ :=
    { coloring := fun e ↦ φ (Quotient.mk (colorSameSetoid G) e)
      isQuasiTransitive := by
        intro x y z hxy hyz hne
        apply adj_of_minClosedEdges_ne hxy hyz fun heq ↦ ?_
        have hrel : ColorSameRel G ⟨s(x, y), hxy⟩ ⟨s(y, z), hyz⟩ :=
          colorSameRel_iff_mem_minClosedEdges.mpr (heq ▸ self_mem_minClosedEdges _)
        exact hne (congrArg φ (Quotient.sound hrel)) }
  left_inv _ := QuasiTransitiveColoring.ext rfl
  right_inv φ := by funext q; induction q using Quotient.inductionOn; rfl
/-- Evaluating `quasiTransitiveColoringEquivFun G c` on the class of `e` yields `c e`. -/
@[simp, grind =] theorem quasiTransitiveColoringEquivFun_apply_mk (G : SimpleGraph V)
    (c : QuasiTransitiveColoring G) (e : G.edgeSet) :
    quasiTransitiveColoringEquivFun G c (Quotient.mk (colorSameSetoid G) e) = c e := rfl
/-- Evaluating `(quasiTransitiveColoringEquivFun G).symm φ` on `e` applies `φ` to `[e]`. -/
@[simp, grind =] theorem quasiTransitiveColoringEquivFun_symm_apply (G : SimpleGraph V)
    (φ : ColorEquivClass G → Bool) (e : G.edgeSet) :
    (quasiTransitiveColoringEquivFun G).symm φ e = φ (Quotient.mk (colorSameSetoid G) e) := rfl

/-- If `\mathcal{C}_G` has `k` equivalence classes on a finite graph `G`, then `G` admits `2 ^ k`
quasi-transitive `2`-edge-colourings. -/
theorem card_quasiTransitiveColoring_eq_two_pow [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : Nat.card (ColorEquivClass G) = k) :
    Nat.card (QuasiTransitiveColoring G) = 2 ^ k := by
  rw [Nat.card_congr (quasiTransitiveColoringEquivFun G), Nat.card_fun, hk,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A simple graph `G` is properly quasi-transitively colourable iff `ColorEquivClass G` is
`Nontrivial`. -/
theorem isProperlyQTColorable_iff_nontrivial_colorEquivClass {G : SimpleGraph V} :
    IsProperlyQTColorable G ↔ Nontrivial (ColorEquivClass G) := by
  constructor
  · rintro ⟨c, hc, hnt⟩
    obtain ⟨e, f, hef⟩ := not_isTrivialColoring_iff.mp hnt
    exact ⟨⟨Quotient.mk (colorSameSetoid G) e, Quotient.mk (colorSameSetoid G) f,
      fun heq ↦ hef (Quotient.exact heq c hc)⟩⟩
  · rintro ⟨q₁, q₂, hne⟩; classical
    induction q₁ using Quotient.inductionOn with | h e =>
    induction q₂ using Quotient.inductionOn with | h f =>
    let c := (quasiTransitiveColoringEquivFun G).symm
      (fun q ↦ decide (q = Quotient.mk (colorSameSetoid G) e))
    have hce : c.coloring e = true := decide_eq_true rfl
    have hcf : c.coloring f = false := decide_eq_false hne.symm
    exact ⟨c.coloring, c.isQuasiTransitive,
      not_isTrivialColoring_iff.mpr ⟨e, f, by rw [hce, hcf]; decide⟩⟩

/-- On a finite vertex type, `IsProperlyQTColorable G ↔ 2 ≤ Nat.card (ColorEquivClass G)`. -/
theorem isProperlyQTColorable_iff_two_le_card_colorEquivClass [Finite V] {G : SimpleGraph V} :
    IsProperlyQTColorable G ↔ 2 ≤ Nat.card (ColorEquivClass G) := by
  cases nonempty_fintype V
  rw [isProperlyQTColorable_iff_nontrivial_colorEquivClass, Nat.card_eq_fintype_card,
    ← Fintype.one_lt_card_iff_nontrivial]; omega

private theorem two_add_card_nontrivial_eq_two_pow [Finite V] {G : SimpleGraph V}
    [Nonempty (ColorEquivClass G)] :
    2 + Nat.card
      {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} =
      2 ^ Nat.card (ColorEquivClass G) := by
  cases nonempty_fintype V; classical
  obtain ⟨q₀⟩ := ‹Nonempty (ColorEquivClass G)›
  induction q₀ using Quotient.inductionOn with | h e₀ =>
  let heqv_nontriv :
      {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} ≃
        {c : QuasiTransitiveColoring G // ¬ IsTrivialColoring G c.coloring} :=
    ⟨fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩, fun c ↦ ⟨c.1.coloring, c.1.isQuasiTransitive, c.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let heqv_triv : Bool ≃ {c : QuasiTransitiveColoring G // IsTrivialColoring G c.coloring} :=
    ⟨fun b ↦ ⟨QuasiTransitiveColoring.const G b,
        QuasiTransitiveColoring.isTrivialColoring_const G b⟩, fun c ↦ c.1 e₀, fun _ ↦ rfl,
      fun ⟨c, hc⟩ ↦ Subtype.ext (QuasiTransitiveColoring.ext (funext fun e ↦ hc e₀ e))⟩
  have hsum : Fintype.card {c : QuasiTransitiveColoring G // IsTrivialColoring G c.coloring} +
      Fintype.card {c : QuasiTransitiveColoring G // ¬ IsTrivialColoring G c.coloring} =
      Fintype.card (QuasiTransitiveColoring G) := by
    simpa [Fintype.card_sum] using Fintype.card_congr
      (Equiv.sumCompl fun c : QuasiTransitiveColoring G ↦ IsTrivialColoring G c.coloring)
  have htriv : Fintype.card {c : QuasiTransitiveColoring G // IsTrivialColoring G c.coloring} = 2 :=
    by simpa using (Fintype.card_congr heqv_triv).symm
  have hnontriv : Nat.card
      {c : G.EdgeLabeling Bool // IsQuasiTransitiveColoring G c ∧ ¬ IsTrivialColoring G c} =
      Fintype.card {c : QuasiTransitiveColoring G // ¬ IsTrivialColoring G c.coloring} :=
    (Nat.card_congr heqv_nontriv).trans Nat.card_eq_fintype_card
  have htot : Fintype.card (QuasiTransitiveColoring G) = 2 ^ Nat.card (ColorEquivClass G) :=
    Nat.card_eq_fintype_card.symm.trans (card_quasiTransitiveColoring_eq_two_pow rfl)
  omega

/-- On a finite vertex type, `IsUniquelyQTColorable G ↔ Nat.card (ColorEquivClass G) = 2`. -/
theorem isUniquelyQTColorable_iff_card_colorEquivClass_eq_two [Finite V] {G : SimpleGraph V} :
    IsUniquelyQTColorable G ↔ Nat.card (ColorEquivClass G) = 2 := by
  by_cases hne : Nonempty (ColorEquivClass G)
  · rw [isUniquelyQTColorable_iff]
    have hsum := two_add_card_nontrivial_eq_two_pow (G := G)
    exact ⟨fun _ ↦ Nat.pow_right_injective le_rfl (by omega : 2 ^ _ = 2 ^ 2),
      fun hk ↦ by rw [hk] at hsum; omega⟩
  · have hemp : IsEmpty (ColorEquivClass G) := not_nonempty_iff.mp hne
    have hcard0 : Nat.card (ColorEquivClass G) = 0 := Nat.card_of_isEmpty
    refine ⟨fun hu ↦ ?_, fun _ ↦ by omega⟩
    obtain ⟨q₁, _, _⟩ :=
      isProperlyQTColorable_iff_nontrivial_colorEquivClass.mp hu.isProperlyQTColorable
    exact (hemp.false q₁).elim

end EquivalenceAndCounting

/-! ### 5. Alternating Threshold Graphs with `k` Equivalence Classes -/

section AlternatingThreshold

/-- Alternating creation threshold graph on `Fin (2 * k)`: distinct vertices `u ≠ v` are adjacent
iff `max u.1 v.1 % 2 = 1` (alternating isolated even vertices and universal odd vertices). -/
@[expose] def alternatingThresholdGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧ max u.1 v.1 % 2 = 1
  symm := ⟨by intro u v ⟨hne, hmod⟩; exact ⟨hne.symm, by rwa [max_comm]⟩⟩
  loopless := ⟨by intro u ⟨hne, _⟩; exact hne rfl⟩
/-- Adjacency characterization in `alternatingThresholdGraph k`. -/
@[simp, grind =] theorem alternatingThresholdGraph_adj {k : ℕ} {u v : Fin (2 * k)} :
    (alternatingThresholdGraph k).Adj u v ↔ u ≠ v ∧ max u.1 v.1 % 2 = 1 := .rfl

private lemma alternatingCreationSeq_length :
    ∀ k : ℕ, (List.replicate k [false, true]).flatten.length = 2 * k
  | 0 => rfl
  | m + 1 => by
    have hcons : (List.replicate (m + 1) [false, true]).flatten =
        false :: true :: (List.replicate m [false, true]).flatten := rfl
    rw [hcons, List.length_cons, List.length_cons, alternatingCreationSeq_length m]; omega

private lemma alternatingCreationSeq_getElem :
    ∀ (k m : ℕ) (hm : m < (List.replicate k [false, true]).flatten.length),
      (List.replicate k [false, true]).flatten[m]'hm = decide (m % 2 = 1)
  | 0, _, hm => by simp at hm
  | _ + 1, 0, _ | _ + 1, 1, _ => rfl
  | k + 1, m + 2, hm => by
    have hm' : m < (List.replicate k [false, true]).flatten.length := by
      rw [alternatingCreationSeq_length] at hm ⊢; omega
    have hstep : (List.replicate (k + 1) [false, true]).flatten[m + 2]'hm =
        (List.replicate k [false, true]).flatten[m]'hm' := rfl
    rw [hstep, alternatingCreationSeq_getElem k m hm', Nat.add_mod_right m 2]

/-- Explicit isomorphism identifying `alternatingThresholdGraph k` with
`SimpleGraph.creationThresholdGraph (List.replicate k [false, true]).flatten`. -/
def alternatingThresholdGraphIsoCreation (k : ℕ) :
    alternatingThresholdGraph k ≃g
      SimpleGraph.creationThresholdGraph (List.replicate k [false, true]).flatten where
  toEquiv := finCongr (alternatingCreationSeq_length k).symm
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.creationThresholdGraph_adj, alternatingThresholdGraph_adj, ne_eq,
      Fin.ext_iff]
    refine and_congr_right fun _ ↦ ?_
    have hget := alternatingCreationSeq_getElem k
      (max ((finCongr (alternatingCreationSeq_length k).symm) u).1
        ((finCongr (alternatingCreationSeq_length k).symm) v).1)
      (max_lt ((finCongr (alternatingCreationSeq_length k).symm) u).isLt
        ((finCongr (alternatingCreationSeq_length k).symm) v).isLt)
    rw [hget]; simp

/-- For `1 ≤ k`, `alternatingThresholdGraph k` is connected (vertex `2 * k - 1` is universal). -/
theorem connected_alternatingThresholdGraph {k : ℕ} (hk : 1 ≤ k) :
    (alternatingThresholdGraph k).Connected := by
  let vLast : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  refine SimpleGraph.Connected.of_isUniversal (v := vLast) fun w hne ↦ ⟨hne, ?_⟩
  have hw := w.isLt; dsimp [vLast]; rw [max_eq_left (by omega)]; omega
/-- Every `alternatingThresholdGraph k` is a threshold graph. -/
theorem isThresholdGraph_alternatingThresholdGraph (k : ℕ) :
    (alternatingThresholdGraph k).IsThresholdGraph :=
  (alternatingThresholdGraphIsoCreation k).isThresholdGraph_iff.mpr
    (SimpleGraph.isThresholdGraph_creationThresholdGraph _)
/-- Every `alternatingThresholdGraph k` is a split graph. -/
theorem isSplit_alternatingThresholdGraph (k : ℕ) : (alternatingThresholdGraph k).IsSplit := by
  refine SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl.mpr
    ⟨{u : Fin (2 * k) | u.1 % 2 = 1}, fun u hu v hv hne ↦ ⟨hne, ?_⟩,
      fun u hu v hv _ ⟨_, hmod⟩ ↦ ?_⟩
  · rcases max_choice u.1 v.1 with h | h <;> rw [h] <;> assumption
  · rcases max_choice u.1 v.1 with h | h <;> rw [h] at hmod <;> [exact hu hmod; exact hv hmod]
/-- Every `alternatingThresholdGraph k` is a comparability graph. -/
theorem isComparabilityGraph_alternatingThresholdGraph (k : ℕ) :
    (alternatingThresholdGraph k).IsComparabilityGraph := by
  let D : Digraph (Fin (2 * k)) := ⟨fun u v ↦ (alternatingThresholdGraph k).Adj u v ∧ u < v⟩
  refine SimpleGraph.isComparabilityGraph_iff.mpr ⟨D, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨by ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
      iff_false, D]; exact fun ⟨⟨_, hlt⟩, _, hgt⟩ ↦ lt_asymm hlt hgt, ?_⟩
    ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, D]
    exact ⟨fun h ↦ h.elim And.left fun h' ↦ h'.1.symm, fun hadj ↦
      (lt_or_gt_of_ne hadj.ne).elim (fun hlt ↦ Or.inl ⟨hadj, hlt⟩)
        (fun hgt ↦ Or.inr ⟨hadj.symm, hgt⟩)⟩
  · intro u v w ⟨_, huv⟩ ⟨⟨_, hmod⟩, hvw⟩
    have huw : u < w := lt_trans huv hvw
    have hmax_vw : max v.1 w.1 = w.1 := max_eq_right (le_of_lt (Fin.lt_def.mp hvw))
    have hmax_uw : max u.1 w.1 = w.1 := max_eq_right (le_of_lt (Fin.lt_def.mp huw))
    exact ⟨⟨ne_of_lt huw, by rw [hmax_uw, ← hmax_vw]; exact hmod⟩, huw⟩

private def alternatingEdgeLayer {k : ℕ} (e : (alternatingThresholdGraph k).edgeSet) : Fin k :=
  Sym2.lift
    ⟨fun u v : Fin (2 * k) ↦ ⟨max u.1 v.1 / 2, by have := u.isLt; have := v.isLt; omega⟩,
      fun u v ↦ by ext; dsimp; rw [max_comm]⟩ e.1
@[simp] private lemma alternatingEdgeLayer_mk {k : ℕ} {u v : Fin (2 * k)}
    (huv : (alternatingThresholdGraph k).Adj u v) :
    alternatingEdgeLayer ⟨s(u, v), huv⟩ =
      ⟨max u.1 v.1 / 2, by have := u.isLt; have := v.isLt; omega⟩ := rfl
private def altEvenVert {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.1, by have := i.isLt; omega⟩
private def altOddVert {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.1 + 1, by have := i.isLt; omega⟩
private lemma alternatingAnchorEdge_adj {k : ℕ} (i : Fin k) :
    (alternatingThresholdGraph k).Adj (altEvenVert i) (altOddVert i) := by
  refine ⟨Fin.ne_of_val_ne (by dsimp [altEvenVert, altOddVert]; omega), ?_⟩
  dsimp [altEvenVert, altOddVert]; rw [max_eq_right (by omega)]; omega
private def alternatingAnchorEdge {k : ℕ} (i : Fin k) : (alternatingThresholdGraph k).edgeSet :=
  ⟨s(altEvenVert i, altOddVert i), alternatingAnchorEdge_adj i⟩
private lemma alternatingEdgeLayer_anchor {k : ℕ} (i : Fin k) :
    alternatingEdgeLayer (alternatingAnchorEdge i) = i := by
  ext; change max (2 * i.1) (2 * i.1 + 1) / 2 = i.1; rw [max_eq_right (by omega)]; omega

private lemma colorSameRel_anchor_of_layer {k : ℕ} (e : (alternatingThresholdGraph k).edgeSet) :
    ColorSameRel (alternatingThresholdGraph k) e
      (alternatingAnchorEdge (alternatingEdgeLayer e)) := by
  rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
  have huv : (alternatingThresholdGraph k).Adj u v := hz
  let i : Fin k := alternatingEdgeLayer ⟨s(u, v), huv⟩
  have hmax_odd : max u.1 v.1 = 2 * i.1 + 1 := by
    have hmod := huv.2; have hi : i.1 = max u.1 v.1 / 2 := rfl; omega
  suffices ∀ (w t : Fin (2 * k)) (hwt : (alternatingThresholdGraph k).Adj w t),
      w.1 < 2 * i.1 + 1 → t = altOddVert i →
        ColorSameRel (alternatingThresholdGraph k) ⟨s(w, t), hwt⟩ (alternatingAnchorEdge i) by
    rcases max_choice u.1 v.1 with hmu | hmv
    · have hv_lt : v.1 < 2 * i.1 + 1 := by
        have hne : v.1 ≠ u.1 := Fin.val_ne_of_ne huv.1.symm; omega
      have hswap : (⟨s(u, v), huv⟩ : (alternatingThresholdGraph k).edgeSet) =
          ⟨s(v, u), huv.symm⟩ := Subtype.ext Sym2.eq_swap
      have hi_swap : alternatingEdgeLayer ⟨s(v, u), huv.symm⟩ = i := by
        ext; dsimp [i]; rw [max_comm]
      rw [hswap, hi_swap]; exact this v u huv.symm hv_lt (Fin.ext (hmu.symm.trans hmax_odd))
    · have hu_lt : u.1 < 2 * i.1 + 1 := by
        have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv.1; omega
      exact this u v huv hu_lt (Fin.ext (hmv.symm.trans hmax_odd))
  rintro w _ hwt hw_lt rfl
  rcases eq_or_lt_of_le (by omega : w.1 ≤ 2 * i.1) with hw_eq | hw_lt'
  · obtain rfl : w = altEvenVert i := Fin.ext hw_eq; exact colorSameRel_refl _ _
  · rw [colorSameRel_iff_sameEdgeClass]
    have hadj_anc := (alternatingAnchorEdge_adj i).symm
    have hnadj_wi : ¬ (alternatingThresholdGraph k).Adj w (altEvenVert i) := by
      rintro ⟨_, hmod⟩; dsimp [altEvenVert] at hmod; rw [max_eq_right (by omega)] at hmod; omega
    have hanc_eq : (⟨s(altOddVert i, altEvenVert i), hadj_anc⟩ :
        (alternatingThresholdGraph k).edgeSet) = alternatingAnchorEdge i :=
      Subtype.ext Sym2.eq_swap
    exact hanc_eq ▸ (SimpleGraph.forcingAdj_of_p3 hwt hadj_anc hnadj_wi).sameEdgeClass

private lemma alternatingEdgeLayer_eq_of_colorSameRel {k : ℕ}
    {e f : (alternatingThresholdGraph k).edgeSet}
    (hrel : ColorSameRel (alternatingThresholdGraph k) e f) :
    alternatingEdgeLayer e = alternatingEdgeLayer f := by
  let c : (alternatingThresholdGraph k).EdgeLabeling Bool :=
    fun d ↦ decide (alternatingEdgeLayer d = alternatingEdgeLayer e)
  have hc : IsQuasiTransitiveColoring (alternatingThresholdGraph k) c := by
    intro x y z hxy hyz hne
    have hxz_ne : x ≠ z := fun h ↦ by
      subst h; exact hne (congrArg c (Subtype.ext (Sym2.eq_swap : s(x, y) = s(y, x))))
    have hlayer_ne :
        alternatingEdgeLayer ⟨s(x, y), hxy⟩ ≠ alternatingEdgeLayer ⟨s(y, z), hyz⟩ :=
      fun hl ↦ hne (congrArg (fun l ↦ decide (l = alternatingEdgeLayer e)) hl)
    have hmax_ne : max x.1 y.1 ≠ max y.1 z.1 := fun hm ↦ hlayer_ne (by ext; simp [hm])
    have hmod_xy := hxy.2; have hmod_yz := hyz.2; exact ⟨hxz_ne, by omega⟩
  have hval : decide (alternatingEdgeLayer e = alternatingEdgeLayer e) =
      decide (alternatingEdgeLayer f = alternatingEdgeLayer e) := hrel c hc
  rw [decide_eq_true rfl] at hval; exact (of_decide_eq_true hval.symm).symm

/-- Canonical equivalence `ColorEquivClass (alternatingThresholdGraph k) ≃ Fin k`. -/
def colorEquivClassAlternatingEquiv (k : ℕ) :
    ColorEquivClass (alternatingThresholdGraph k) ≃ Fin k where
  toFun := Quotient.lift alternatingEdgeLayer fun _ _ ↦ alternatingEdgeLayer_eq_of_colorSameRel
  invFun i := Quotient.mk (colorSameSetoid _) (alternatingAnchorEdge i)
  left_inv q := by
    induction q using Quotient.inductionOn with | h e =>
    exact Quotient.sound (colorSameRel_symm (colorSameRel_anchor_of_layer e))
  right_inv i := alternatingEdgeLayer_anchor i
/-- `alternatingThresholdGraph k` has exactly `k` `\mathcal{C}_G`-equivalence classes. -/
theorem card_colorEquivClass_alternatingThresholdGraph (k : ℕ) :
    Nat.card (ColorEquivClass (alternatingThresholdGraph k)) = k :=
  (Nat.card_congr (colorEquivClassAlternatingEquiv k)).trans (Nat.card_fin k)

/-- For every `k ≥ 1`, there exists a connected simple graph `G` on `Fin (2 * k)` that is
simultaneously a threshold graph, a split graph, and a comparability graph, with
`Nat.card (ColorEquivClass G) = k`. -/
theorem exists_graph_card_colorEquivClass_eq :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected ∧ G.IsThresholdGraph ∧ G.IsSplit ∧ G.IsComparabilityGraph ∧
          Nat.card (ColorEquivClass G) = k :=
  fun k hk ↦ ⟨2 * k, alternatingThresholdGraph k, connected_alternatingThresholdGraph hk,
    isThresholdGraph_alternatingThresholdGraph k, isSplit_alternatingThresholdGraph k,
    isComparabilityGraph_alternatingThresholdGraph k,
    card_colorEquivClass_alternatingThresholdGraph k⟩

end AlternatingThreshold

/-! ### 5. Six-Vertex Quasi-Transitive 2-Edge-Colouring Witnesses -/

section FigQT2ECWitnesses

/-- Symmetric Boolean indicator for the four solid (`B`) edges `{0–4, 2–4, 0–5, 4–5}` of the
twelve-edge six-vertex witness graph on `Fin 6`. -/
@[expose] def figQT2ECLeftSolidAdj : Fin 6 → Fin 6 → Bool
  | 0, 4 | 4, 0 | 2, 4 | 4, 2 | 0, 5 | 5, 0 | 4, 5 | 5, 4 => true
  | _, _ => false

/-- Symmetric Boolean indicator for the eight dotted (`R`) edges
`{0–1, 1–2, 1–5, 3–4, 0–3, 1–4, 2–3, 3–5}` of the twelve-edge six-vertex witness graph on
`Fin 6`. -/
@[expose] def figQT2ECLeftDottedAdj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 1, 5 | 5, 1 | 3, 4 | 4, 3
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 3 | 3, 2 | 3, 5 | 5, 3 => true
  | _, _ => false

/-- The twelve-edge six-vertex simple graph on `Fin 6` carrying a non-trivial quasi-transitive
`2`-edge-colouring. -/
@[expose] def figQT2ECLeftGraph : SimpleGraph (Fin 6) where
  Adj a b := (figQT2ECLeftSolidAdj a b || figQT2ECLeftDottedAdj a b) = true
  symm := ⟨fun a b h ↦ by revert h; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨fun a h ↦ by revert h; fin_cases a <;> decide⟩

/-- Decidability of adjacency in `figQT2ECLeftGraph`. -/
instance instDecidableRelFigQT2ECLeftGraphAdj : DecidableRel figQT2ECLeftGraph.Adj :=
  fun a b ↦ inferInstanceAs
    (Decidable ((figQT2ECLeftSolidAdj a b || figQT2ECLeftDottedAdj a b) = true))

/-- The non-trivial `Bool`-valued `2`-edge-colouring of `figQT2ECLeftGraph` assigning `true` (`B`)
to `{0–4, 2–4, 0–5, 4–5}` and `false` (`R`) to the remaining eight edges. -/
@[expose] def figQT2ECLeftColoring : figQT2ECLeftGraph.EdgeLabeling Bool :=
  fun e ↦ Sym2.lift ⟨figQT2ECLeftSolidAdj, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩ e.1

/-- `figQT2ECLeftColoring` is a quasi-transitive `2`-edge-colouring of `figQT2ECLeftGraph`. -/
theorem isQuasiTransitiveColoring_figQT2ECLeftColoring :
    IsQuasiTransitiveColoring figQT2ECLeftGraph figQT2ECLeftColoring := by
  intro x y z hxy hyz hne
  revert hxy hyz hne; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- `figQT2ECLeftColoring` is non-trivial (assigns distinct colours to `0–4` and `0–1`). -/
theorem not_isTrivialColoring_figQT2ECLeftColoring :
    ¬ IsTrivialColoring figQT2ECLeftGraph figQT2ECLeftColoring := by
  intro htriv
  have h := htriv ⟨s(0, 4), by decide⟩ ⟨s(0, 1), by decide⟩
  revert h; decide

/-- `figQT2ECLeftGraph` is connected and properly quasi-transitively `2`-edge-colourable. -/
theorem isProperlyQTColorable_figQT2ECLeftGraph :
    figQT2ECLeftGraph.Connected ∧ IsProperlyQTColorable figQT2ECLeftGraph := by
  refine ⟨⟨fun a b ↦ ?_⟩, figQT2ECLeftColoring, isQuasiTransitiveColoring_figQT2ECLeftColoring,
    not_isTrivialColoring_figQT2ECLeftColoring⟩
  have h0 : ∀ x : Fin 6, figQT2ECLeftGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact .refl _
    · exact (show figQT2ECLeftGraph.Adj 0 1 by decide).reachable
    · exact (show figQT2ECLeftGraph.Adj 0 1 by decide).reachable.trans
        (show figQT2ECLeftGraph.Adj 1 2 by decide).reachable
    · exact (show figQT2ECLeftGraph.Adj 0 3 by decide).reachable
    · exact (show figQT2ECLeftGraph.Adj 0 4 by decide).reachable
    · exact (show figQT2ECLeftGraph.Adj 0 5 by decide).reachable
  exact (h0 a).symm.trans (h0 b)

/-- Symmetric Boolean adjacency indicator for the ten-edge six-vertex graph on `Fin 6` (`6`-cycle
`0–1–2–3–4–5–0` plus chords `0–4, 1–5, 2–4, 3–5`) admitting only trivial quasi-transitive
`2`-edge-colourings. -/
@[expose] def figQT2ECRightAdj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 0, 5 | 5, 0
  | 0, 4 | 4, 0 | 1, 5 | 5, 1 | 2, 4 | 4, 2 | 3, 5 | 5, 3 => true
  | _, _ => false

/-- The ten-edge six-vertex simple graph on `Fin 6` admitting only trivial quasi-transitive
`2`-edge-colourings. -/
@[expose] def figQT2ECRightGraph : SimpleGraph (Fin 6) where
  Adj a b := figQT2ECRightAdj a b = true
  symm := ⟨fun a b h ↦ by revert h; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨fun a h ↦ by revert h; fin_cases a <;> decide⟩

/-- Decidability of adjacency in `figQT2ECRightGraph`. -/
instance instDecidableRelFigQT2ECRightGraphAdj : DecidableRel figQT2ECRightGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (figQT2ECRightAdj a b = true))

/-- Every quasi-transitive `2`-edge-colouring of `figQT2ECRightGraph` is trivial (monochromatic). -/
theorem isTrivialColoring_of_figQT2ECRightGraph {c : figQT2ECRightGraph.EdgeLabeling Bool}
    (hc : IsQuasiTransitiveColoring figQT2ECRightGraph c) :
    IsTrivialColoring figQT2ECRightGraph c := by
  let e₀₁ : figQT2ECRightGraph.edgeSet := ⟨s(0, 1), by decide⟩
  have step : ∀ (x y z : Fin 6) (hxy : figQT2ECRightGraph.Adj x y)
      (hyz : figQT2ECRightGraph.Adj y z), ¬ figQT2ECRightGraph.Adj x z →
      ∀ (e₁ e₂ : figQT2ECRightGraph.edgeSet), e₁.1 = s(x, y) → e₂.1 = s(y, z) → c e₁ = c e₂ := by
    intro x y z hxy hyz hnxz e₁ e₂ he₁ he₂
    rw [show e₁ = ⟨s(x, y), hxy⟩ from Subtype.ext he₁,
      show e₂ = ⟨s(y, z), hyz⟩ from Subtype.ext he₂]
    by_contra hne; exact hnxz (hc hxy hyz hne)
  have h12 : c ⟨s(1, 2), by decide⟩ = c e₀₁ :=
    (step 0 1 2 (by decide) (by decide) (by decide) _ _ rfl rfl).symm
  have h23 : c ⟨s(2, 3), by decide⟩ = c e₀₁ :=
    (step 1 2 3 (by decide) (by decide) (by decide) _ _ rfl rfl).symm.trans h12
  have h35 : c ⟨s(3, 5), by decide⟩ = c e₀₁ :=
    (step 2 3 5 (by decide) (by decide) (by decide) _ _ rfl rfl).symm.trans h23
  have h15 : c ⟨s(1, 5), by decide⟩ = c e₀₁ :=
    (step 3 5 1 (by decide) (by decide) (by decide) _ _ rfl Sym2.eq_swap).symm.trans h35
  have h05 : c ⟨s(0, 5), by decide⟩ = c e₀₁ :=
    (step 3 5 0 (by decide) (by decide) (by decide) _ _ rfl Sym2.eq_swap).symm.trans h35
  have h04 : c ⟨s(0, 4), by decide⟩ = c e₀₁ :=
    (step 1 0 4 (by decide) (by decide) (by decide) _ _ Sym2.eq_swap rfl).symm
  have h34 : c ⟨s(3, 4), by decide⟩ = c e₀₁ :=
    (step 0 4 3 (by decide) (by decide) (by decide) _ _ rfl Sym2.eq_swap).symm.trans h04
  have h24 : c ⟨s(2, 4), by decide⟩ = c e₀₁ :=
    (step 1 2 4 (by decide) (by decide) (by decide) _ _ rfl rfl).symm.trans h12
  have h45 : c ⟨s(4, 5), by decide⟩ = c e₀₁ :=
    (step 2 4 5 (by decide) (by decide) (by decide) _ _ rfl rfl).symm.trans h24
  have eq_of : ∀ {x y : Fin 6} {hxy : figQT2ECRightGraph.Adj x y}
      {d : figQT2ECRightGraph.edgeSet}, c ⟨s(x, y), hxy⟩ = c e₀₁ → d.1 = s(x, y) →
      c d = c e₀₁ := fun {x y hxy d} h hd ↦
    (congrArg c (Subtype.ext hd : d = ⟨s(x, y), hxy⟩)).trans h
  have hall : ∀ d : figQT2ECRightGraph.edgeSet, c d = c e₀₁ := fun d ↦ by
    rcases d with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
    have hab : figQT2ECRightGraph.Adj a b := hz
    fin_cases a <;> fin_cases b <;> revert hab <;> first
      | (intro hab; contradiction)
      | (intro _; first
           | exact eq_of rfl rfl | exact eq_of rfl Sym2.eq_swap
           | exact eq_of h12 rfl | exact eq_of h12 Sym2.eq_swap
           | exact eq_of h23 rfl | exact eq_of h23 Sym2.eq_swap
           | exact eq_of h35 rfl | exact eq_of h35 Sym2.eq_swap
           | exact eq_of h15 rfl | exact eq_of h15 Sym2.eq_swap
           | exact eq_of h05 rfl | exact eq_of h05 Sym2.eq_swap
           | exact eq_of h04 rfl | exact eq_of h04 Sym2.eq_swap
           | exact eq_of h34 rfl | exact eq_of h34 Sym2.eq_swap
           | exact eq_of h24 rfl | exact eq_of h24 Sym2.eq_swap
           | exact eq_of h45 rfl | exact eq_of h45 Sym2.eq_swap)
  exact fun e f ↦ (hall e).trans (hall f).symm

/-- `figQT2ECRightGraph` is not properly quasi-transitively `2`-edge-colourable. -/
theorem not_isProperlyQTColorable_figQT2ECRightGraph :
    ¬ IsProperlyQTColorable figQT2ECRightGraph := by
  rintro ⟨c, hc, hnt⟩; exact hnt (isTrivialColoring_of_figQT2ECRightGraph hc)

/-- `figQT2ECRightGraph` has a single `\mathcal{C}_G`-equivalence class (`Nat.card = 1`). -/
theorem card_colorEquivClass_figQT2ECRightGraph :
    Nat.card (ColorEquivClass figQT2ECRightGraph) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨?_, ⟨Quotient.mk _ ⟨s(0, 1), by decide⟩⟩⟩
  rw [← not_nontrivial_iff_subsingleton, ← isProperlyQTColorable_iff_nontrivial_colorEquivClass]
  exact not_isProperlyQTColorable_figQT2ECRightGraph

end FigQT2ECWitnesses

end Papers.arxiv_2105_08676
