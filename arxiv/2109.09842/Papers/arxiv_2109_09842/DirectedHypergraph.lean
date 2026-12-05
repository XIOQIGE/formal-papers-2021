module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Muranov, Anna Szczepkowska, Vladimir
   Vershinin, "Path homology of directed hypergraphs", arXiv:2109.09842,
   https://arxiv.org/abs/2109.09842. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Directed Hypergraphs, Box Products, and the Homotopy Category

This module formalizes the category $\mathcal{H}$ of covering undirected hypergraphs, the
Dörfler–Waller categorical product, the category $\mathcal{DH}$ of directed hypergraphs, the box
product $G \mathbin{\square} H$, line digraphs $I_n$, one-step and multi-step homotopies of
directed hypergraph morphisms, the characterization of homotopy via box products with line digraphs,
and the quotient homotopy category ${h}\mathcal{DH}$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_09842.IsStrictHypergraph`, `Papers.arxiv_2109_09842.CoveringHypergraph`,
  `Papers.arxiv_2109_09842.CoveringHypergraph.Hom`, `Papers.arxiv_2109_09842.HypergraphCat`,
  `Papers.arxiv_2109_09842.intervalHypergraph`, `Papers.arxiv_2109_09842.dorflerWallerProd`
- `Papers.arxiv_2109_09842.NonemptySet`, `Papers.arxiv_2109_09842.NonemptySetPair`,
  `Papers.arxiv_2109_09842.mapNonemptySetPair`, `Papers.arxiv_2109_09842.DirHypergraph`,
  `Papers.arxiv_2109_09842.DirHypergraph.Hom`, `Papers.arxiv_2109_09842.DirHypergraph.Iso`,
  `Papers.arxiv_2109_09842.DirHypergraphCat`
- `Papers.arxiv_2109_09842.DirHypergraph.boxProd`,
  `Papers.arxiv_2109_09842.digraphToDirHypergraph`, `Papers.arxiv_2109_09842.lineDigraph`,
  `Papers.arxiv_2109_09842.lineDirHypergraph`, `Papers.arxiv_2109_09842.lineDirHypergraphOne`,
  `Papers.arxiv_2109_09842.DirHypergraph.boxProdDigraph`
- `Papers.arxiv_2109_09842.OneStepHomotopic`, `Papers.arxiv_2109_09842.Homotopic`,
  `Papers.arxiv_2109_09842.IsHomotopyInverse`, `Papers.arxiv_2109_09842.HomotopyEquiv`,
  `Papers.arxiv_2109_09842.homotopic_iff_exists_lineDigraph`,
  `Papers.arxiv_2109_09842.HomotopyDirHypergraphCat`,
  `Papers.arxiv_2109_09842.homotopyQuotientFunctor`,
  `Papers.arxiv_2109_09842.isIso_homotopyQuotientFunctor_map_iff`
- `Papers.arxiv_2109_09842.not_oneStepHomotopic_id`,
  `Papers.arxiv_2109_09842.G₀`, `Papers.arxiv_2109_09842.H₀`,
  `Papers.arxiv_2109_09842.homotopyEquiv_G₀_H₀`,
  `Papers.arxiv_2109_09842.isEmpty_iso_G₀_H₀`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Section 2 and Section 3.3):
  - ``: `IsStrictHypergraph` (i) and `DirHypergraph` (ii), together with `origSet`,
    `endSet`, `arrowPairMap`, `origSets`, `endSets`, and `endpointSets`.
  - ``: `DirHypergraph.Hom` and `DirHypergraphCat` ($\mathcal{DH}$).
  - ``: `DirHypergraph.boxProd`, `digraphToDirHypergraph`, `lineDigraph`,
    `lineDirHypergraph`, `lineDirHypergraphOne`, and `DirHypergraph.boxProdDigraph`.
  - ``: `OneStepHomotopic` (i), `Homotopic` (ii), `IsHomotopyInverse` and
    `HomotopyEquiv` (iii).
  - ``: `homotopic_iff_exists_lineDigraph` and
    `homotopic_iff_exists_lineDirHypergraph_of_ne`, plus `HomotopyDirHypergraphCat`
    (${h}\mathcal{DH}$), `homotopyQuotientFunctor`, and `isIso_homotopyQuotientFunctor_map_iff`.
  - ``, ``: `CoveringHypergraph`, `CoveringHypergraph.Hom`, `HypergraphCat`
    ($\mathcal{H}$), `intervalHypergraph`, and `dorflerWallerProd`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

universe u

/-! ## 1. Undirected Hypergraphs, Category $\mathcal{H}$, and Dörfler–Waller Product -/

section UndirectedHypergraphs

/-- A hypergraph `G : Hypergraph V` is a strict hypergraph when its vertex set is nonempty, the
union of its edges equals its vertex set, and every edge has at least two vertices. -/
def IsStrictHypergraph {V : Type*} (G : Hypergraph V) : Prop :=
  G.vertexSet.Nonempty ∧ ⋃₀ G.edgeSet = G.vertexSet ∧ ∀ e ∈ G.edgeSet, e.Nontrivial

/-- Unfolding lemma for `IsStrictHypergraph`. -/
lemma isStrictHypergraph_def {V : Type*} (G : Hypergraph V) :
    IsStrictHypergraph G =
      (G.vertexSet.Nonempty ∧ ⋃₀ G.edgeSet = G.vertexSet ∧ ∀ e ∈ G.edgeSet, e.Nontrivial) := rfl

@[simp, grind =] theorem isStrictHypergraph_iff {V : Type*} {G : Hypergraph V} :
    IsStrictHypergraph G ↔
      G.vertexSet.Nonempty ∧ ⋃₀ G.edgeSet = G.vertexSet ∧ ∀ e ∈ G.edgeSet, e.Nontrivial := .rfl

/-- A spanning covering undirected hypergraph on `V`, whose vertex set is `Set.univ`, every edge is
nonempty, and whose edges cover `Set.univ`. -/
@[ext]
structure CoveringHypergraph (V : Type*) where
  /-- The underlying Mathlib undirected hypergraph on `V`. -/
  toHypergraph : Hypergraph V
  /-- The vertex set is the entire carrier `V`. -/
  vertexSet_eq : toHypergraph.vertexSet = Set.univ
  /-- Every hyperedge is nonempty. -/
  edge_nonempty : ∀ e ∈ toHypergraph.edgeSet, e.Nonempty
  /-- Every vertex belongs to at least one hyperedge. -/
  sUnion_edges : ⋃₀ toHypergraph.edgeSet = Set.univ

/-- Build a `CoveringHypergraph V` directly from a covering family of nonempty subsets of `V`. -/
def CoveringHypergraph.ofEdges {V : Type*} (E : Set (Set V))
    (hne : ∀ e ∈ E, e.Nonempty) (hcov : ⋃₀ E = Set.univ) : CoveringHypergraph V where
  toHypergraph := { vertexSet := Set.univ, edgeSet := E,
                    subset_vertexSet_of_mem_edgeSet' := by intro _ _; exact subset_univ _ }
  vertexSet_eq := by rfl
  edge_nonempty := by exact hne
  sUnion_edges := by exact hcov

@[simp] theorem CoveringHypergraph.ofEdges_edgeSet {V : Type*} (E : Set (Set V))
    (hne : ∀ e ∈ E, e.Nonempty) (hcov : ⋃₀ E = Set.univ) :
    (CoveringHypergraph.ofEdges E hne hcov).toHypergraph.edgeSet = E := rfl

@[simp] theorem CoveringHypergraph.ofEdges_vertexSet {V : Type*} (E : Set (Set V))
    (hne : ∀ e ∈ E, e.Nonempty) (hcov : ⋃₀ E = Set.univ) :
    (CoveringHypergraph.ofEdges E hne hcov).toHypergraph.vertexSet = Set.univ := rfl

/-- Every strict hypergraph on `V` with `G.vertexSet = Set.univ` yields a `CoveringHypergraph V`. -/
def IsStrictHypergraph.toCoveringHypergraph {V : Type*} {G : Hypergraph V}
    (hG : IsStrictHypergraph G) (hV : G.vertexSet = Set.univ) : CoveringHypergraph V where
  toHypergraph := G
  vertexSet_eq := by exact hV
  edge_nonempty := by intro e he; exact (hG.2.2 e he).nonempty
  sUnion_edges := by exact hG.2.1.trans hV

/-- Every vertex of a `CoveringHypergraph V` lies in at least one hyperedge. -/
theorem CoveringHypergraph.exists_edge_mem {V : Type*} (G : CoveringHypergraph V) (v : V) :
    ∃ e ∈ G.toHypergraph.edgeSet, v ∈ e :=
  mem_sUnion.mp (G.sUnion_edges.symm ▸ mem_univ v)

/-- A morphism of covering undirected hypergraphs `G → H`, given by `mapVerts : V → W` and
`mapEdges` commuting with subset pushforward $\mathbf{P}(f_V) \circ \phi_G = \phi_H \circ f_E$. -/
structure CoveringHypergraph.Hom {V W : Type*}
    (G : CoveringHypergraph V) (H : CoveringHypergraph W) where
  /-- The underlying map on vertices. -/
  mapVerts : V → W
  /-- The induced map on hyperedges. -/
  mapEdges : G.toHypergraph.edgeSet → H.toHypergraph.edgeSet
  /-- Compatibility $\phi_H(f_E(e)) = f_V(e)$. -/
  comm : ∀ e : G.toHypergraph.edgeSet, (mapEdges e : Set W) = mapVerts '' (e : Set V)

/-- Extensionality for `CoveringHypergraph.Hom` via `mapVerts`. -/
@[ext] theorem CoveringHypergraph.Hom.ext {V W : Type*}
    {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    {f g : G.Hom H} (h : f.mapVerts = g.mapVerts) : f = g := by
  cases f with | mk fv fe fc => cases g with | mk gv ge gc =>
    subst h; simp only [mk.injEq, true_and]; funext e; exact Subtype.ext ((fc e).trans (gc e).symm)

@[simp] theorem CoveringHypergraph.Hom.coe_mapEdges {V W : Type*}
    {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (f : G.Hom H) (e : G.toHypergraph.edgeSet) :
    (f.mapEdges e : Set W) = f.mapVerts '' (e : Set V) := f.comm e

/-- Construct a `CoveringHypergraph.Hom` from a vertex map preserving hyperedges. -/
def CoveringHypergraph.Hom.ofMapVerts {V W : Type*}
    {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (f : V → W) (hf : ∀ e ∈ G.toHypergraph.edgeSet, f '' e ∈ H.toHypergraph.edgeSet) :
    G.Hom H where
  mapVerts := f
  mapEdges e := ⟨f '' e.1, by exact hf e.1 e.2⟩
  comm := by intro _; rfl

@[simp] theorem CoveringHypergraph.Hom.ofMapVerts_mapVerts {V W : Type*}
    {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (f : V → W) (hf : ∀ e ∈ G.toHypergraph.edgeSet, f '' e ∈ H.toHypergraph.edgeSet) :
    (Hom.ofMapVerts f hf).mapVerts = f := rfl

/-- Identity morphism of a covering hypergraph. -/
def CoveringHypergraph.Hom.id {V : Type*} (G : CoveringHypergraph V) : G.Hom G where
  mapVerts := _root_.id
  mapEdges := _root_.id
  comm := by intro e; simp

@[simp] theorem CoveringHypergraph.Hom.id_mapVerts {V : Type*} (G : CoveringHypergraph V) :
    (CoveringHypergraph.Hom.id G).mapVerts = _root_.id := rfl

/-- Composition of morphisms of covering hypergraphs. -/
def CoveringHypergraph.Hom.comp {U V W : Type*}
    {F : CoveringHypergraph U} {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (g : G.Hom H) (f : F.Hom G) : F.Hom H where
  mapVerts := g.mapVerts ∘ f.mapVerts
  mapEdges := g.mapEdges ∘ f.mapEdges
  comm := by intro e; simp [Function.comp_apply, Set.image_image]

@[simp] theorem CoveringHypergraph.Hom.comp_mapVerts {U V W : Type*}
    {F : CoveringHypergraph U} {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (g : G.Hom H) (f : F.Hom G) : (g.comp f).mapVerts = g.mapVerts ∘ f.mapVerts := rfl

/-- Bundled object of the category $\mathcal{H}$ of covering undirected hypergraphs. -/
structure HypergraphCat where
  /-- The underlying vertex type. -/
  V : Type u
  /-- The covering hypergraph structure on `V`. -/
  hypergraph : CoveringHypergraph V

/-- Category instance on `HypergraphCat` ($\mathcal{H}$). -/
instance instCategoryHypergraphCat : Category HypergraphCat.{u} where
  Hom G H := G.hypergraph.Hom H.hypergraph
  id G := CoveringHypergraph.Hom.id G.hypergraph
  comp f g := CoveringHypergraph.Hom.comp g f
  id_comp := by intro _ _ _; exact CoveringHypergraph.Hom.ext rfl
  comp_id := by intro _ _ _; exact CoveringHypergraph.Hom.ext rfl
  assoc := by intro _ _ _ _ _ _ _; exact CoveringHypergraph.Hom.ext rfl

@[simp] theorem HypergraphCat.id_mapVerts (G : HypergraphCat.{u}) :
    CoveringHypergraph.Hom.mapVerts (𝟙 G) = _root_.id := rfl

@[simp] theorem HypergraphCat.comp_mapVerts {F G H : HypergraphCat.{u}} (f : F ⟶ G) (g : G ⟶ H) :
    CoveringHypergraph.Hom.mapVerts (f ≫ g) =
      CoveringHypergraph.Hom.mapVerts g ∘ CoveringHypergraph.Hom.mapVerts f := rfl

/-- The interval undirected hypergraph $I = (\{0, 1\}, \{\{0\}, \{1\}, \{0, 1\}\})$ on `Fin 2`. -/
def intervalHypergraph : CoveringHypergraph (Fin 2) :=
  CoveringHypergraph.ofEdges {{0}, {1}, {0, 1}}
    (by rintro e (rfl | rfl | rfl) <;> [exact singleton_nonempty 0; exact singleton_nonempty 1;
      exact ⟨0, by simp⟩])
    (by ext x; simp only [mem_sUnion, mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
        fin_cases x <;> [exact ⟨{0}, Or.inl rfl, rfl⟩; exact ⟨{1}, Or.inr (Or.inl rfl), rfl⟩])

@[simp] theorem intervalHypergraph_edgeSet :
    intervalHypergraph.toHypergraph.edgeSet = {{0}, {1}, {0, 1}} := rfl

/-- The Dörfler–Waller categorical product `G × H` of covering hypergraphs on `V × W`. -/
def dorflerWallerProd {V W : Type*}
    (G : CoveringHypergraph V) (H : CoveringHypergraph W) : CoveringHypergraph (V × W) :=
  CoveringHypergraph.ofEdges
    { A : Set (V × W) |
        Prod.fst '' A ∈ G.toHypergraph.edgeSet ∧ Prod.snd '' A ∈ H.toHypergraph.edgeSet }
    (by intro A hA; obtain ⟨_, p, hp, _⟩ := G.edge_nonempty _ hA.1; exact ⟨p, hp⟩)
    (by ext ⟨v, w⟩; simp only [mem_sUnion, Set.mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨eG, heG, hv⟩ := G.exists_edge_mem v; obtain ⟨eH, heH, hw⟩ := H.exists_edge_mem w
        exact ⟨eG ×ˢ eH, ⟨by rwa [fst_image_prod eG (H.edge_nonempty eH heH)],
          by rwa [snd_image_prod (G.edge_nonempty eG heG) eH]⟩, ⟨hv, hw⟩⟩)

@[simp] theorem mem_dorflerWallerProd_edgeSet {V W : Type*}
    {G : CoveringHypergraph V} {H : CoveringHypergraph W} {A : Set (V × W)} :
    A ∈ (dorflerWallerProd G H).toHypergraph.edgeSet ↔
      Prod.fst '' A ∈ G.toHypergraph.edgeSet ∧ Prod.snd '' A ∈ H.toHypergraph.edgeSet := .rfl

/-- First projection morphism `(dorflerWallerProd G H) → G` in $\mathcal{H}$. -/
def dorflerWallerProd.fst {V W : Type*}
    (G : CoveringHypergraph V) (H : CoveringHypergraph W) : (dorflerWallerProd G H).Hom G :=
  CoveringHypergraph.Hom.ofMapVerts Prod.fst (by intro _ hA; exact hA.1)

/-- Second projection morphism `(dorflerWallerProd G H) → H` in $\mathcal{H}$. -/
def dorflerWallerProd.snd {V W : Type*}
    (G : CoveringHypergraph V) (H : CoveringHypergraph W) : (dorflerWallerProd G H).Hom H :=
  CoveringHypergraph.Hom.ofMapVerts Prod.snd (by intro _ hA; exact hA.2)

@[simp] theorem dorflerWallerProd.fst_mapVerts {V W : Type*}
    (G : CoveringHypergraph V) (H : CoveringHypergraph W) :
    (dorflerWallerProd.fst G H).mapVerts = Prod.fst := rfl

@[simp] theorem dorflerWallerProd.snd_mapVerts {V W : Type*}
    (G : CoveringHypergraph V) (H : CoveringHypergraph W) :
    (dorflerWallerProd.snd G H).mapVerts = Prod.snd := rfl

/-- Universal pairing into `dorflerWallerProd G H` from morphisms `f : K.Hom G` and `g : K.Hom H`.
-/
def dorflerWallerProd.lift {U V W : Type*}
    {K : CoveringHypergraph U} {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (f : K.Hom G) (g : K.Hom H) : K.Hom (dorflerWallerProd G H) :=
  CoveringHypergraph.Hom.ofMapVerts (fun u ↦ (f.mapVerts u, g.mapVerts u)) (by
    intro e he; refine ⟨?_, ?_⟩
    · rw [← image_comp]; exact f.comm ⟨e, he⟩ ▸ (f.mapEdges ⟨e, he⟩).2
    · rw [← image_comp]; exact g.comm ⟨e, he⟩ ▸ (g.mapEdges ⟨e, he⟩).2)

@[simp] theorem dorflerWallerProd.fst_comp_lift {U V W : Type*}
    {K : CoveringHypergraph U} {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (f : K.Hom G) (g : K.Hom H) :
    (dorflerWallerProd.fst G H).comp (dorflerWallerProd.lift f g) = f :=
  CoveringHypergraph.Hom.ext rfl

@[simp] theorem dorflerWallerProd.snd_comp_lift {U V W : Type*}
    {K : CoveringHypergraph U} {G : CoveringHypergraph V} {H : CoveringHypergraph W}
    (f : K.Hom G) (g : K.Hom H) :
    (dorflerWallerProd.snd G H).comp (dorflerWallerProd.lift f g) = g :=
  CoveringHypergraph.Hom.ext rfl

end UndirectedHypergraphs

/-! ## 2. Directed Hypergraphs, $\mathbb{P}(X)$, Morphisms, and Category $\mathcal{DH}$ -/

section DirectedHypergraphs

/-- The type of nonempty subsets $\mathbf{P}(X) \setminus \{\emptyset\}$ of a type `X`. -/
abbrev NonemptySet (X : Type*) : Type _ := { S : Set X // S.Nonempty }

/-- The type $\mathbb{P}(X) = (\mathbf{P}(X) \setminus \{\emptyset\}) \times
(\mathbf{P}(X) \setminus \{\emptyset\})$ of ordered pairs of nonempty subsets of `X`. -/
abbrev NonemptySetPair (X : Type*) : Type _ := NonemptySet X × NonemptySet X

/-- Functorial pushforward $\mathbb{P}(f) : \mathbb{P}(V) \to \mathbb{P}(W)$ induced by `f : V → W`.
-/
def mapNonemptySetPair {V W : Type*} (f : V → W) (p : NonemptySetPair V) : NonemptySetPair W :=
  (⟨f '' p.1.1, by exact p.1.2.image f⟩, ⟨f '' p.2.1, by exact p.2.2.image f⟩)

@[simp] theorem mapNonemptySetPair_fst_coe {V W : Type*} (f : V → W) (p : NonemptySetPair V) :
    ((mapNonemptySetPair f p).1 : Set W) = f '' p.1.1 := rfl

@[simp] theorem mapNonemptySetPair_snd_coe {V W : Type*} (f : V → W) (p : NonemptySetPair V) :
    ((mapNonemptySetPair f p).2 : Set W) = f '' p.2.1 := rfl

@[simp] theorem mapNonemptySetPair_id {V : Type*} (p : NonemptySetPair V) :
    mapNonemptySetPair _root_.id p = p := by ext <;> simp

@[simp] theorem mapNonemptySetPair_comp {U V W : Type*}
    (g : V → W) (f : U → V) (p : NonemptySetPair U) :
    mapNonemptySetPair (g ∘ f) p = mapNonemptySetPair g (mapNonemptySetPair f p) := by
  ext <;> simp [Set.image_image]

/-- A directed hypergraph on a vertex carrier `V`, consisting of a set `arrows` of ordered pairs
`(A, B)` of disjoint nonempty subsets of `V` whose origins and ends jointly cover `V`. -/
@[ext]
structure DirHypergraph (V : Type*) where
  /-- The set of directed hyperedges (arrows) `(A, B)`. -/
  arrows : Set (Set V × Set V)
  /-- Every arrow has a nonempty origin set `A`. -/
  orig_nonempty : ∀ e ∈ arrows, e.1.Nonempty
  /-- Every arrow has a nonempty end set `B`. -/
  end_nonempty : ∀ e ∈ arrows, e.2.Nonempty
  /-- The origin set and end set of every arrow are disjoint. -/
  disjoint_orig_end : ∀ e ∈ arrows, Disjoint e.1 e.2
  /-- Every vertex of `V` belongs to the origin or end of at least one arrow. -/
  iUnion_arrows_eq_univ : ∀ v : V, ∃ e ∈ arrows, v ∈ e.1 ∪ e.2

/-- The origin set $\mathrm{orig}(A \to B) = A$ of an ordered subset pair `e`. -/
def origSet {V : Type*} (e : Set V × Set V) : Set V := e.1

/-- The end set $\mathrm{end}(A \to B) = B$ of an ordered subset pair `e`. -/
def endSet {V : Type*} (e : Set V × Set V) : Set V := e.2

@[simp] theorem origSet_apply {V : Type*} (e : Set V × Set V) : origSet e = e.1 := rfl
@[simp] theorem endSet_apply {V : Type*} (e : Set V × Set V) : endSet e = e.2 := rfl

/-- The canonical map $\varphi_G : E_G \to \mathbb{P}(V)$ sending an arrow `e` to `(e.1, e.2)`. -/
def DirHypergraph.arrowPairMap {V : Type*} (G : DirHypergraph V) (e : G.arrows) :
    NonemptySetPair V :=
  (⟨e.1.1, by exact G.orig_nonempty e.1 e.2⟩, ⟨e.1.2, by exact G.end_nonempty e.1 e.2⟩)

@[simp] theorem DirHypergraph.arrowPairMap_fst_coe {V : Type*}
    (G : DirHypergraph V) (e : G.arrows) : ((G.arrowPairMap e).1 : Set V) = e.1.1 := rfl

@[simp] theorem DirHypergraph.arrowPairMap_snd_coe {V : Type*}
    (G : DirHypergraph V) (e : G.arrows) : ((G.arrowPairMap e).2 : Set V) = e.1.2 := rfl

/-- The family $\mathbf{P}_0(G) = \{A \mid \exists B,\, (A, B) \in E_G\}$ of origin sets of `G`. -/
def DirHypergraph.origSets {V : Type*} (G : DirHypergraph V) : Set (Set V) :=
  { A : Set V | ∃ B : Set V, (A, B) ∈ G.arrows }

/-- The family $\mathbf{P}_1(G) = \{B \mid \exists A,\, (A, B) \in E_G\}$ of end sets of `G`. -/
def DirHypergraph.endSets {V : Type*} (G : DirHypergraph V) : Set (Set V) :=
  { B : Set V | ∃ A : Set V, (A, B) ∈ G.arrows }

/-- The family $\mathbf{P}_{01}(G) = \mathbf{P}_0(G) \cup \mathbf{P}_1(G)$ of endpoint sets of `G`.
-/
def DirHypergraph.endpointSets {V : Type*} (G : DirHypergraph V) : Set (Set V) :=
  G.origSets ∪ G.endSets

@[simp, grind =] theorem DirHypergraph.mem_origSets_iff {V : Type*}
    {G : DirHypergraph V} {A : Set V} : A ∈ G.origSets ↔ ∃ B : Set V, (A, B) ∈ G.arrows := .rfl

@[simp, grind =] theorem DirHypergraph.mem_endSets_iff {V : Type*}
    {G : DirHypergraph V} {B : Set V} : B ∈ G.endSets ↔ ∃ A : Set V, (A, B) ∈ G.arrows := .rfl

@[simp, grind =] theorem DirHypergraph.mem_endpointSets_iff {V : Type*}
    {G : DirHypergraph V} {C : Set V} :
    C ∈ G.endpointSets ↔ (∃ B : Set V, (C, B) ∈ G.arrows) ∨ (∃ A : Set V, (A, C) ∈ G.arrows) := .rfl

/-- The origin of any arrow in `G` belongs to `G.endpointSets`. -/
theorem DirHypergraph.fst_mem_endpointSets {V : Type*} {G : DirHypergraph V}
    {e : Set V × Set V} (he : e ∈ G.arrows) : e.1 ∈ G.endpointSets := Or.inl ⟨e.2, he⟩

/-- The end of any arrow in `G` belongs to `G.endpointSets`. -/
theorem DirHypergraph.snd_mem_endpointSets {V : Type*} {G : DirHypergraph V}
    {e : Set V × Set V} (he : e ∈ G.arrows) : e.2 ∈ G.endpointSets := Or.inr ⟨e.1, he⟩

/-- Every subset in $\mathbf{P}_{01}(G)$ is nonempty. -/
theorem DirHypergraph.nonempty_of_mem_endpointSets {V : Type*} {G : DirHypergraph V}
    {C : Set V} (hC : C ∈ G.endpointSets) : C.Nonempty :=
  hC.elim (fun ⟨B, hAB⟩ ↦ G.orig_nonempty (C, B) hAB) (fun ⟨A, hAB⟩ ↦ G.end_nonempty (A, C) hAB)

/-- The sets in $\mathbf{P}_{01}(G)$ cover the entire vertex carrier `V`. -/
theorem DirHypergraph.exists_mem_endpointSets {V : Type*} (G : DirHypergraph V) (v : V) :
    ∃ C ∈ G.endpointSets, v ∈ C := by
  obtain ⟨⟨A, B⟩, he, hvA | hvB⟩ := G.iUnion_arrows_eq_univ v
  · exact ⟨A, Or.inl ⟨B, he⟩, hvA⟩
  · exact ⟨B, Or.inr ⟨A, he⟩, hvB⟩

/-- On a nonempty vertex type `V`, $\mathbf{P}_{01}(G)$ is nonempty. -/
theorem DirHypergraph.endpointSets_nonempty {V : Type*} [Nonempty V] (G : DirHypergraph V) :
    G.endpointSets.Nonempty :=
  let ⟨v⟩ := ‹Nonempty V›; let ⟨C, hC, _⟩ := G.exists_mem_endpointSets v; ⟨C, hC⟩

/-- A morphism of directed hypergraphs `f : G → H`, consisting of `mapVerts : V → W` and
`mapArrows : G.arrows → H.arrows` satisfying
$\varphi_H \circ f_E = \mathbb{P}(f_V) \circ \varphi_G$. -/
structure DirHypergraph.Hom {V W : Type*} (G : DirHypergraph V) (H : DirHypergraph W) where
  /-- The underlying map on vertices. -/
  mapVerts : V → W
  /-- The induced map on directed hyperedges (arrows). -/
  mapArrows : G.arrows → H.arrows
  /-- Commutativity $\varphi_H(f_E(e)) = \mathbb{P}(f_V)(\varphi_G(e))$. -/
  comm : ∀ e : G.arrows,
    H.arrowPairMap (mapArrows e) = mapNonemptySetPair mapVerts (G.arrowPairMap e)

@[simp] theorem DirHypergraph.Hom.coe_mapArrows {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) (e : G.arrows) :
    (f.mapArrows e : Set W × Set W) = (f.mapVerts '' e.1.1, f.mapVerts '' e.1.2) :=
  Prod.ext (congrArg (fun p ↦ (p.1 : Set W)) (f.comm e))
    (congrArg (fun p ↦ (p.2 : Set W)) (f.comm e))

/-- Extensionality for morphisms of directed hypergraphs via `mapVerts`. -/
@[ext] theorem DirHypergraph.Hom.ext {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    {f g : G.Hom H} (h : f.mapVerts = g.mapVerts) : f = g := by
  cases f with | mk fv fa fc => cases g with | mk gv ga gc =>
    subst h; simp only [mk.injEq, true_and]; funext e
    exact Subtype.ext ((Hom.coe_mapArrows ⟨fv, fa, fc⟩ e).trans
      (Hom.coe_mapArrows ⟨fv, ga, gc⟩ e).symm)

/-- Construct a `DirHypergraph.Hom` from a vertex map sending every arrow of `G` to an arrow of `H`.
-/
def DirHypergraph.Hom.ofMapVerts {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : V → W) (hf : ∀ e ∈ G.arrows, (f '' e.1, f '' e.2) ∈ H.arrows) : G.Hom H where
  mapVerts := f
  mapArrows e := ⟨(f '' e.1.1, f '' e.1.2), by exact hf e.1 e.2⟩
  comm := by intro _; rfl

@[simp] theorem DirHypergraph.Hom.ofMapVerts_mapVerts {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W}
    (f : V → W) (hf : ∀ e ∈ G.arrows, (f '' e.1, f '' e.2) ∈ H.arrows) :
    (Hom.ofMapVerts f hf).mapVerts = f := rfl

/-- The image of any arrow `(A, B) ∈ G.arrows` under `f : G.Hom H` lies in `H.arrows`. -/
theorem DirHypergraph.Hom.map_arrow_mem {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) {e : Set V × Set V} (he : e ∈ G.arrows) :
    (f.mapVerts '' e.1, f.mapVerts '' e.2) ∈ H.arrows :=
  f.coe_mapArrows ⟨e, he⟩ ▸ (f.mapArrows ⟨e, he⟩).2

/-- A morphism of directed hypergraphs maps $\mathbf{P}_0(G)$ into $\mathbf{P}_0(H)$. -/
theorem DirHypergraph.Hom.map_origSets {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) {A : Set V} (hA : A ∈ G.origSets) : f.mapVerts '' A ∈ H.origSets :=
  let ⟨B, hAB⟩ := hA; ⟨f.mapVerts '' B, f.map_arrow_mem hAB⟩

/-- A morphism of directed hypergraphs maps $\mathbf{P}_1(G)$ into $\mathbf{P}_1(H)$. -/
theorem DirHypergraph.Hom.map_endSets {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) {B : Set V} (hB : B ∈ G.endSets) : f.mapVerts '' B ∈ H.endSets :=
  let ⟨A, hAB⟩ := hB; ⟨f.mapVerts '' A, f.map_arrow_mem hAB⟩

/-- A morphism of directed hypergraphs maps $\mathbf{P}_{01}(G)$ into $\mathbf{P}_{01}(H)$. -/
theorem DirHypergraph.Hom.map_endpointSets {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) {C : Set V} (hC : C ∈ G.endpointSets) : f.mapVerts '' C ∈ H.endpointSets :=
  hC.elim (fun hA ↦ Or.inl (f.map_origSets hA)) (fun hB ↦ Or.inr (f.map_endSets hB))

/-- Identity morphism of a directed hypergraph. -/
def DirHypergraph.Hom.id {V : Type*} (G : DirHypergraph V) : G.Hom G where
  mapVerts := _root_.id
  mapArrows := _root_.id
  comm := by intro e; simp

@[simp] theorem DirHypergraph.Hom.id_mapVerts {V : Type*} (G : DirHypergraph V) :
    (DirHypergraph.Hom.id G).mapVerts = _root_.id := rfl

/-- Composition of morphisms of directed hypergraphs. -/
def DirHypergraph.Hom.comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) : F.Hom H where
  mapVerts := g.mapVerts ∘ f.mapVerts
  mapArrows := g.mapArrows ∘ f.mapArrows
  comm := by intro e; rw [Function.comp_apply, g.comm, f.comm, mapNonemptySetPair_comp]

@[simp] theorem DirHypergraph.Hom.comp_mapVerts {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) : (g.comp f).mapVerts = g.mapVerts ∘ f.mapVerts := rfl

@[simp] theorem DirHypergraph.Hom.id_comp {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : (Hom.id H).comp f = f := Hom.ext rfl

@[simp] theorem DirHypergraph.Hom.comp_id {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : f.comp (Hom.id G) = f := Hom.ext rfl

/-- Associativity of composition of directed hypergraph morphisms. -/
theorem DirHypergraph.Hom.comp_assoc {T U V W : Type*}
    {E : DirHypergraph T} {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (h : G.Hom H) (g : F.Hom G) (f : E.Hom F) : (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext rfl

/-- An isomorphism between two directed hypergraphs `G` and `H`. -/
@[ext]
structure DirHypergraph.Iso {V W : Type*} (G : DirHypergraph V) (H : DirHypergraph W) where
  /-- Forward morphism `G → H`. -/
  hom : G.Hom H
  /-- Inverse morphism `H → G`. -/
  inv : H.Hom G
  /-- Left inverse law `inv ∘ hom = id_G`. -/
  inv_comp_hom : inv.comp hom = Hom.id G
  /-- Right inverse law `hom ∘ inv = id_H`. -/
  hom_comp_inv : hom.comp inv = Hom.id H

/-- Identity isomorphism of a directed hypergraph. -/
def DirHypergraph.Iso.refl {V : Type*} (G : DirHypergraph V) : G.Iso G where
  hom := Hom.id G
  inv := Hom.id G
  inv_comp_hom := by exact Hom.id_comp _
  hom_comp_inv := by exact Hom.id_comp _

/-- Symmetry of directed hypergraph isomorphism. -/
def DirHypergraph.Iso.symm {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (e : G.Iso H) : H.Iso G where
  hom := e.inv
  inv := e.hom
  inv_comp_hom := by exact e.hom_comp_inv
  hom_comp_inv := by exact e.inv_comp_hom

/-- Transitivity of directed hypergraph isomorphism. -/
def DirHypergraph.Iso.trans {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (e₁ : F.Iso G) (e₂ : G.Iso H) : F.Iso H where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  inv_comp_hom := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₂.inv, e₂.inv_comp_hom, Hom.id_comp, e₁.inv_comp_hom]
  hom_comp_inv := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₁.hom, e₁.hom_comp_inv, Hom.id_comp, e₂.hom_comp_inv]

/-- Underlying vertex equivalence `V ≃ W` induced by a directed hypergraph isomorphism. -/
def DirHypergraph.Iso.toEquiv {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (e : G.Iso H) : V ≃ W where
  toFun := e.hom.mapVerts
  invFun := e.inv.mapVerts
  left_inv v := by simpa using congrFun (congrArg Hom.mapVerts e.inv_comp_hom) v
  right_inv w := by simpa using congrFun (congrArg Hom.mapVerts e.hom_comp_inv) w

/-- Bundled object of the category $\mathcal{DH}$ of directed hypergraphs. -/
structure DirHypergraphCat where
  /-- The underlying vertex type. -/
  V : Type u
  /-- The directed hypergraph structure on `V`. -/
  hypergraph : DirHypergraph V

/-- Category instance on `DirHypergraphCat` ($\mathcal{DH}$). -/
instance instCategoryDirHypergraphCat : Category DirHypergraphCat.{u} where
  Hom G H := G.hypergraph.Hom H.hypergraph
  id G := DirHypergraph.Hom.id G.hypergraph
  comp f g := DirHypergraph.Hom.comp g f
  id_comp := by intro _ _ _; exact DirHypergraph.Hom.ext rfl
  comp_id := by intro _ _ _; exact DirHypergraph.Hom.ext rfl
  assoc := by intro _ _ _ _ _ _ _; exact DirHypergraph.Hom.ext rfl

@[simp] theorem DirHypergraphCat.id_mapVerts (G : DirHypergraphCat.{u}) :
    DirHypergraph.Hom.mapVerts (𝟙 G) = _root_.id := rfl

@[simp] theorem DirHypergraphCat.comp_mapVerts {F G H : DirHypergraphCat.{u}}
    (f : F ⟶ G) (g : G ⟶ H) :
    DirHypergraph.Hom.mapVerts (f ≫ g) =
      DirHypergraph.Hom.mapVerts g ∘ DirHypergraph.Hom.mapVerts f := rfl

end DirectedHypergraphs

/-! ## 3. Box Product $G \mathbin{\square} H$ and Line Digraphs $I_n$ -/

section BoxProductAndLineDigraphs

/-- The box product $G \mathbin{\square} H$ of two directed hypergraphs `G` and `H` on `V × W`. -/
def DirHypergraph.boxProd {V W : Type*}
    (G : DirHypergraph V) (H : DirHypergraph W) : DirHypergraph (V × W) where
  arrows :=
    { p : Set (V × W) × Set (V × W) |
        (∃ e ∈ G.arrows, ∃ C ∈ H.endpointSets, p = (e.1 ×ˢ C, e.2 ×ˢ C)) ∨
        (∃ A ∈ G.endpointSets, ∃ e' ∈ H.arrows, p = (A ×ˢ e'.1, A ×ˢ e'.2)) }
  orig_nonempty := by
    rintro p (⟨e, he, C, hC, rfl⟩ | ⟨A, hA, e', he', rfl⟩)
    · exact (G.orig_nonempty e he).prod (H.nonempty_of_mem_endpointSets hC)
    · exact (G.nonempty_of_mem_endpointSets hA).prod (H.orig_nonempty e' he')
  end_nonempty := by
    rintro p (⟨e, he, C, hC, rfl⟩ | ⟨A, hA, e', he', rfl⟩)
    · exact (G.end_nonempty e he).prod (H.nonempty_of_mem_endpointSets hC)
    · exact (G.nonempty_of_mem_endpointSets hA).prod (H.end_nonempty e' he')
  disjoint_orig_end := by
    rintro p (⟨e, he, _, _, rfl⟩ | ⟨_, _, e', he', rfl⟩)
    · exact Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨h₁, _⟩ ⟨h₂, _⟩ ↦
        Set.disjoint_left.mp (G.disjoint_orig_end e he) h₁ h₂
    · exact Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
        Set.disjoint_left.mp (H.disjoint_orig_end e' he') h₁ h₂
  iUnion_arrows_eq_univ := by
    rintro ⟨v, w⟩
    obtain ⟨⟨A, B⟩, he, hvA | hvB⟩ := G.iUnion_arrows_eq_univ v <;>
      obtain ⟨C, hC, hw⟩ := H.exists_mem_endpointSets w
    · exact ⟨(A ×ˢ C, B ×ˢ C), Or.inl ⟨(A, B), he, C, hC, rfl⟩, Or.inl ⟨hvA, hw⟩⟩
    · exact ⟨(A ×ˢ C, B ×ˢ C), Or.inl ⟨(A, B), he, C, hC, rfl⟩, Or.inr ⟨hvB, hw⟩⟩

/-- Membership characterization for arrows of `G.boxProd H`. -/
@[simp, grind =] theorem DirHypergraph.mem_boxProd_arrows_iff {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {p : Set (V × W) × Set (V × W)} :
    p ∈ (G.boxProd H).arrows ↔
      (∃ e ∈ G.arrows, ∃ C ∈ H.endpointSets, p = (e.1 ×ˢ C, e.2 ×ˢ C)) ∨
      (∃ A ∈ G.endpointSets, ∃ e' ∈ H.arrows, p = (A ×ˢ e'.1, A ×ˢ e'.2)) := .rfl

/-- Endpoint sets of `G.boxProd H` are Cartesian products of endpoint sets of `G` and `H`. -/
theorem DirHypergraph.mem_boxProd_endpointSets_iff {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {S : Set (V × W)} :
    S ∈ (G.boxProd H).endpointSets ↔
      ∃ A ∈ G.endpointSets, ∃ C ∈ H.endpointSets, S = A ×ˢ C := by
  constructor
  · rintro (⟨_, ⟨e, he, C, hC, hEq⟩ | ⟨A, hA, e', he', hEq⟩⟩ |
        ⟨_, ⟨e, he, C, hC, hEq⟩ | ⟨A, hA, e', he', hEq⟩⟩)
    · exact ⟨e.1, G.fst_mem_endpointSets he, C, hC, congrArg Prod.fst hEq⟩
    · exact ⟨A, hA, e'.1, H.fst_mem_endpointSets he', congrArg Prod.fst hEq⟩
    · exact ⟨e.2, G.snd_mem_endpointSets he, C, hC, congrArg Prod.snd hEq⟩
    · exact ⟨A, hA, e'.2, H.snd_mem_endpointSets he', congrArg Prod.snd hEq⟩
  · rintro ⟨A, ⟨B, hAB⟩ | ⟨B, hBA⟩, C, hC, rfl⟩
    · exact Or.inl ⟨B ×ˢ C, Or.inl ⟨(A, B), hAB, C, hC, rfl⟩⟩
    · exact Or.inr ⟨B ×ˢ C, Or.inl ⟨(B, A), hBA, C, hC, rfl⟩⟩

/-- Functoriality of the box product of directed hypergraphs on pairs of morphisms. -/
def DirHypergraph.Hom.boxProdMap {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : DirHypergraph V₁} {G₂ : DirHypergraph V₂}
    {H₁ : DirHypergraph W₁} {H₂ : DirHypergraph W₂}
    (f : G₁.Hom G₂) (g : H₁.Hom H₂) : (G₁.boxProd H₁).Hom (G₂.boxProd H₂) :=
  Hom.ofMapVerts (Prod.map f.mapVerts g.mapVerts) (by
    rintro p (⟨e, he, C, hC, rfl⟩ | ⟨A, hA, e', he', rfl⟩)
    · exact Or.inl ⟨(f.mapVerts '' e.1, f.mapVerts '' e.2), f.map_arrow_mem he,
        g.mapVerts '' C, g.map_endpointSets hC, by simp [Set.prodMap_image_prod]⟩
    · exact Or.inr ⟨f.mapVerts '' A, f.map_endpointSets hA,
        (g.mapVerts '' e'.1, g.mapVerts '' e'.2), g.map_arrow_mem he',
        by simp [Set.prodMap_image_prod]⟩)

@[simp] theorem DirHypergraph.Hom.boxProdMap_mapVerts {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : DirHypergraph V₁} {G₂ : DirHypergraph V₂}
    {H₁ : DirHypergraph W₁} {H₂ : DirHypergraph W₂}
    (f : G₁.Hom G₂) (g : H₁.Hom H₂) :
    (Hom.boxProdMap f g).mapVerts = Prod.map f.mapVerts g.mapVerts := rfl

@[simp] theorem DirHypergraph.Hom.boxProdMap_id {V W : Type*}
    (G : DirHypergraph V) (H : DirHypergraph W) :
    Hom.boxProdMap (Hom.id G) (Hom.id H) = Hom.id (G.boxProd H) :=
  Hom.ext (funext fun ⟨_, _⟩ ↦ rfl)

/-- Composition law for functoriality of `DirHypergraph.boxProd`. -/
theorem DirHypergraph.Hom.boxProdMap_comp {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}
    {G₁ : DirHypergraph V₁} {G₂ : DirHypergraph V₂} {G₃ : DirHypergraph V₃}
    {H₁ : DirHypergraph W₁} {H₂ : DirHypergraph W₂} {H₃ : DirHypergraph W₃}
    (f₂ : G₂.Hom G₃) (f₁ : G₁.Hom G₂) (g₂ : H₂.Hom H₃) (g₁ : H₁.Hom H₂) :
    Hom.boxProdMap (f₂.comp f₁) (g₂.comp g₁) =
      (Hom.boxProdMap f₂ g₂).comp (Hom.boxProdMap f₁ g₁) :=
  Hom.ext (funext fun ⟨_, _⟩ ↦ rfl)

/-- View a loopless digraph `D : Digraph W` without isolated vertices as a directed hypergraph. -/
def digraphToDirHypergraph {W : Type*} (D : Digraph W) (hloop : D.IsLoopless)
    (hcov : ∀ w : W, ∃ u : W, D.Adj w u ∨ D.Adj u w) : DirHypergraph W where
  arrows := { p : Set W × Set W | ∃ v w : W, D.Adj v w ∧ p = ({v}, {w}) }
  orig_nonempty := by rintro p ⟨v, _, _, rfl⟩; exact singleton_nonempty v
  end_nonempty := by rintro p ⟨_, w, _, rfl⟩; exact singleton_nonempty w
  disjoint_orig_end := by
    rintro p ⟨v, w, hadj, rfl⟩; exact disjoint_singleton.mpr (hloop.ne_of_adj hadj)
  iUnion_arrows_eq_univ := by
    intro w; obtain ⟨u, hadj | hadj⟩ := hcov w
    · exact ⟨({w}, {u}), ⟨w, u, hadj, rfl⟩, Or.inl (mem_singleton w)⟩
    · exact ⟨({u}, {w}), ⟨u, w, hadj, rfl⟩, Or.inr (mem_singleton w)⟩

@[simp] theorem mem_digraphToDirHypergraph_arrows_iff {W : Type*} {D : Digraph W}
    {hloop : D.IsLoopless} {hcov : ∀ w : W, ∃ u : W, D.Adj w u ∨ D.Adj u w}
    {p : Set W × Set W} :
    p ∈ (digraphToDirHypergraph D hloop hcov).arrows ↔
      ∃ v w : W, D.Adj v w ∧ p = ({v}, {w}) := .rfl

/-- The endpoint sets $\mathbf{P}_{01}$ of `digraphToDirHypergraph D hloop hcov` are singletons. -/
@[simp] theorem digraphToDirHypergraph_endpointSets {W : Type*} (D : Digraph W)
    (hloop : D.IsLoopless) (hcov : ∀ w : W, ∃ u : W, D.Adj w u ∨ D.Adj u w) :
    (digraphToDirHypergraph D hloop hcov).endpointSets = Set.range singleton := by
  ext C; constructor
  · rintro (⟨_, v, _, _, hEq⟩ | ⟨_, _, w, _, hEq⟩)
    · exact ⟨v, (congrArg Prod.fst hEq).symm⟩
    · exact ⟨w, (congrArg Prod.snd hEq).symm⟩
  · rintro ⟨w, rfl⟩; obtain ⟨u, hadj | hadj⟩ := hcov w
    · exact Or.inl ⟨{u}, w, u, hadj, rfl⟩
    · exact Or.inr ⟨{u}, u, w, hadj, rfl⟩

/-- Line digraph $I_n$ on `Fin (n + 1)` with edge orientations prescribed by `dirs : Fin n → Bool`.
-/
def lineDigraph {n : ℕ} (dirs : Fin n → Bool) : Digraph (Fin (n + 1)) where
  Adj i j :=
    ∃ k : Fin n,
      (dirs k = true ∧ i = k.castSucc ∧ j = k.succ) ∨
      (dirs k = false ∧ i = k.succ ∧ j = k.castSucc)

@[simp, grind =] theorem lineDigraph_adj_iff {n : ℕ} {dirs : Fin n → Bool} {i j : Fin (n + 1)} :
    (lineDigraph dirs).Adj i j ↔
      ∃ k : Fin n,
        (dirs k = true ∧ i = k.castSucc ∧ j = k.succ) ∨
        (dirs k = false ∧ i = k.succ ∧ j = k.castSucc) := .rfl

/-- Every line digraph $I_n$ is loopless. -/
theorem isLoopless_lineDigraph {n : ℕ} (dirs : Fin n → Bool) :
    (lineDigraph dirs).IsLoopless := by
  rintro i ⟨k, ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩⟩
  · exact Nat.ne_of_lt (Nat.lt_succ_self k.1) (congrArg Fin.val h)
  · exact Nat.ne_of_gt (Nat.lt_succ_self k.1) (congrArg Fin.val h)

/-- Weak connectedness of every line digraph $I_n$ on `Fin (n + 1)`. -/
theorem lineDigraph_weaklyConnected {n : ℕ} (dirs : Fin n → Bool) (i j : Fin (n + 1)) :
    Relation.ReflTransGen (Relation.SymmGen (lineDigraph dirs).Adj) i j := by
  suffices hzero : ∀ m : Fin (n + 1),
      Relation.ReflTransGen (Relation.SymmGen (lineDigraph dirs).Adj) 0 m by
    have hi : Relation.ReflTransGen (Relation.SymmGen (lineDigraph dirs).Adj) i 0 := by
      induction hzero i with
      | refl => exact .refl
      | tail _ hxy ih => exact Relation.ReflTransGen.head hxy.symm ih
    exact hi.trans (hzero j)
  intro ⟨m, hm⟩
  induction m with
  | zero => exact .refl
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_lt_succ hm
    let k : Fin n := ⟨m, hm_lt⟩
    refine (ih (Nat.lt_succ_of_lt hm_lt)).tail ?_
    cases hdir : dirs k
    · exact .inr ⟨k, Or.inr ⟨hdir, rfl, rfl⟩⟩
    · exact .inl ⟨k, Or.inl ⟨hdir, rfl, rfl⟩⟩

/-- For `n = m + 1 ≥ 1`, every vertex of `lineDigraph dirs` is incident to at least one arc. -/
theorem lineDigraph_exists_adj {m : ℕ} (dirs : Fin (m + 1) → Bool) (w : Fin (m + 2)) :
    ∃ u : Fin (m + 2), (lineDigraph dirs).Adj w u ∨ (lineDigraph dirs).Adj u w := by
  refine Fin.cases ?_ ?_ w
  · cases hdir : dirs 0
    · exact ⟨(0 : Fin (m + 1)).succ, Or.inr ⟨0, Or.inr ⟨hdir, rfl, rfl⟩⟩⟩
    · exact ⟨(0 : Fin (m + 1)).succ, Or.inl ⟨0, Or.inl ⟨hdir, rfl, rfl⟩⟩⟩
  · intro k; cases hdir : dirs k
    · exact ⟨k.castSucc, Or.inl ⟨k, Or.inr ⟨hdir, rfl, rfl⟩⟩⟩
    · exact ⟨k.castSucc, Or.inr ⟨k, Or.inl ⟨hdir, rfl, rfl⟩⟩⟩

/-- Positive-length line digraph $I_{m + 1}$ viewed as a directed hypergraph on `Fin (m + 2)`. -/
def lineDirHypergraph {m : ℕ} (dirs : Fin (m + 1) → Bool) : DirHypergraph (Fin (m + 2)) :=
  digraphToDirHypergraph (lineDigraph dirs) (isLoopless_lineDigraph dirs)
    (lineDigraph_exists_adj dirs)

@[simp] theorem lineDirHypergraph_endpointSets {m : ℕ} (dirs : Fin (m + 1) → Bool) :
    (lineDirHypergraph dirs).endpointSets = Set.range singleton :=
  digraphToDirHypergraph_endpointSets _ _ _

/-- The one-step line directed hypergraph $I_1$ on `Fin 2` (`true` is $0 \to 1$, `false` is
$1 \to 0$). -/
abbrev lineDirHypergraphOne (dir : Bool) : DirHypergraph (Fin 2) :=
  lineDirHypergraph (fun _ : Fin 1 ↦ dir)

@[simp] theorem mem_lineDirHypergraphOne_arrows_iff {dir : Bool}
    {p : Set (Fin 2) × Set (Fin 2)} :
    p ∈ (lineDirHypergraphOne dir).arrows ↔ p = (if dir then ({0}, {1}) else ({1}, {0})) := by
  simp only [lineDirHypergraphOne, lineDirHypergraph, mem_digraphToDirHypergraph_arrows_iff,
    lineDigraph_adj_iff]
  cases dir
  · simp only [Bool.false_eq_true, false_and, true_and, false_or, ↓reduceIte]
    exact ⟨by rintro ⟨_, _, ⟨k, rfl, rfl⟩, rfl⟩; fin_cases k; rfl,
      by rintro rfl; exact ⟨1, 0, ⟨0, rfl, rfl⟩, rfl⟩⟩
  · simp only [true_and, Bool.true_eq_false, false_and, or_false, ↓reduceIte]
    exact ⟨by rintro ⟨_, _, ⟨k, rfl, rfl⟩, rfl⟩; fin_cases k; rfl,
      by rintro rfl; exact ⟨0, 1, ⟨0, rfl, rfl⟩, rfl⟩⟩

/-- The endpoint sets of `lineDirHypergraphOne dir` are the singletons `{0}` and `{1}`. -/
theorem lineDirHypergraphOne_endpointSets (dir : Bool) :
    (lineDirHypergraphOne dir).endpointSets = {{0}, {1}} := by
  rw [lineDirHypergraph_endpointSets]; ext S
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  exact ⟨by rintro ⟨x, rfl⟩; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl],
    by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩

/-- Explicit decomposition $E^0 \cup E^1 \cup E^{01}$ of the arrows of
`G.boxProd (lineDirHypergraphOne true)`. -/
theorem mem_boxProd_lineDirHypergraphOne_true_arrows_iff {V : Type*}
    {G : DirHypergraph V} {p : Set (V × Fin 2) × Set (V × Fin 2)} :
    p ∈ (G.boxProd (lineDirHypergraphOne true)).arrows ↔
      (∃ e ∈ G.arrows, p = (e.1 ×ˢ {0}, e.2 ×ˢ {0})) ∨
      (∃ e ∈ G.arrows, p = (e.1 ×ˢ {1}, e.2 ×ˢ {1})) ∨
      (∃ A ∈ G.endpointSets, p = (A ×ˢ {0}, A ×ˢ {1})) := by
  rw [DirHypergraph.mem_boxProd_arrows_iff]
  simp only [lineDirHypergraphOne_endpointSets, mem_insert_iff, mem_singleton_iff,
    mem_lineDirHypergraphOne_arrows_iff, ↓reduceIte]
  exact ⟨by rintro (⟨e, he, _, rfl | rfl, rfl⟩ | ⟨A, hA, _, rfl, rfl⟩)
            · exact Or.inl ⟨e, he, rfl⟩
            · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
            · exact Or.inr (Or.inr ⟨A, hA, rfl⟩),
    by rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨A, hA, rfl⟩)
       · exact Or.inl ⟨e, he, {0}, Or.inl rfl, rfl⟩
       · exact Or.inl ⟨e, he, {1}, Or.inr rfl, rfl⟩
       · exact Or.inr ⟨A, hA, ({0}, {1}), rfl, rfl⟩⟩

/-- Box product $G \mathbin{\square} D$ of a directed hypergraph `G` with a loopless digraph `D`
(including the 0-step line digraph $I_0$ on `Fin 1`). -/
def DirHypergraph.boxProdDigraph {V W : Type*} (G : DirHypergraph V) (D : Digraph W)
    (hloop : D.IsLoopless) : DirHypergraph (V × W) where
  arrows :=
    { p : Set (V × W) × Set (V × W) |
        (∃ e ∈ G.arrows, ∃ w : W, p = (e.1 ×ˢ {w}, e.2 ×ˢ {w})) ∨
        (∃ C ∈ G.endpointSets, ∃ w₁ w₂ : W, D.Adj w₁ w₂ ∧ p = (C ×ˢ {w₁}, C ×ˢ {w₂})) }
  orig_nonempty := by
    rintro p (⟨e, he, w, rfl⟩ | ⟨C, hC, w₁, _, _, rfl⟩)
    · exact (G.orig_nonempty e he).prod (singleton_nonempty w)
    · exact (G.nonempty_of_mem_endpointSets hC).prod (singleton_nonempty w₁)
  end_nonempty := by
    rintro p (⟨e, he, w, rfl⟩ | ⟨C, hC, _, w₂, _, rfl⟩)
    · exact (G.end_nonempty e he).prod (singleton_nonempty w)
    · exact (G.nonempty_of_mem_endpointSets hC).prod (singleton_nonempty w₂)
  disjoint_orig_end := by
    rintro p (⟨e, he, _, rfl⟩ | ⟨_, _, w₁, w₂, hadj, rfl⟩)
    · exact Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨h₁, _⟩ ⟨h₂, _⟩ ↦
        Set.disjoint_left.mp (G.disjoint_orig_end e he) h₁ h₂
    · exact Set.disjoint_left.mpr fun ⟨_, u⟩ ⟨_, hu₁⟩ ⟨_, hu₂⟩ ↦
        hloop.ne_of_adj hadj ((mem_singleton_iff.mp hu₁).symm.trans (mem_singleton_iff.mp hu₂))
  iUnion_arrows_eq_univ := by
    rintro ⟨v, w⟩; obtain ⟨⟨A, B⟩, he, hvA | hvB⟩ := G.iUnion_arrows_eq_univ v
    · exact ⟨(A ×ˢ {w}, B ×ˢ {w}), Or.inl ⟨(A, B), he, w, rfl⟩, Or.inl ⟨hvA, rfl⟩⟩
    · exact ⟨(A ×ˢ {w}, B ×ˢ {w}), Or.inl ⟨(A, B), he, w, rfl⟩, Or.inr ⟨hvB, rfl⟩⟩

@[simp, grind =] theorem DirHypergraph.mem_boxProdDigraph_arrows_iff {V W : Type*}
    {G : DirHypergraph V} {D : Digraph W} {hloop : D.IsLoopless}
    {p : Set (V × W) × Set (V × W)} :
    p ∈ (G.boxProdDigraph D hloop).arrows ↔
      (∃ e ∈ G.arrows, ∃ w : W, p = (e.1 ×ˢ {w}, e.2 ×ˢ {w})) ∨
      (∃ C ∈ G.endpointSets, ∃ w₁ w₂ : W, D.Adj w₁ w₂ ∧ p = (C ×ˢ {w₁}, C ×ˢ {w₂})) := .rfl

/-- Whenever `D` is a non-isolated loopless digraph, `G.boxProd` with
`digraphToDirHypergraph D hloop hcov` coincides with `G.boxProdDigraph D hloop`. -/
@[simp] theorem boxProd_digraphToDirHypergraph_eq_boxProdDigraph {V W : Type*}
    (G : DirHypergraph V) (D : Digraph W)
    (hloop : D.IsLoopless) (hcov : ∀ w : W, ∃ u : W, D.Adj w u ∨ D.Adj u w) :
    G.boxProd (digraphToDirHypergraph D hloop hcov) = G.boxProdDigraph D hloop := by
  ext p
  simp only [DirHypergraph.mem_boxProd_arrows_iff, digraphToDirHypergraph_endpointSets,
    mem_range, mem_digraphToDirHypergraph_arrows_iff, DirHypergraph.mem_boxProdDigraph_arrows_iff]
  exact ⟨by rintro (⟨e, he, _, ⟨w, rfl⟩, rfl⟩ | ⟨C, hC, _, ⟨w₁, w₂, hadj, rfl⟩, rfl⟩)
            · exact Or.inl ⟨e, he, w, rfl⟩
            · exact Or.inr ⟨C, hC, w₁, w₂, hadj, rfl⟩,
    by rintro (⟨e, he, w, rfl⟩ | ⟨C, hC, w₁, w₂, hadj, rfl⟩)
       · exact Or.inl ⟨e, he, {w}, ⟨w, rfl⟩, rfl⟩
       · exact Or.inr ⟨C, hC, ({w₁}, {w₂}), ⟨w₁, w₂, hadj, rfl⟩, rfl⟩⟩

/-- Functoriality of `DirHypergraph.boxProdDigraph` in both arguments. -/
def DirHypergraph.Hom.boxProdDigraphMap {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : DirHypergraph V₁} {G₂ : DirHypergraph V₂}
    {D₁ : Digraph W₁} {D₂ : Digraph W₂}
    (hloop₁ : D₁.IsLoopless) (hloop₂ : D₂.IsLoopless)
    (f : G₁.Hom G₂) (φ : D₁.Hom D₂) :
    (G₁.boxProdDigraph D₁ hloop₁).Hom (G₂.boxProdDigraph D₂ hloop₂) :=
  Hom.ofMapVerts (Prod.map f.mapVerts φ) (by
    rintro p (⟨e, he, w, rfl⟩ | ⟨C, hC, w₁, w₂, hadj, rfl⟩)
    · exact Or.inl ⟨(f.mapVerts '' e.1, f.mapVerts '' e.2), f.map_arrow_mem he, φ w,
        by simp [Set.prodMap_image_prod]⟩
    · exact Or.inr ⟨f.mapVerts '' C, f.map_endpointSets hC, φ w₁, φ w₂, φ.map_rel hadj,
        by simp [Set.prodMap_image_prod]⟩)

@[simp] theorem DirHypergraph.Hom.boxProdDigraphMap_mapVerts {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : DirHypergraph V₁} {G₂ : DirHypergraph V₂}
    {D₁ : Digraph W₁} {D₂ : Digraph W₂}
    (hloop₁ : D₁.IsLoopless) (hloop₂ : D₂.IsLoopless)
    (f : G₁.Hom G₂) (φ : D₁.Hom D₂) :
    (Hom.boxProdDigraphMap hloop₁ hloop₂ f φ).mapVerts = Prod.map f.mapVerts φ := rfl

private lemma image_mk_prod_singleton {V W : Type*} (S : Set V) (k : W) :
    (fun v ↦ (v, k)) '' S = S ×ˢ ({k} : Set W) := by ext ⟨_, _⟩; simp [eq_comm]

/-- Slice inclusion `G → G □ D` sending `v ↦ (v, k)` at any vertex `k : W`. -/
def DirHypergraph.sliceIn {V W : Type*} (G : DirHypergraph V) (D : Digraph W)
    (hloop : D.IsLoopless) (k : W) : G.Hom (G.boxProdDigraph D hloop) :=
  Hom.ofMapVerts (fun v ↦ (v, k)) (by
    intro e he; refine Or.inl ⟨e, he, k, ?_⟩
    rw [image_mk_prod_singleton, image_mk_prod_singleton])

@[simp] theorem DirHypergraph.sliceIn_mapVerts {V W : Type*} (G : DirHypergraph V) (D : Digraph W)
    (hloop : D.IsLoopless) (k : W) :
    (G.sliceIn D hloop k).mapVerts = fun v ↦ (v, k) := rfl

/-- Slice inclusion $G \to G \mathbin{\square} I_{m+1}$ sending `v ↦ (v, k)`. -/
def DirHypergraph.sliceLine {V : Type*} {m : ℕ} (G : DirHypergraph V)
    (dirs : Fin (m + 1) → Bool) (k : Fin (m + 2)) :
    G.Hom (G.boxProd (lineDirHypergraph dirs)) :=
  Hom.ofMapVerts (fun v ↦ (v, k)) (by
    intro e he; refine Or.inl ⟨e, he, {k}, by simp, ?_⟩
    rw [image_mk_prod_singleton, image_mk_prod_singleton])

@[simp] theorem DirHypergraph.sliceLine_mapVerts {V : Type*} {m : ℕ} (G : DirHypergraph V)
    (dirs : Fin (m + 1) → Bool) (k : Fin (m + 2)) :
    (G.sliceLine dirs k).mapVerts = fun v ↦ (v, k) := rfl

/-- Bottom slice inclusion $G \to G \mathbin{\square} I_1$ sending `v ↦ (v, 0)`. -/
def DirHypergraph.sliceZero {V : Type*} (G : DirHypergraph V) (dir : Bool) :
    G.Hom (G.boxProd (lineDirHypergraphOne dir)) :=
  G.sliceLine (fun _ : Fin 1 ↦ dir) 0

@[simp] theorem DirHypergraph.sliceZero_mapVerts {V : Type*} (G : DirHypergraph V) (dir : Bool) :
    (G.sliceZero dir).mapVerts = fun v ↦ (v, 0) := rfl

/-- Top slice inclusion $G \to G \mathbin{\square} I_1$ sending `v ↦ (v, 1)`. -/
def DirHypergraph.sliceOne {V : Type*} (G : DirHypergraph V) (dir : Bool) :
    G.Hom (G.boxProd (lineDirHypergraphOne dir)) :=
  G.sliceLine (fun _ : Fin 1 ↦ dir) 1

@[simp] theorem DirHypergraph.sliceOne_mapVerts {V : Type*} (G : DirHypergraph V) (dir : Bool) :
    (G.sliceOne dir).mapVerts = fun v ↦ (v, 1) := rfl

end BoxProductAndLineDigraphs

/-! ## 4. Homotopy of Directed Hypergraphs and Homotopy Category ${h}\mathcal{DH}$ -/

section Homotopy

/-- Two morphisms `f₀, f₁ : G → H` of directed hypergraphs are one-step homotopic (`f₀ ≃₁ f₁`) if
there exist `dir : Bool` and `F : G □ I₁(dir) → H` restricting to `f₀` at `0` and `f₁` at `1`. -/
def OneStepHomotopic {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f₀ f₁ : G.Hom H) : Prop :=
  ∃ (dir : Bool) (F : (G.boxProd (lineDirHypergraphOne dir)).Hom H),
    F.comp (G.sliceZero dir) = f₀ ∧ F.comp (G.sliceOne dir) = f₁

/-- Unfolding lemma for `OneStepHomotopic`. -/
lemma oneStepHomotopic_def {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f₀ f₁ : G.Hom H) :
    OneStepHomotopic f₀ f₁ =
      ∃ (dir : Bool) (F : (G.boxProd (lineDirHypergraphOne dir)).Hom H),
        F.comp (G.sliceZero dir) = f₀ ∧ F.comp (G.sliceOne dir) = f₁ := rfl

@[simp, grind =] theorem oneStepHomotopic_iff {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H} :
    OneStepHomotopic f₀ f₁ ↔
      ∃ (dir : Bool) (F : (G.boxProd (lineDirHypergraphOne dir)).Hom H),
        F.comp (G.sliceZero dir) = f₀ ∧ F.comp (G.sliceOne dir) = f₁ := .rfl

/-- Endpoint-swapping morphism $I_1(\neg \mathrm{dir}) \to I_1(\mathrm{dir})$ exchanging `0` and
`1`. -/
def swapLineOneHom (dir : Bool) :
    (lineDirHypergraphOne (!dir)).Hom (lineDirHypergraphOne dir) :=
  DirHypergraph.Hom.ofMapVerts (fun i : Fin 2 ↦ 1 - i) (by
    intro e he; rw [mem_lineDirHypergraphOne_arrows_iff] at he ⊢; subst he; cases dir <;> simp)

@[simp] theorem swapLineOneHom_mapVerts (dir : Bool) :
    (swapLineOneHom dir).mapVerts = fun i : Fin 2 ↦ 1 - i := rfl

/-- Symmetry of one-step homotopy by flipping `dir` to `!dir` and swapping `0 ↔ 1` on `Fin 2`. -/
theorem OneStepHomotopic.symm {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    {f₀ f₁ : G.Hom H} (h : OneStepHomotopic f₀ f₁) : OneStepHomotopic f₁ f₀ := by
  obtain ⟨dir, F, h₀, h₁⟩ := h
  exact ⟨!dir, F.comp (DirHypergraph.Hom.boxProdMap (DirHypergraph.Hom.id G)
    (swapLineOneHom dir)), by rw [← h₁]; ext v; simp, by rw [← h₀]; ext v; simp⟩

/-- Stability of one-step homotopy under precomposition (`f₀ ∘ h ≃₁ f₁ ∘ h`). -/
theorem OneStepHomotopic.comp_right {U V W : Type*}
    {F₀ : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    {f₀ f₁ : G.Hom H} (hf : OneStepHomotopic f₀ f₁) (h : F₀.Hom G) :
    OneStepHomotopic (f₀.comp h) (f₁.comp h) := by
  obtain ⟨dir, K, hk₀, hk₁⟩ := hf
  exact ⟨dir, K.comp (DirHypergraph.Hom.boxProdMap h
    (DirHypergraph.Hom.id (lineDirHypergraphOne dir))),
    by rw [← hk₀]; ext u; rfl, by rw [← hk₁]; ext u; rfl⟩

/-- Stability of one-step homotopy under postcomposition (`g ∘ f₀ ≃₁ g ∘ f₁`). -/
theorem OneStepHomotopic.comp_left {V W X : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {K : DirHypergraph X}
    (g : H.Hom K) {f₀ f₁ : G.Hom H} (hf : OneStepHomotopic f₀ f₁) :
    OneStepHomotopic (g.comp f₀) (g.comp f₁) := by
  obtain ⟨dir, F, hf₀, hf₁⟩ := hf
  exact ⟨dir, g.comp F, by rw [DirHypergraph.Hom.comp_assoc, hf₀],
    by rw [DirHypergraph.Hom.comp_assoc, hf₁]⟩

/-- Two morphisms `f, g : G → H` of directed hypergraphs are homotopic (`f ≃ g`) if they can be
connected by a finite chain `f = seq 0 ≃₁ seq 1 ≃₁ ⋯ ≃₁ seq n = g` of one-step homotopies. -/
def Homotopic {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f g : G.Hom H) : Prop :=
  ∃ (n : ℕ) (seq : Fin (n + 1) → G.Hom H),
    seq 0 = f ∧ seq (Fin.last n) = g ∧
      ∀ k : Fin n, OneStepHomotopic (seq k.castSucc) (seq k.succ)

/-- Unfolding lemma for `Homotopic`. -/
lemma homotopic_def {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f g : G.Hom H) :
    Homotopic f g =
      ∃ (n : ℕ) (seq : Fin (n + 1) → G.Hom H),
        seq 0 = f ∧ seq (Fin.last n) = g ∧
          ∀ k : Fin n, OneStepHomotopic (seq k.castSucc) (seq k.succ) := rfl

@[simp, grind =] theorem homotopic_iff {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    {f g : G.Hom H} :
    Homotopic f g ↔
      ∃ (n : ℕ) (seq : Fin (n + 1) → G.Hom H),
        seq 0 = f ∧ seq (Fin.last n) = g ∧
          ∀ k : Fin n, OneStepHomotopic (seq k.castSucc) (seq k.succ) := .rfl

/-- Every one-step homotopy is a 1-chain homotopy. -/
theorem OneStepHomotopic.homotopic {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    {f g : G.Hom H} (h : OneStepHomotopic f g) : Homotopic f g :=
  ⟨1, ![f, g], rfl, rfl, fun k ↦ by fin_cases k; exact h⟩

/-- Reflexivity of homotopy (`n = 0`). -/
theorem Homotopic.refl {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : Homotopic f f :=
  ⟨0, fun _ ↦ f, rfl, rfl, fun k ↦ Fin.elim0 k⟩

/-- Symmetry of homotopy by reversing the chain via `Fin.rev`. -/
theorem Homotopic.symm {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    {f g : G.Hom H} (h : Homotopic f g) : Homotopic g f := by
  obtain ⟨n, seq, h₀, hn, hstep⟩ := h
  refine ⟨n, fun i ↦ seq i.rev, by simpa using hn, by simpa using h₀, fun k ↦ ?_⟩
  change OneStepHomotopic (seq k.castSucc.rev) (seq k.succ.rev)
  rw [Fin.rev_castSucc, Fin.rev_succ]
  exact (hstep k.rev).symm

/-- Transitivity of homotopy by concatenating chains of length `n` and `m`. -/
theorem Homotopic.trans {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    {f g h : G.Hom H} (hfg : Homotopic f g) (hgh : Homotopic g h) : Homotopic f h := by
  obtain ⟨n, seq₁, h₁₀, h₁n, hstep₁⟩ := hfg
  obtain ⟨m, seq₂, h₂₀, h₂m, hstep₂⟩ := hgh
  let seq : Fin (n + m + 1) → G.Hom H := fun i ↦
    if hi : i.1 ≤ n then seq₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ else seq₂ ⟨i.1 - n, by omega⟩
  refine ⟨n + m, seq, by simp [seq, h₁₀], ?_, fun k ↦ ?_⟩
  · simp only [seq, Fin.val_last]; split_ifs with hnm
    · have hm0 : m = 0 := by omega
      subst hm0
      have hlast0 : (Fin.last 0 : Fin (0 + 1)) = 0 := by ext; simp
      exact (congrArg seq₁ (by ext; simp)).trans (h₁n.trans (h₂₀.symm.trans (hlast0 ▸ h₂m)))
    · rw [(by ext; simp : (⟨n + m - n, by omega⟩ : Fin (m + 1)) = Fin.last m), h₂m]
  · by_cases hk : k.1 < n
    · have hk1 : (k.castSucc : Fin (n + m + 1)).1 ≤ n := by simp [Fin.val_castSucc]; omega
      have hk2 : (k.succ : Fin (n + m + 1)).1 ≤ n := by simp; omega
      simp only [seq, hk1, ↓reduceDIte, hk2]; exact hstep₁ ⟨k.1, hk⟩
    · have hk2 : ¬ (k.succ : Fin (n + m + 1)).1 ≤ n := by simp; omega
      let j : Fin m := ⟨k.1 - n, by omega⟩
      by_cases heq : k.1 = n
      · have hk1 : (k.castSucc : Fin (n + m + 1)).1 ≤ n := by simp [Fin.val_castSucc, heq]
        simp only [seq, hk1, ↓reduceDIte, hk2]
        rw [(by ext; simp [Fin.val_castSucc, heq] :
              (⟨(k.castSucc : Fin (n + m + 1)).1, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) =
                Fin.last n), h₁n, ← h₂₀,
            ← (by ext; simp [j, heq] : j.castSucc = 0),
            (by ext; simp [j, heq] :
              (⟨(k.succ : Fin (n + m + 1)).1 - n, by omega⟩ : Fin (m + 1)) = j.succ)]
        exact hstep₂ j
      · have hk1 : ¬ (k.castSucc : Fin (n + m + 1)).1 ≤ n := by simp [Fin.val_castSucc]; omega
        simp only [seq, hk1, ↓reduceDIte, hk2]
        rw [(by ext; simp [j, Fin.val_castSucc] :
              (⟨(k.castSucc : Fin (n + m + 1)).1 - n, by omega⟩ : Fin (m + 1)) = j.castSucc),
            (by ext; simp [j]; omega :
              (⟨(k.succ : Fin (n + m + 1)).1 - n, by omega⟩ : Fin (m + 1)) = j.succ)]
        exact hstep₂ j

/-- `Homotopic` is an equivalence relation on `G.Hom H`. -/
theorem Homotopic.equivalence {V W : Type*} (G : DirHypergraph V) (H : DirHypergraph W) :
    _root_.Equivalence (@Homotopic V W G H) :=
  ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

/-- `Homotopic` coincides with the equivalence closure `Relation.EqvGen OneStepHomotopic`. -/
theorem homotopic_iff_eqvGen_oneStepHomotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H} :
    Homotopic f g ↔ Relation.EqvGen OneStepHomotopic f g := by
  constructor
  · rintro ⟨n, seq, rfl, rfl, hstep⟩
    suffices ∀ m : Fin (n + 1), Relation.EqvGen OneStepHomotopic (seq 0) (seq m) from
      this (Fin.last n)
    intro ⟨m, hm⟩
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_lt_succ hm
      exact .trans _ _ _ (ih (Nat.lt_succ_of_lt hm_lt)) (.rel _ _ (hstep ⟨m, hm_lt⟩))
  · intro h; induction h with
    | rel _ _ hab => exact hab.homotopic
    | refl a => exact Homotopic.refl a
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Stability of homotopy under precomposition (`f₀ ∘ g ≃ f₁ ∘ g`). -/
theorem Homotopic.comp_right {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    {f₀ f₁ : G.Hom H} (hf : Homotopic f₀ f₁) (g : F.Hom G) :
    Homotopic (f₀.comp g) (f₁.comp g) :=
  let ⟨n, seq, h₀, hn, hstep⟩ := hf
  ⟨n, fun i ↦ (seq i).comp g, congrArg (·.comp g) h₀, congrArg (·.comp g) hn,
    fun k ↦ (hstep k).comp_right g⟩

/-- Stability of homotopy under postcomposition (`g ∘ f₀ ≃ g ∘ f₁`). -/
theorem Homotopic.comp_left {V W X : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {K : DirHypergraph X}
    (g : H.Hom K) {f₀ f₁ : G.Hom H} (hf : Homotopic f₀ f₁) :
    Homotopic (g.comp f₀) (g.comp f₁) :=
  let ⟨n, seq, h₀, hn, hstep⟩ := hf
  ⟨n, fun i ↦ g.comp (seq i), congrArg (g.comp ·) h₀, congrArg (g.comp ·) hn,
    fun k ↦ (hstep k).comp_left g⟩

/-- Horizontal composition of homotopic morphisms (`g₀ ∘ f₀ ≃ g₁ ∘ f₁`). -/
theorem Homotopic.comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    {g₀ g₁ : G.Hom H} {f₀ f₁ : F.Hom G} (hg : Homotopic g₀ g₁) (hf : Homotopic f₀ f₁) :
    Homotopic (g₀.comp f₀) (g₁.comp f₁) :=
  (hg.comp_right f₀).trans (hf.comp_left g₁)

/-- Morphisms `f : G → H` and `g : H → G` are homotopy inverses if `f ∘ g ≃ id_H` and
`g ∘ f ≃ id_G`. -/
def IsHomotopyInverse {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) (g : H.Hom G) : Prop :=
  Homotopic (f.comp g) (DirHypergraph.Hom.id H) ∧
  Homotopic (g.comp f) (DirHypergraph.Hom.id G)

/-- Two directed hypergraphs `G` and `H` are homotopy equivalent (`G ≃ H`) if there exist morphisms
`f : G → H` and `g : H → G` that are homotopy inverses of each other. -/
def HomotopyEquiv {V W : Type*} (G : DirHypergraph V) (H : DirHypergraph W) : Prop :=
  ∃ (f : G.Hom H) (g : H.Hom G), IsHomotopyInverse f g

/-- Reflexivity of homotopy equivalence of directed hypergraphs. -/
theorem HomotopyEquiv.refl {V : Type*} (G : DirHypergraph V) : HomotopyEquiv G G :=
  ⟨DirHypergraph.Hom.id G, DirHypergraph.Hom.id G,
    by simpa using Homotopic.refl (DirHypergraph.Hom.id G),
    by simpa using Homotopic.refl (DirHypergraph.Hom.id G)⟩

/-- Symmetry of homotopy equivalence of directed hypergraphs. -/
theorem HomotopyEquiv.symm {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (h : HomotopyEquiv G H) : HomotopyEquiv H G :=
  let ⟨f, g, hfg, hgf⟩ := h; ⟨g, f, hgf, hfg⟩

/-- Transitivity of homotopy equivalence of directed hypergraphs. -/
theorem HomotopyEquiv.trans {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (h₁ : HomotopyEquiv F G) (h₂ : HomotopyEquiv G H) : HomotopyEquiv F H := by
  obtain ⟨f₁, g₁, hf₁g₁, hg₁f₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂g₂, hg₂f₂⟩ := h₂
  refine ⟨f₂.comp f₁, g₁.comp g₂, ?_, ?_⟩
  · rw [show (f₂.comp f₁).comp (g₁.comp g₂) = f₂.comp ((f₁.comp g₁).comp g₂) by
      simp [DirHypergraph.Hom.comp_assoc]]
    exact ((hf₁g₁.comp_right g₂).comp_left f₂).trans (by simpa using hf₂g₂)
  · rw [show (g₁.comp g₂).comp (f₂.comp f₁) = g₁.comp ((g₂.comp f₂).comp f₁) by
      simp [DirHypergraph.Hom.comp_assoc]]
    exact ((hg₂f₂.comp_right f₁).comp_left g₁).trans (by simpa using hg₁f₁)

private def stepLineHom {n : ℕ} (dirs : Fin n → Bool) (k : Fin n) :
    (lineDigraph (fun _ : Fin 1 ↦ dirs k)).Hom (lineDigraph dirs) where
  toFun i := Fin.cases k.castSucc (fun _ ↦ k.succ) i
  map_rel' := by
    rintro i j ⟨z, ⟨hz, rfl, rfl⟩ | ⟨hz, rfl, rfl⟩⟩ <;> fin_cases z
    · exact ⟨k, Or.inl ⟨hz, rfl, rfl⟩⟩
    · exact ⟨k, Or.inr ⟨hz, rfl, rfl⟩⟩

private lemma image_step_slice_eq {V W : Type*} {n : ℕ}
    (seq : Fin (n + 1) → V → W) (Fk : V × Fin 2 → W)
    (C : Set V) (idx : Fin (n + 1)) (b : Fin 2) (hslice : ∀ v : V, Fk (v, b) = seq idx v) :
    (fun p : V × Fin (n + 1) ↦ seq p.2 p.1) '' (C ×ˢ {idx}) = Fk '' (C ×ˢ {b}) := by
  ext x; simp only [mem_image, Prod.exists, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨v, _, ⟨hv, rfl⟩, rfl⟩; exact ⟨v, b, ⟨hv, rfl⟩, hslice v⟩
  · rintro ⟨v, _, ⟨hv, rfl⟩, rfl⟩; exact ⟨v, idx, ⟨hv, rfl⟩, (hslice v).symm⟩

/-- **Characterization of homotopy via line digraphs**: two morphisms `f, g : G → H` of directed
hypergraphs are homotopic if and only if there exist `n : ℕ`, `dirs : Fin n → Bool`, and a morphism
`F : G □ I_n → H` restricting to `f` at `0` and to `g` at `Fin.last n`. -/
theorem homotopic_iff_exists_lineDigraph {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H} :
    Homotopic f g ↔
      ∃ (n : ℕ) (dirs : Fin n → Bool)
        (F : (G.boxProdDigraph (lineDigraph dirs) (isLoopless_lineDigraph dirs)).Hom H),
        F.comp (G.sliceIn _ _ 0) = f ∧ F.comp (G.sliceIn _ _ (Fin.last n)) = g := by
  constructor
  · rintro ⟨n, seq, h₀, hn, hstep⟩
    classical
    let dirs : Fin n → Bool := fun k ↦ (hstep k).choose
    let Fk : ∀ k : Fin n, (G.boxProd (lineDirHypergraphOne (dirs k))).Hom H :=
      fun k ↦ (hstep k).choose_spec.choose
    have hFk₀ (k : Fin n) (v : V) : (Fk k).mapVerts (v, 0) = (seq k.castSucc).mapVerts v :=
      congrFun (congrArg DirHypergraph.Hom.mapVerts (hstep k).choose_spec.choose_spec.1) v
    have hFk₁ (k : Fin n) (v : V) : (Fk k).mapVerts (v, 1) = (seq k.succ).mapVerts v :=
      congrFun (congrArg DirHypergraph.Hom.mapVerts (hstep k).choose_spec.choose_spec.2) v
    let F : (G.boxProdDigraph (lineDigraph dirs) (isLoopless_lineDigraph dirs)).Hom H :=
      DirHypergraph.Hom.ofMapVerts (fun p ↦ (seq p.2).mapVerts p.1) (by
        rintro p (⟨e, he, w, rfl⟩ | ⟨C, hC, w₁, w₂, hadj, rfl⟩)
        · rw [show (fun p : V × Fin (n + 1) ↦ (seq p.2).mapVerts p.1) '' (e.1 ×ˢ {w}) =
              (seq w).mapVerts '' e.1 by ext x; simp,
            show (fun p : V × Fin (n + 1) ↦ (seq p.2).mapVerts p.1) '' (e.2 ×ˢ {w}) =
              (seq w).mapVerts '' e.2 by ext x; simp]
          exact (seq w).map_arrow_mem he
        · obtain ⟨k, ⟨hdir, rfl, rfl⟩ | ⟨hdir, rfl, rfl⟩⟩ := hadj
          · rw [image_step_slice_eq (fun i ↦ (seq i).mapVerts) (Fk k).mapVerts C k.castSucc 0
                (hFk₀ k),
              image_step_slice_eq (fun i ↦ (seq i).mapVerts) (Fk k).mapVerts C k.succ 1 (hFk₁ k)]
            exact (Fk k).map_arrow_mem (Or.inr ⟨C, hC, ({0}, {1}), by simp [hdir], rfl⟩)
          · rw [image_step_slice_eq (fun i ↦ (seq i).mapVerts) (Fk k).mapVerts C k.succ 1 (hFk₁ k),
              image_step_slice_eq (fun i ↦ (seq i).mapVerts) (Fk k).mapVerts C k.castSucc 0
                (hFk₀ k)]
            exact (Fk k).map_arrow_mem (Or.inr ⟨C, hC, ({1}, {0}), by simp [hdir], rfl⟩))
    exact ⟨n, dirs, F, by rw [← h₀]; ext v; rfl, by rw [← hn]; ext v; rfl⟩
  · rintro ⟨n, dirs, F, hf, hg⟩
    refine ⟨n, fun i ↦ F.comp (G.sliceIn _ _ i), hf, hg, fun k ↦ ?_⟩
    have hboxEq : G.boxProd (lineDirHypergraphOne (dirs k)) =
        G.boxProdDigraph (lineDigraph (fun _ : Fin 1 ↦ dirs k)) (isLoopless_lineDigraph _) :=
      boxProd_digraphToDirHypergraph_eq_boxProdDigraph G _ _ _
    let emb : (G.boxProd (lineDirHypergraphOne (dirs k))).Hom
        (G.boxProdDigraph (lineDigraph dirs) (isLoopless_lineDigraph dirs)) :=
      DirHypergraph.Hom.ofMapVerts (Prod.map _root_.id (stepLineHom dirs k)) (fun p hp ↦
        (DirHypergraph.Hom.boxProdDigraphMap
          (isLoopless_lineDigraph (fun _ : Fin 1 ↦ dirs k)) (isLoopless_lineDigraph dirs)
          (DirHypergraph.Hom.id G) (stepLineHom dirs k)).map_arrow_mem (hboxEq ▸ hp))
    exact ⟨dirs k, F.comp emb, by ext v; rfl, by ext v; rfl⟩

/-- Positive-length `G.boxProd (lineDirHypergraph dirs)` variant of the line-digraph homotopy
characterization whenever `f ≠ g`. -/
theorem homotopic_iff_exists_lineDirHypergraph_of_ne {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H} (hne : f ≠ g) :
    Homotopic f g ↔
      ∃ (m : ℕ) (dirs : Fin (m + 1) → Bool)
        (F : (G.boxProd (lineDirHypergraph dirs)).Hom H),
        F.comp (G.sliceLine dirs 0) = f ∧ F.comp (G.sliceLine dirs (Fin.last (m + 1))) = g := by
  rw [homotopic_iff_exists_lineDigraph]
  constructor
  · rintro ⟨n, dirs, F, hf, hg⟩
    cases n with
    | zero => exact (hne (hf.symm.trans hg)).elim
    | succ m =>
      have hEq := boxProd_digraphToDirHypergraph_eq_boxProdDigraph G (lineDigraph dirs)
        (isLoopless_lineDigraph dirs) (lineDigraph_exists_adj dirs)
      exact ⟨m, dirs, DirHypergraph.Hom.ofMapVerts F.mapVerts
        (fun e he ↦ F.map_arrow_mem (hEq ▸ he)),
        by rw [← hf]; ext v; rfl, by rw [← hg]; ext v; rfl⟩
  · rintro ⟨m, dirs, F, hf, hg⟩
    have hEq := boxProd_digraphToDirHypergraph_eq_boxProdDigraph G (lineDigraph dirs)
      (isLoopless_lineDigraph dirs) (lineDigraph_exists_adj dirs)
    exact ⟨m + 1, dirs, DirHypergraph.Hom.ofMapVerts F.mapVerts
      (fun e he ↦ F.map_arrow_mem (hEq.symm ▸ he)),
      by rw [← hf]; ext v; rfl, by rw [← hg]; ext v; rfl⟩

/-- Homotopy relation as a categorical `HomRel` on `DirHypergraphCat`. -/
def dirHypergraphHomRel : HomRel DirHypergraphCat.{u} := fun _ _ f g ↦ Homotopic f g

/-- `dirHypergraphHomRel` is stable under categorical precomposition. -/
instance instIsStableUnderPrecompDirHypergraphHomRel :
    HomRel.IsStableUnderPrecomp dirHypergraphHomRel.{u} where
  comp_left {_ _ _} f {_ _} h := Homotopic.comp_right h f

/-- `dirHypergraphHomRel` is stable under categorical postcomposition. -/
instance instIsStableUnderPostcompDirHypergraphHomRel :
    HomRel.IsStableUnderPostcomp dirHypergraphHomRel.{u} where
  comp_right {_ _ _} {_ _} g h := Homotopic.comp_left g h

/-- `dirHypergraphHomRel` is a categorical congruence on `DirHypergraphCat`. -/
instance instCongruenceDirHypergraphHomRel :
    CategoryTheory.Congruence dirHypergraphHomRel.{u} where
  equivalence {X Y} := Homotopic.equivalence X.hypergraph Y.hypergraph

/-- The homotopy category ${h}\mathcal{DH}$ of directed hypergraphs, constructed as the categorical
quotient of `DirHypergraphCat` by `Homotopic`. -/
abbrev HomotopyDirHypergraphCat : Type (u + 1) :=
  CategoryTheory.Quotient dirHypergraphHomRel.{u}

/-- Canonical quotient functor $\mathcal{DH} \to {h}\mathcal{DH}$. -/
abbrev homotopyQuotientFunctor : DirHypergraphCat.{u} ⥤ HomotopyDirHypergraphCat.{u} :=
  CategoryTheory.Quotient.functor dirHypergraphHomRel.{u}

/-- Two morphisms in $\mathcal{DH}$ become equal in ${h}\mathcal{DH}$ if and only if they are
homotopic. -/
theorem homotopyQuotientFunctor_map_eq_iff {X Y : DirHypergraphCat.{u}} (f g : X ⟶ Y) :
    homotopyQuotientFunctor.map f = homotopyQuotientFunctor.map g ↔ Homotopic f g :=
  CategoryTheory.Quotient.functor_map_eq_iff dirHypergraphHomRel.{u} f g

/-- A morphism `f : X ⟶ Y` in `DirHypergraphCat` becomes an isomorphism in
`HomotopyDirHypergraphCat` if and only if it admits a homotopy inverse. -/
theorem isIso_homotopyQuotientFunctor_map_iff {X Y : DirHypergraphCat.{u}} (f : X ⟶ Y) :
    IsIso (homotopyQuotientFunctor.map f) ↔ ∃ g : Y ⟶ X, IsHomotopyInverse f g := by
  constructor
  · rintro ⟨invBar, hfg, hgf⟩
    obtain ⟨g, rfl⟩ :=
      (CategoryTheory.Quotient.full_functor dirHypergraphHomRel.{u}).map_surjective invBar
    rw [← homotopyQuotientFunctor.map_comp, ← homotopyQuotientFunctor.map_id] at hfg hgf
    exact ⟨g, (homotopyQuotientFunctor_map_eq_iff (g ≫ f) (𝟙 Y)).mp hgf,
      (homotopyQuotientFunctor_map_eq_iff (f ≫ g) (𝟙 X)).mp hfg⟩
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨homotopyQuotientFunctor.map g,
      by rw [← homotopyQuotientFunctor.map_comp, ← homotopyQuotientFunctor.map_id]
         exact (homotopyQuotientFunctor_map_eq_iff (f ≫ g) (𝟙 X)).mpr hgf,
      by rw [← homotopyQuotientFunctor.map_comp, ← homotopyQuotientFunctor.map_id]
         exact (homotopyQuotientFunctor_map_eq_iff (g ≫ f) (𝟙 Y)).mpr hfg⟩⟩

end Homotopy

/-! ## 5. Non-Vacuity and Genuine Multi-Vertex Hyperedge Homotopy Equivalence Witnesses -/

section Witnesses

/-- On any nonempty vertex type `V`, the identity morphism `Hom.id G` is **not** one-step homotopic
to itself, because any `C ∈ G.endpointSets` would map `(C × {0}, C × {1})` (or its reverse) to
`(C, C)`, violating `disjoint_orig_end`. -/
theorem not_oneStepHomotopic_id {V : Type*} [Nonempty V] (G : DirHypergraph V) :
    ¬ OneStepHomotopic (DirHypergraph.Hom.id G) (DirHypergraph.Hom.id G) := by
  rintro ⟨dir, F, h₀, h₁⟩
  obtain ⟨C, hC⟩ := G.endpointSets_nonempty
  obtain ⟨v, hv⟩ := G.nonempty_of_mem_endpointSets hC
  have hF₀ (x : V) : F.mapVerts (x, 0) = x :=
    congrFun (congrArg DirHypergraph.Hom.mapVerts h₀) x
  have hF₁ (x : V) : F.mapVerts (x, 1) = x :=
    congrFun (congrArg DirHypergraph.Hom.mapVerts h₁) x
  cases dir
  · have himg := F.map_arrow_mem (Or.inr ⟨C, hC, ({1}, {0}), by simp, rfl⟩)
    exact Set.disjoint_left.mp (G.disjoint_orig_end _ himg)
      ⟨(v, 1), ⟨hv, rfl⟩, hF₁ v⟩ ⟨(v, 0), ⟨hv, rfl⟩, hF₀ v⟩
  · have himg := F.map_arrow_mem (Or.inr ⟨C, hC, ({0}, {1}), by simp, rfl⟩)
    exact Set.disjoint_left.mp (G.disjoint_orig_end _ himg)
      ⟨(v, 0), ⟨hv, rfl⟩, hF₀ v⟩ ⟨(v, 1), ⟨hv, rfl⟩, hF₁ v⟩

/-- Explicit $4$-vertex directed hypergraph `G₀` with two $2 \to 2$ multi-vertex hyperedges
`({0, 1}, {2, 3})` and `({2, 3}, {0, 1})`. -/
def G₀ : DirHypergraph (Fin 4) where
  arrows := {({0, 1}, {2, 3}), ({2, 3}, {0, 1})}
  orig_nonempty := by rintro e (rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨2, by simp⟩]
  end_nonempty := by rintro e (rfl | rfl) <;> [exact ⟨2, by simp⟩; exact ⟨0, by simp⟩]
  disjoint_orig_end := by
    rintro e (rfl | rfl) <;> rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;>
      fin_cases x <;> simp at hx₁ hx₂
  iUnion_arrows_eq_univ := fun v ↦ ⟨({0, 1}, {2, 3}), Or.inl rfl, by fin_cases v <;> simp⟩

/-- Explicit $6$-vertex directed hypergraph `H₀` with four $2 \to 2$ multi-vertex hyperedges
`({0, 1}, {2, 3})`, `({2, 3}, {0, 1})`, `({4, 5}, {2, 3})`, and `({2, 3}, {4, 5})`. -/
def H₀ : DirHypergraph (Fin 6) where
  arrows := {({0, 1}, {2, 3}), ({2, 3}, {0, 1}), ({4, 5}, {2, 3}), ({2, 3}, {4, 5})}
  orig_nonempty := by
    rintro e (rfl | rfl | rfl | rfl) <;>
      [exact ⟨0, by simp⟩; exact ⟨2, by simp⟩; exact ⟨4, by simp⟩; exact ⟨2, by simp⟩]
  end_nonempty := by
    rintro e (rfl | rfl | rfl | rfl) <;>
      [exact ⟨2, by simp⟩; exact ⟨0, by simp⟩; exact ⟨2, by simp⟩; exact ⟨4, by simp⟩]
  disjoint_orig_end := by
    rintro e (rfl | rfl | rfl | rfl) <;> rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;>
      fin_cases x <;> simp at hx₁ hx₂
  iUnion_arrows_eq_univ := by
    intro v; fin_cases v <;>
      [exact ⟨({0, 1}, {2, 3}), Or.inl rfl, by simp⟩;
       exact ⟨({0, 1}, {2, 3}), Or.inl rfl, by simp⟩;
       exact ⟨({0, 1}, {2, 3}), Or.inl rfl, by simp⟩;
       exact ⟨({0, 1}, {2, 3}), Or.inl rfl, by simp⟩;
       exact ⟨({4, 5}, {2, 3}), Or.inr (Or.inr (Or.inl rfl)), by simp⟩;
       exact ⟨({4, 5}, {2, 3}), Or.inr (Or.inr (Or.inl rfl)), by simp⟩]

private lemma H₀_endpointSets : H₀.endpointSets = {{0, 1}, {2, 3}, {4, 5}} := by
  ext C; simp only [DirHypergraph.mem_endpointSets_iff, H₀, mem_insert_iff, mem_singleton_iff]
  exact ⟨by rintro (⟨_, h | h | h | h⟩ | ⟨_, h | h | h | h⟩) <;>
            [exact Or.inl (congrArg Prod.fst h);
             exact Or.inr (Or.inl (congrArg Prod.fst h));
             exact Or.inr (Or.inr (congrArg Prod.fst h));
             exact Or.inr (Or.inl (congrArg Prod.fst h));
             exact Or.inr (Or.inl (congrArg Prod.snd h));
             exact Or.inl (congrArg Prod.snd h);
             exact Or.inr (Or.inl (congrArg Prod.snd h));
             exact Or.inr (Or.inr (congrArg Prod.snd h))],
    by rintro (rfl | rfl | rfl) <;>
       [exact Or.inl ⟨{2, 3}, Or.inl rfl⟩;
        exact Or.inl ⟨{0, 1}, Or.inr (Or.inl rfl)⟩;
        exact Or.inl ⟨{2, 3}, Or.inr (Or.inr (Or.inl rfl))⟩]⟩

private lemma image_pair_eq {α β : Type*} (f : α → β) (a b : α) :
    f '' ({a, b} : Set α) = {f a, f b} := by rw [image_insert_eq, image_singleton]

private lemma image_pair_prod_singleton {α β γ : Type*} (f : α × β → γ) (a b : α) (c : β) :
    f '' (({a, b} : Set α) ×ˢ ({c} : Set β)) = {f (a, c), f (b, c)} := by
  ext y; simp only [mem_image, Prod.exists, mem_prod, mem_insert_iff, mem_singleton_iff]
  exact ⟨by rintro ⟨_, _, ⟨rfl | rfl, rfl⟩, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl],
    by rintro (rfl | rfl) <;> [exact ⟨a, c, ⟨Or.inl rfl, rfl⟩, rfl⟩;
      exact ⟨b, c, ⟨Or.inr rfl, rfl⟩, rfl⟩]⟩

/-- Inclusion morphism `i : G₀ → H₀` embedding `Fin 4` as `{0, 1, 2, 3} ⊆ Fin 6`. -/
def inclG₀H₀ : G₀.Hom H₀ :=
  DirHypergraph.Hom.ofMapVerts (Fin.castLE (by decide)) (by
    rintro e (rfl | rfl) <;> rw [image_pair_eq, image_pair_eq] <;>
      [exact Or.inl rfl; exact Or.inr (Or.inl rfl)])

/-- Retraction morphism `r : H₀ → G₀` folding `{4, 5}` onto `{0, 1}`. -/
def retrH₀G₀ : H₀.Hom G₀ :=
  DirHypergraph.Hom.ofMapVerts ![0, 1, 2, 3, 0, 1] (by
    rintro e (rfl | rfl | rfl | rfl) <;> rw [image_pair_eq, image_pair_eq] <;>
      [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl; exact Or.inr rfl])

/-- Intermediate morphism `m : H₀ → H₀` sending `0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 1, 4 ↦ 2, 5 ↦ 3`. -/
def midH₀ : H₀.Hom H₀ :=
  DirHypergraph.Hom.ofMapVerts ![2, 3, 0, 1, 2, 3] (by
    rintro e (rfl | rfl | rfl | rfl) <;> rw [image_pair_eq, image_pair_eq] <;>
      [exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl])

private lemma oneStepHomotopic_id_midH₀ :
    OneStepHomotopic (DirHypergraph.Hom.id H₀) midH₀ := by
  refine ⟨true, DirHypergraph.Hom.ofMapVerts
    (fun p ↦ Fin.cases (DirHypergraph.Hom.id H₀).mapVerts (fun _ ↦ midH₀.mapVerts) p.2 p.1)
    (fun p hp ↦ ?_), by ext x; fin_cases x <;> rfl, by ext x; fin_cases x <;> rfl⟩
  rw [mem_boxProd_lineDirHypergraphOne_true_arrows_iff] at hp
  rcases hp with ⟨e, rfl | rfl | rfl | rfl, rfl⟩ | ⟨e, rfl | rfl | rfl | rfl, rfl⟩ | ⟨A, hA, rfl⟩
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inl rfl
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inl rfl)
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inr (Or.inr rfl))
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inl rfl)
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inl rfl
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inl rfl)
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inl rfl
  · rw [H₀_endpointSets] at hA; rcases hA with rfl | rfl | rfl <;>
      rw [image_pair_prod_singleton, image_pair_prod_singleton] <;>
      [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]

private lemma oneStepHomotopic_midH₀_incl_retr :
    OneStepHomotopic midH₀ (inclG₀H₀.comp retrH₀G₀) := by
  refine ⟨true, DirHypergraph.Hom.ofMapVerts
    (fun p ↦ Fin.cases midH₀.mapVerts (fun _ ↦ (inclG₀H₀.comp retrH₀G₀).mapVerts) p.2 p.1)
    (fun p hp ↦ ?_), by ext x; fin_cases x <;> rfl, by ext x; fin_cases x <;> rfl⟩
  rw [mem_boxProd_lineDirHypergraphOne_true_arrows_iff] at hp
  rcases hp with ⟨e, rfl | rfl | rfl | rfl, rfl⟩ | ⟨e, rfl | rfl | rfl | rfl, rfl⟩ | ⟨A, hA, rfl⟩
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inl rfl)
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inl rfl
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inl rfl)
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inl rfl
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inl rfl
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inl rfl)
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inl rfl
  · rw [image_pair_prod_singleton, image_pair_prod_singleton]; exact Or.inr (Or.inl rfl)
  · rw [H₀_endpointSets] at hA; rcases hA with rfl | rfl | rfl <;>
      rw [image_pair_prod_singleton, image_pair_prod_singleton] <;>
      [exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)]

/-- `G₀` and `H₀` are homotopy equivalent multi-vertex directed hypergraphs in $\mathcal{DH}$. -/
theorem homotopyEquiv_G₀_H₀ : HomotopyEquiv G₀ H₀ := by
  refine ⟨inclG₀H₀, retrH₀G₀,
    (oneStepHomotopic_id_midH₀.homotopic.trans oneStepHomotopic_midH₀_incl_retr.homotopic).symm,
    ?_⟩
  have hretr : retrH₀G₀.comp inclG₀H₀ = DirHypergraph.Hom.id G₀ := by ext x; fin_cases x <;> rfl
  exact hretr ▸ Homotopic.refl _

/-- `G₀` (4 vertices) and `H₀` (6 vertices) are not isomorphic in $\mathcal{DH}$, witnessing that
`HomotopyEquiv` strictly generalizes isomorphism on multi-vertex directed hypergraphs. -/
theorem isEmpty_iso_G₀_H₀ : IsEmpty (G₀.Iso H₀) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp at hcard

end Witnesses

end Papers.arxiv_2109_09842
