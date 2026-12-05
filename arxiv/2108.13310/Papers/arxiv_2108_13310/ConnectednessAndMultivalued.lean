module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Hyperspaces and Function Graphs
in Digital Topology", arXiv:2108.13310 (submitted 2021-08-30, updated 2023-02-06),
https://arxiv.org/abs/2108.13310. Original paper copyright (c) 2021 Laurence Boxer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.DigitalTopology.HyperspaceConnectivity
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic.NormNum

/-!
# Connectedness in Digital Hyperspaces and Multivalued Functions

Formalization of Sections 6 and 7 of Laurence Boxer, *Hyperspaces and Function Graphs in Digital
Topology* (`arXiv:2108.13310`, updated 2023-02-06, `main.tex`, lines 1049–1309):

1. **Connectedness in digital hyperspaces (`\label{connectSec}`)**: amalgamation of connected
   families in $K(X, \kappa')$ (`\label{amalgConn}`), separation of connected subsets supported in
   distinct components (`\label{disconnXimpliesdisconnKX}`), connectedness of $K(X, \kappa')$ for
   finite connected digital images (`\label{componentYieldsConnected}`), component correspondence
   between $(X, \kappa)$ and $K(X, \kappa')$ (`\label{DconnImpliesKDconn}`), equivalence between
   connectedness of $(X, \kappa)$ and $K(X, \kappa')$ (`\label{XconnIFFK(X)conn}`), digital paths
   from singletons inside $K(A, \kappa')$ (`\label{pathToSingleton}`), and disconnecting sets of
   $(X, \kappa)$ and $K(X, \kappa')$.
2. **Multivalued functions and hyperspaces (`\label{multivaluedSec}`)**: indexed unions
   `SimpleGraph.NonemptyFinset.biUnion`, induced hyperspace maps
   `SimpleGraph.multifunctionHyperspaceFun` ($F_*(A) = \bigcup_{x \in A} F(x)$), all four notions
   of multivalued continuity (`\label{strongContDef}`: strong continuity, weak continuity,
   connectivity preservation, and Escribano–Giraldo–Sastre rational $1/r$-subdivision continuity
   on $S(X, r) \subseteq \mathbb{Q}^n$), digital continuity of
   $F_* : (2^X, \kappa') \to (2^Y, \lambda')$ (`\label{strongContInduces}`), and the counterexample
   $F : ([0, 1]_{\mathbb{Z}}, c_1) \multimap ([0, 2]_{\mathbb{Z}}, c_1)$ with $F(0) = \{0\}$ and
   $F(1) = \{1, 2\}$.

## Main declarations

- **Connectedness and disconnecting sets**: `SimpleGraph.Disconnects`,
  `SimpleGraph.disconnects_iff_exists_not_reachable`, `SimpleGraph.Disconnects.connectedHyperspace`,
  `SimpleGraph.not_connected_connectedHyperspace_sdiff_of_not_connected_sdiff`,
  `SimpleGraph.digitalImage_preconnected_biUnion_of_preconnected_connectedHyperspace`,
  `SimpleGraph.digitalImage_connected_biUnion_of_connected_connectedHyperspace`,
  `SimpleGraph.digitalImage_ne_component_connectedHyperspace`,
  `SimpleGraph.digitalImage_ne_component_connectedHyperspace_induce`,
  `SimpleGraph.digitalImage_exists_walk_to_univ_of_finite`,
  `SimpleGraph.digitalImage_connected_connectedHyperspace_of_finite`,
  `SimpleGraph.digitalImage_connected_connectedHyperspace_induce_component`,
  `SimpleGraph.digitalImage_exists_component_connectedHyperspace_eq`,
  `SimpleGraph.digitalImage_connected_iff_connected_connectedHyperspace`,
  `SimpleGraph.digitalImage_exists_walk_singleton_to_subset`,
  `SimpleGraph.digitalImage_exists_path_singleton_to_subset`,
  `SimpleGraph.digitalImage_disconnects_connectedHyperspace`,
  `SimpleGraph.digitalImage_not_connected_connectedHyperspace_sdiff`.
- **Multivalued functions and rational subdivisions**: `SimpleGraph.NonemptyFinset.biUnion`,
  `SimpleGraph.multifunctionHyperspaceFun`, `SimpleGraph.IsStronglyContinuousMultifunction`,
  `SimpleGraph.isStronglyContinuousMultifunction_iff_hyperspaceGraph_adjOrEq`,
  `SimpleGraph.isStronglyContinuousMultifunction_iff_isDigitalContinuous`,
  `SimpleGraph.IsWeaklyContinuousMultifunction`,
  `SimpleGraph.IsConnectivityPreservingMultifunction`,
  `SimpleGraph.isConnectivityPreservingMultifunction_iff_preconnected`,
  `SimpleGraph.subdivisionCell`, `SimpleGraph.subdivisionCellPoint`,
  `SimpleGraph.subdivisionCellPoint_bijective`, `SimpleGraph.subdivisionSet`,
  `SimpleGraph.subdivisionCuAdj`, `SimpleGraph.subdivisionCuGraph`,
  `SimpleGraph.subdivisionCuGraph_adjOrEq_iff`, `SimpleGraph.IsGeneratedBySubdivision`,
  `SimpleGraph.IsEGSMultivaluedContinuous`, `SimpleGraph.DigitalImage.IsEGSMultivaluedContinuous`,
  `SimpleGraph.IsStronglyContinuousMultifunction.isDigitalContinuous_hyperspace`,
  `SimpleGraph.isDigitalContinuous_multifunctionHyperspace_iff`,
  `SimpleGraph.digitalImage_isDigitalContinuous_multifunctionHyperspace`,
  `SimpleGraph.intIntervalCounterexampleMultifunction`,
  `SimpleGraph.multifunction_counterexample_intInterval`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2108.13310`, updated 2023-02-06):
- Section 6 (`\label{connectSec}`, L1049–1220): Proposition 6.1 (`\label{amalgConn}`, L1053–1075),
  Proposition 6.2 (`\label{disconnXimpliesdisconnKX}`, L1077–1102), Proposition 6.3
  (`\label{componentYieldsConnected}`, L1104–1122), Proposition 6.4 (`\label{DconnImpliesKDconn}`,
  L1124–1135), Theorem 6.5 (`\label{XconnIFFK(X)conn}`, L1137–1151), Lemma 6.6
  (`\label{pathToSingleton}`, L1153–1178), and Theorem 6.7 on disconnecting sets (L1180–1219).
- Section 7 (`\label{multivaluedSec}`, L1221–1309): Definition 7.1 (`\label{strongContDef}`,
  L1227–1268), Theorem 7.2 (`\label{strongContInduces}`, L1272–1292), and Example 7.3
  (L1300–1308).

## Formalization notes

In the proof of Proposition 6.4 (`\label{DconnImpliesKDconn}`, L1131), the text cites
Proposition 6.3
(`\label{componentYieldsConnected}`, which assumes finiteness) to conclude that $K(D, \kappa')$ is
connected for an arbitrary component $D$ of $(X, \kappa)$; Proposition 6.4 and Theorem 6.5
(`\label{XconnIFFK(X)conn}`) nonetheless hold in full generality for possibly infinite digital
images
because every pair of finite connected subsets in $D$ lies inside a common finite connected induced
subgraph of $D$.
-/

public section

namespace Papers.arxiv_2108_13310

open SimpleGraph

/-! ### 1. Connectedness and Disconnecting Sets in Digital Hyperspaces -/

section DisconnectingSets
variable {V : Type*}

/-- A subset `Y : Set V` *disconnects* a simple graph `G` if `Yᶜ` fails to induce a preconnected
subgraph (equivalently, `Yᶜ` contains two vertices in distinct components of `G.induce Yᶜ`). -/
@[expose] def Disconnects (G : SimpleGraph V) (Y : Set V) : Prop :=
  ¬ (G.induce Yᶜ).Preconnected
/-- Definitional unfolding of `Disconnects`. -/
theorem disconnects_def (G : SimpleGraph V) (Y : Set V) :
    Disconnects G Y = ¬ (G.induce Yᶜ).Preconnected := rfl
/-- Logical characterization of `Disconnects`. -/
@[simp, grind =] theorem disconnects_iff {G : SimpleGraph V} {Y : Set V} :
    Disconnects G Y ↔ ¬ (G.induce Yᶜ).Preconnected := Iff.rfl

/-- A subset `Y` disconnects `G` if and only if there exist two vertices outside `Y` that are not
reachable from one another in `G.induce Yᶜ`. -/
theorem disconnects_iff_exists_not_reachable {G : SimpleGraph V} {Y : Set V} :
    Disconnects G Y ↔ ∃ (x₀ : V) (hx₀ : x₀ ∈ Yᶜ) (x₁ : V) (hx₁ : x₁ ∈ Yᶜ),
      ¬ (G.induce Yᶜ).Reachable ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ := by
  rw [disconnects_iff]; change ¬ (∀ u v : (Yᶜ : Set V), (G.induce Yᶜ).Reachable u v) ↔ _; push Not
  exact ⟨fun ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩, h⟩ ↦ ⟨x₀, hx₀, x₁, hx₁, h⟩,
    fun ⟨x₀, hx₀, x₁, hx₁, h⟩ ↦ ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩, h⟩⟩

/-- If `Y` disconnects `G`, then `{ B : G.connectedSubset | (B.1.toSet ∩ Y).Nonempty }` disconnects
the connected digital hyperspace `G.connectedHyperspace`. -/
theorem Disconnects.connectedHyperspace {G : SimpleGraph V} {Y : Set V} (hY : Disconnects G Y) :
    Disconnects G.connectedHyperspace { B : G.connectedSubset | (B.1.toSet ∩ Y).Nonempty } :=
  not_preconnected_connectedHyperspace_sdiff_of_not_preconnected_sdiff hY

/-- If `G.induce Yᶜ` is not connected (covering both `Yᶜ = ∅` and disconnected `Yᶜ`), then removing
`{ B : G.connectedSubset | (B.1.toSet ∩ Y).Nonempty }` leaves `G.connectedHyperspace`
not connected. -/
theorem not_connected_connectedHyperspace_sdiff_of_not_connected_sdiff {G : SimpleGraph V}
    {Y : Set V} (hY : ¬ (G.induce Yᶜ).Connected) :
    ¬ (G.connectedHyperspace.induce
        { B : G.connectedSubset | (B.1.toSet ∩ Y).Nonempty }ᶜ).Connected := by
  intro hconn; by_cases hne : Yᶜ.Nonempty
  · have hSubNe : Nonempty (Yᶜ : Set V) := hne.to_subtype
    exact not_preconnected_connectedHyperspace_sdiff_of_not_preconnected_sdiff
      (fun hpre ↦ hY ⟨hpre⟩) hconn.preconnected
  · obtain ⟨⟨B, hB⟩⟩ := hconn.nonempty; obtain ⟨x, hx⟩ := B.1.exists_mem
    exact hB ⟨x, NonemptyFinset.mem_toSet.mpr hx, by by_contra hxnotY; exact hne ⟨x, hxnotY⟩⟩
end DisconnectingSets

section DigitalImageConnectedness
variable {n : ℕ}

/-- If a family `W` of connected finite subsets of a digital image `X` induces a preconnected
subgraph of `X.adj.connectedHyperspace`, then `⋃ Y ∈ W, Y.1.toSet` induces a preconnected subgraph
of `X.adj`. -/
theorem digitalImage_preconnected_biUnion_of_preconnected_connectedHyperspace {X : DigitalImage n}
    {W : Set X.adj.connectedSubset} (hW : (X.adj.connectedHyperspace.induce W).Preconnected) :
    (X.adj.induce (⋃ Y ∈ W, Y.1.toSet)).Preconnected :=
  preconnected_biUnion_of_preconnected_connectedHyperspace hW
/-- If a nonempty family `W` of connected finite subsets of a digital image `X` induces a connected
subgraph of `X.adj.connectedHyperspace`, then `⋃ Y ∈ W, Y.1.toSet` induces a connected subgraph of
`X.adj`. -/
theorem digitalImage_connected_biUnion_of_connected_connectedHyperspace {X : DigitalImage n}
    {W : Set X.adj.connectedSubset} (hW : (X.adj.connectedHyperspace.induce W).Connected) :
    (X.adj.induce (⋃ Y ∈ W, Y.1.toSet)).Connected :=
  connected_biUnion_of_connected_connectedHyperspace hW

/-- Connected finite subsets `A₀, A₁` supported in distinct connected components `C₀ ≠ C₁` of a
digital image `X` belong to distinct connected components of `X.adj.connectedHyperspace`. -/
theorem digitalImage_ne_component_connectedHyperspace {X : DigitalImage n}
    {C₀ C₁ : X.adj.ConnectedComponent} (hC : C₀ ≠ C₁) {A₀ A₁ : X.adj.connectedSubset}
    (h₀ : A₀.1.toSet ⊆ C₀.supp) (h₁ : A₁.1.toSet ⊆ C₁.supp) :
    X.adj.connectedHyperspace.connectedComponentMk A₀ ≠
      X.adj.connectedHyperspace.connectedComponentMk A₁ := by
  rw [ne_eq, ConnectedComponent.eq]
  exact not_reachable_connectedHyperspace_of_ne_component hC h₀ h₁
/-- Members `A₀` of `(X.adj.induce C₀.supp).connectedSubset` and `A₁` of
`(X.adj.induce C₁.supp).connectedSubset` for distinct components `C₀ ≠ C₁` of a digital image `X`
embed into distinct connected components of `X.adj.connectedHyperspace`. -/
theorem digitalImage_ne_component_connectedHyperspace_induce {X : DigitalImage n}
    {C₀ C₁ : X.adj.ConnectedComponent} (hC : C₀ ≠ C₁)
    (A₀ : (X.adj.induce C₀.supp).connectedSubset) (A₁ : (X.adj.induce C₁.supp).connectedSubset) :
    X.adj.connectedHyperspace.connectedComponentMk
        (X.adj.connectedHyperspaceInduceIso C₀.supp A₀).1 ≠
      X.adj.connectedHyperspace.connectedComponentMk
        (X.adj.connectedHyperspaceInduceIso C₁.supp A₁).1 :=
  digitalImage_ne_component_connectedHyperspace hC
    (X.adj.connectedHyperspaceInduceIso C₀.supp A₀).2
    (X.adj.connectedHyperspaceInduceIso C₁.supp A₁).2

/-- In a finite connected digital image `X`, every `A : X.adj.connectedSubset` admits a walk in
`X.adj.connectedHyperspace` to `Finset.univ` of length `Fintype.card X.carrier - A.1.card`. -/
theorem digitalImage_exists_walk_to_univ_of_finite {X : DigitalImage n} [Fintype X.carrier]
    (hX : X.adj.Connected) (A : X.adj.connectedSubset) :
    ∃ w : X.adj.connectedHyperspace.Walk A
        ⟨⟨Finset.univ, Finset.univ_nonempty⟩, univ_mem_connectedSubset hX⟩,
      w.length = Fintype.card X.carrier - A.1.card :=
  exists_walk_to_univ_connectedHyperspace hX A
/-- If `X` is a finite connected digital image, then its connected digital hyperspace
`X.adj.connectedHyperspace` is connected. -/
theorem digitalImage_connected_connectedHyperspace_of_finite {X : DigitalImage n}
    (hfin : X.carrier.Finite) (hX : X.adj.Connected) : X.adj.connectedHyperspace.Connected :=
  @connected_connectedHyperspace_of_finite X.carrier hfin.to_subtype X.adj hX

/-- For every connected component `D` of a digital image `X`, the family of connected finite
subsets supported in `D.supp` induces a connected subgraph of `X.adj.connectedHyperspace`. -/
theorem digitalImage_connected_connectedHyperspace_induce_component {X : DigitalImage n}
    (D : X.adj.ConnectedComponent) :
    (X.adj.connectedHyperspace.induce
      { B : X.adj.connectedSubset | B.1.toSet ⊆ D.supp }).Connected :=
  connected_connectedHyperspace_induce_supp D
/-- For every connected component `D` of an arbitrary (possibly infinite) digital image `X`,
`{ B : X.adj.connectedSubset | B.1.toSet ⊆ D.supp }` is the support of a unique connected component
of `X.adj.connectedHyperspace`, and its induced subgraph is isomorphic to
`(X.adj.induce D.supp).connectedHyperspace`. -/
theorem digitalImage_exists_component_connectedHyperspace_eq {X : DigitalImage n}
    (D : X.adj.ConnectedComponent) :
    (∃! K : X.adj.connectedHyperspace.ConnectedComponent,
        K.supp = { B : X.adj.connectedSubset | B.1.toSet ⊆ D.supp }) ∧
      (X.adj.connectedHyperspace.induce
        { B : X.adj.connectedSubset | B.1.toSet ⊆ D.supp }).Connected ∧
      Nonempty ((X.adj.induce D.supp).connectedHyperspace ≃g
        X.adj.connectedHyperspace.induce { B : X.adj.connectedSubset | B.1.toSet ⊆ D.supp }) := by
  obtain ⟨x, hx⟩ := D.nonempty_supp
  let A₀ : X.adj.connectedSubset := ⟨{x}, singleton_mem_connectedSubset X.adj x⟩
  have hA₀ : A₀.1.toSet ⊆ D.supp := fun y hy ↦ by
    rw [NonemptyFinset.mem_toSet, NonemptyFinset.mem_singleton] at hy; exact hy ▸ hx
  have hsupp : (X.adj.connectedHyperspace.connectedComponentMk A₀).supp =
      { B : X.adj.connectedSubset | B.1.toSet ⊆ D.supp } :=
    connectedComponent_supp_connectedHyperspace hA₀
  exact ⟨⟨X.adj.connectedHyperspace.connectedComponentMk A₀, hsupp,
      fun K hK ↦ ConnectedComponent.supp_injective (hK.trans hsupp.symm)⟩,
    connected_connectedHyperspace_induce_supp D, ⟨X.adj.connectedHyperspaceInduceIso D.supp⟩⟩

/-- A digital image `X` is connected if and only if its connected digital hyperspace
`X.adj.connectedHyperspace` is connected. -/
theorem digitalImage_connected_iff_connected_connectedHyperspace (X : DigitalImage n) :
    X.adj.Connected ↔ X.adj.connectedHyperspace.Connected :=
  (connected_connectedHyperspace_iff X.adj).symm
/-- For every `A : X.adj.connectedSubset` and `y ∈ A.1`, there exists a walk of length
`A.1.card - 1` in `(X.adj.induce A.1.toSet).connectedHyperspace` from `{⟨y, hy⟩}` to
`((X.adj.connectedHyperspaceInduceIso A.1.toSet).symm ⟨A, Set.Subset.rfl⟩)`. -/
theorem digitalImage_exists_walk_singleton_to_subset {X : DigitalImage n}
    (A : X.adj.connectedSubset) {y : X.carrier} (hy : y ∈ A.1) :
    ∃ w : (X.adj.induce A.1.toSet).connectedHyperspace.Walk
        ⟨{⟨y, hy⟩}, singleton_mem_connectedSubset (X.adj.induce A.1.toSet) ⟨y, hy⟩⟩
        ((X.adj.connectedHyperspaceInduceIso A.1.toSet).symm ⟨A, Set.Subset.rfl⟩),
      w.length = A.1.card - 1 :=
  exists_walk_singleton_within_connectedHyperspace A hy
/-- For every `A : X.adj.connectedSubset` of a digital image `X`, there exists a singleton
`x₀ : (X.adj.induce A.1.toSet).connectedSubset` (`x₀.1.card = 1`) and a `DigitalPath` of step
length `A.1.card - 1` in `(X.adj.induce A.1.toSet).connectedHyperspace` from `x₀` to
`((X.adj.connectedHyperspaceInduceIso A.1.toSet).symm ⟨A, Set.Subset.rfl⟩)`. -/
theorem digitalImage_exists_path_singleton_to_subset (X : DigitalImage n)
    (A : X.adj.connectedSubset) :
    ∃ x₀ : (X.adj.induce A.1.toSet).connectedSubset, x₀.1.card = 1 ∧
      Nonempty (DigitalPath (X.adj.induce A.1.toSet).connectedHyperspace (A.1.card - 1) x₀
        ((X.adj.connectedHyperspaceInduceIso A.1.toSet).symm ⟨A, Set.Subset.rfl⟩)) := by
  obtain ⟨y, hy⟩ := A.1.exists_mem
  obtain ⟨w, hw⟩ := exists_walk_singleton_within_connectedHyperspace A hy
  exact ⟨⟨{⟨y, hy⟩}, singleton_mem_connectedSubset (X.adj.induce A.1.toSet) ⟨y, hy⟩⟩,
    NonemptyFinset.card_singleton ⟨y, hy⟩, ⟨hw ▸ w.toDigitalPath⟩⟩

/-- If `Y : Set X.carrier` disconnects a digital image `X`, then
`{ B : X.adj.connectedSubset | (B.1.toSet ∩ Y).Nonempty }` disconnects
`X.adj.connectedHyperspace`. -/
theorem digitalImage_disconnects_connectedHyperspace {X : DigitalImage n} {Y : Set X.carrier}
    (hY : Disconnects X.adj Y) :
    Disconnects X.adj.connectedHyperspace
      { B : X.adj.connectedSubset | (B.1.toSet ∩ Y).Nonempty } :=
  hY.connectedHyperspace

/-- If `X.adj.induce Yᶜ` is not connected for a digital image `X`, then removing
`{ B : X.adj.connectedSubset | (B.1.toSet ∩ Y).Nonempty }` leaves `X.adj.connectedHyperspace` not
connected. -/
theorem digitalImage_not_connected_connectedHyperspace_sdiff {X : DigitalImage n}
    {Y : Set X.carrier} (hY : ¬ (X.adj.induce Yᶜ).Connected) :
    ¬ (X.adj.connectedHyperspace.induce
        { B : X.adj.connectedSubset | (B.1.toSet ∩ Y).Nonempty }ᶜ).Connected :=
  not_connected_connectedHyperspace_sdiff_of_not_connected_sdiff hY
end DigitalImageConnectedness

/-! ### 2. Multivalued Functions, Rational Subdivisions, and Induced Hyperspace Maps -/

namespace NonemptyFinset
section BiUnion
variable {V W : Type*}

/-- Indexed union $\bigcup_{x \in A} F(x)$ of nonempty finite subsets `F x` over a
`NonemptyFinset V`. -/
@[expose] noncomputable def biUnion (A : SimpleGraph.NonemptyFinset V)
    (F : V → SimpleGraph.NonemptyFinset W) : SimpleGraph.NonemptyFinset W :=
  let _ := Classical.decEq W
  ⟨A.val.biUnion fun x ↦ (F x).val, Exists.elim A.nonempty fun x hx ↦
    Exists.elim (F x).nonempty fun y hy ↦ ⟨y, Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩⟩
/-- Definitional unfolding of `NonemptyFinset.biUnion`. -/
theorem biUnion_def (A : SimpleGraph.NonemptyFinset V) (F : V → SimpleGraph.NonemptyFinset W) :
    biUnion A F = (let _ := Classical.decEq W
      ⟨A.val.biUnion fun x ↦ (F x).val, Exists.elim A.nonempty fun x hx ↦
        Exists.elim (F x).nonempty fun y hy ↦ ⟨y, Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩⟩) := rfl
/-- Membership characterization for `NonemptyFinset.biUnion`. -/
@[simp, grind =] theorem mem_biUnion_iff {A : SimpleGraph.NonemptyFinset V}
    {F : V → SimpleGraph.NonemptyFinset W} {y : W} :
    y ∈ biUnion A F ↔ ∃ x ∈ A, y ∈ F x := by
  let _ := Classical.decEq W; exact Finset.mem_biUnion
/-- Indexed union over a singleton `{x}` evaluates to `F x`. -/
@[simp] theorem biUnion_singleton (x : V) (F : V → SimpleGraph.NonemptyFinset W) :
    biUnion ({x} : SimpleGraph.NonemptyFinset V) F = F x := by ext y; simp
/-- Underlying `Set` of `biUnion A F` is the indexed set union `⋃ x ∈ A.toSet, (F x).toSet`. -/
@[simp, grind =] theorem toSet_biUnion (A : SimpleGraph.NonemptyFinset V)
    (F : V → SimpleGraph.NonemptyFinset W) :
    (biUnion A F).toSet = ⋃ x ∈ A.toSet, (F x).toSet := by ext y; simp
/-- `NonemptyFinset.biUnion` distributes over binary union `∪`. -/
@[simp] theorem biUnion_union (A B : SimpleGraph.NonemptyFinset V)
    (F : V → SimpleGraph.NonemptyFinset W) :
    biUnion (A ∪ B) F = biUnion A F ∪ biUnion B F := by ext y; simp [or_and_right, exists_or]
end BiUnion
end NonemptyFinset

section Multifunctions

variable {V W : Type*}

/-- Induced hyperspace map $F_* : 2^X \to 2^Y$ of a multivalued function
`F : V → NonemptyFinset W`, sending each nonempty finite subset `A` to `NonemptyFinset.biUnion A
F`. -/
@[expose] noncomputable def multifunctionHyperspaceFun (F : V → SimpleGraph.NonemptyFinset W)
    (A : SimpleGraph.NonemptyFinset V) : SimpleGraph.NonemptyFinset W :=
  NonemptyFinset.biUnion A F
/-- Definitional unfolding of `multifunctionHyperspaceFun`. -/
theorem multifunctionHyperspaceFun_def (F : V → SimpleGraph.NonemptyFinset W) :
    multifunctionHyperspaceFun F = fun A ↦ NonemptyFinset.biUnion A F := rfl
/-- Pointwise evaluation of `multifunctionHyperspaceFun`. -/
@[simp, grind =] theorem multifunctionHyperspaceFun_apply (F : V → SimpleGraph.NonemptyFinset W)
    (A : SimpleGraph.NonemptyFinset V) :
    multifunctionHyperspaceFun F A = NonemptyFinset.biUnion A F := rfl
/-- On a singleton `{x}`, `multifunctionHyperspaceFun F` evaluates to `F x`. -/
theorem multifunctionHyperspaceFun_singleton (F : V → SimpleGraph.NonemptyFinset W) (x : V) :
    multifunctionHyperspaceFun F {x} = F x := by simp

/-- Strong continuity for a multivalued function `F : V → NonemptyFinset W` between simple graphs
`G` and `H`: whenever `G.Adj x y`, every vertex of `F x` is adjacent or equal in `H` to some vertex
of `F y` and every vertex of `F y` is adjacent or equal in `H` to some vertex of `F x`. -/
@[expose] def IsStronglyContinuousMultifunction (G : SimpleGraph V) (H : SimpleGraph W)
    (F : V → NonemptyFinset W) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y →
    (∀ a ∈ F x, ∃ b ∈ F y, H.AdjOrEq a b) ∧ (∀ b ∈ F y, ∃ a ∈ F x, H.AdjOrEq b a)
/-- Definitional unfolding of `SimpleGraph.IsStronglyContinuousMultifunction`. -/
theorem isStronglyContinuousMultifunction_def (G : SimpleGraph V) (H : SimpleGraph W)
    (F : V → NonemptyFinset W) :
    IsStronglyContinuousMultifunction G H F = (∀ ⦃x y : V⦄, G.Adj x y →
      (∀ a ∈ F x, ∃ b ∈ F y, H.AdjOrEq a b) ∧ (∀ b ∈ F y, ∃ a ∈ F x, H.AdjOrEq b a)) := rfl
/-- Logical characterization of `SimpleGraph.IsStronglyContinuousMultifunction`. -/
@[grind =] theorem isStronglyContinuousMultifunction_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {F : V → NonemptyFinset W} :
    IsStronglyContinuousMultifunction G H F ↔ ∀ ⦃x y : V⦄, G.Adj x y →
      (∀ a ∈ F x, ∃ b ∈ F y, H.AdjOrEq a b) ∧ (∀ b ∈ F y, ∃ a ∈ F x, H.AdjOrEq b a) := Iff.rfl

/-- A multivalued function `F` is strongly continuous from `G` to `H` if and only if adjacent
vertices in `G` map to `AdjOrEq`-related subsets in `H.hyperspaceGraph`. -/
theorem isStronglyContinuousMultifunction_iff_hyperspaceGraph_adjOrEq {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W} :
    IsStronglyContinuousMultifunction G H F ↔
      ∀ ⦃x y : V⦄, G.Adj x y → H.hyperspaceGraph.AdjOrEq (F x) (F y) := by
  simp only [isStronglyContinuousMultifunction_iff, hyperspaceGraph_adjOrEq_iff]
/-- A multivalued function `F` is strongly continuous from `G` to `H` if and only if `F` is
digitally continuous as a single-valued map from `G` into `H.hyperspaceGraph`. -/
theorem isStronglyContinuousMultifunction_iff_isDigitalContinuous {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W} :
    IsStronglyContinuousMultifunction G H F ↔ G.IsDigitalContinuous H.hyperspaceGraph F := by
  rw [isStronglyContinuousMultifunction_iff_hyperspaceGraph_adjOrEq,
    isDigitalContinuous_iff_adjOrEq]
/-- A strongly continuous multivalued function sends `G.AdjOrEq`-related vertices to
`H.hyperspaceGraph.AdjOrEq`-related subsets. -/
theorem IsStronglyContinuousMultifunction.adjOrEq_of_adjOrEq {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W}
    (hF : IsStronglyContinuousMultifunction G H F) {x y : V} (hxy : G.AdjOrEq x y) :
    H.hyperspaceGraph.AdjOrEq (F x) (F y) :=
  (isDigitalContinuous_iff_adjOrEq_of_adjOrEq.mp
    (isStronglyContinuousMultifunction_iff_isDigitalContinuous.mp hF)) hxy

/-- Weak continuity for a multivalued function `F : V → NonemptyFinset W` between simple graphs
`G` and `H`: whenever `G.Adj x y`, there exist `a ∈ F x` and `b ∈ F y` with `H.AdjOrEq a b`. -/
@[expose] def IsWeaklyContinuousMultifunction (G : SimpleGraph V) (H : SimpleGraph W)
    (F : V → NonemptyFinset W) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ F x, ∃ b ∈ F y, H.AdjOrEq a b
/-- Definitional unfolding of `SimpleGraph.IsWeaklyContinuousMultifunction`. -/
theorem isWeaklyContinuousMultifunction_def (G : SimpleGraph V) (H : SimpleGraph W)
    (F : V → NonemptyFinset W) :
    IsWeaklyContinuousMultifunction G H F =
      (∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ F x, ∃ b ∈ F y, H.AdjOrEq a b) := rfl
/-- Logical characterization of `SimpleGraph.IsWeaklyContinuousMultifunction`. -/
@[grind =] theorem isWeaklyContinuousMultifunction_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {F : V → NonemptyFinset W} :
    IsWeaklyContinuousMultifunction G H F ↔
      ∀ ⦃x y : V⦄, G.Adj x y → ∃ a ∈ F x, ∃ b ∈ F y, H.AdjOrEq a b := Iff.rfl
/-- Every strongly continuous multivalued function is weakly continuous. -/
theorem IsStronglyContinuousMultifunction.isWeaklyContinuousMultifunction {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W}
    (hF : IsStronglyContinuousMultifunction G H F) :
    IsWeaklyContinuousMultifunction G H F := fun x _ hxy ↦
  let ⟨a, ha⟩ := (F x).exists_mem; let ⟨b, hb, hab⟩ := (hF hxy).1 a ha; ⟨a, ha, b, hb, hab⟩

/-- A multivalued function `F : V → NonemptyFinset W` is *connectivity preserving* from `G` to `H`
if for every subset `A : Set V` whose induced subgraph `G.induce A` is connected, the image union
`⋃ x ∈ A, (F x).toSet` induces a connected subgraph of `H`. -/
@[expose] def IsConnectivityPreservingMultifunction (G : SimpleGraph V) (H : SimpleGraph W)
    (F : V → NonemptyFinset W) : Prop :=
  ∀ A : Set V, (G.induce A).Connected → (H.induce (⋃ x ∈ A, (F x).toSet)).Connected
/-- Definitional unfolding of `SimpleGraph.IsConnectivityPreservingMultifunction`. -/
theorem isConnectivityPreservingMultifunction_def (G : SimpleGraph V) (H : SimpleGraph W)
    (F : V → NonemptyFinset W) :
    IsConnectivityPreservingMultifunction G H F =
      (∀ A : Set V, (G.induce A).Connected → (H.induce (⋃ x ∈ A, (F x).toSet)).Connected) := rfl
/-- Logical characterization of `SimpleGraph.IsConnectivityPreservingMultifunction`. -/
@[grind =] theorem isConnectivityPreservingMultifunction_iff {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W} :
    IsConnectivityPreservingMultifunction G H F ↔
      ∀ A : Set V, (G.induce A).Connected → (H.induce (⋃ x ∈ A, (F x).toSet)).Connected := Iff.rfl
/-- Characterization of `SimpleGraph.IsConnectivityPreservingMultifunction` via `Preconnected` on
arbitrary (possibly empty) subsets `A : Set V`. -/
theorem isConnectivityPreservingMultifunction_iff_preconnected {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W} :
    IsConnectivityPreservingMultifunction G H F ↔
      ∀ A : Set V, (G.induce A).Preconnected → (H.induce (⋃ x ∈ A, (F x).toSet)).Preconnected := by
  refine ⟨fun hF A hA ↦ ?_, fun hF A hA ↦ ?_⟩
  · by_cases hne : A.Nonempty
    · have hSubNe : Nonempty A := hne.to_subtype; exact (hF A ⟨hA⟩).preconnected
    · rintro ⟨w, hw⟩; simp only [Set.mem_iUnion, exists_prop] at hw
      obtain ⟨x, hxA, _⟩ := hw; exact False.elim (hne ⟨x, hxA⟩)
  · obtain ⟨⟨x₀, hx₀⟩⟩ := hA.nonempty; obtain ⟨y₀, hy₀⟩ := (F x₀).exists_mem
    exact { preconnected := hF A hA.preconnected
            nonempty := ⟨⟨y₀, Set.mem_biUnion hx₀ (NonemptyFinset.mem_toSet.mpr hy₀)⟩⟩ }
/-- A connectivity-preserving multivalued function maps `G.connectedSubset` into
`H.connectedSubset` under `multifunctionHyperspaceFun`. -/
theorem IsConnectivityPreservingMultifunction.mem_connectedSubset {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W}
    (hF : IsConnectivityPreservingMultifunction G H F) {A : NonemptyFinset V}
    (hA : A ∈ G.connectedSubset) : multifunctionHyperspaceFun F A ∈ H.connectedSubset := by
  rw [mem_connectedSubset_iff, multifunctionHyperspaceFun_apply, NonemptyFinset.toSet_biUnion]
  exact hF A.toSet (mem_connectedSubset_iff.mp hA)
end Multifunctions

section SubdivisionContinuity

/-- The rational $1/r$-subdivision cell $S(\{x\}, r) \subseteq \mathbb{Q}^n$ over an integer lattice
point `x : Fin n → ℤ`: all points `y : Fin n → ℚ` of the form $y_i = x_i + k_i / r$ with integers
$0 \le k_i < r$. -/
@[expose] def subdivisionCell (n r : ℕ) (x : Fin n → ℤ) : Set (Fin n → ℚ) :=
  { y | ∀ i : Fin n, ∃ k : ℕ, k < r ∧ y i = (x i : ℚ) + (k : ℚ) / (r : ℚ) }
/-- Definitional unfolding of `SimpleGraph.subdivisionCell`. -/
theorem subdivisionCell_def (n r : ℕ) (x : Fin n → ℤ) :
    subdivisionCell n r x =
      { y | ∀ i : Fin n, ∃ k : ℕ, k < r ∧ y i = (x i : ℚ) + (k : ℚ) / (r : ℚ) } := rfl
/-- Membership characterization for `SimpleGraph.subdivisionCell`. -/
@[simp, grind =] theorem mem_subdivisionCell_iff {n r : ℕ} {x : Fin n → ℤ} {y : Fin n → ℚ} :
    y ∈ subdivisionCell n r x ↔
      ∀ i : Fin n, ∃ k : ℕ, k < r ∧ y i = (x i : ℚ) + (k : ℚ) / (r : ℚ) := Iff.rfl

/-- Explicit rational point $y_i = x_i + k_i / r$ in `subdivisionCell n r x` indexed by
`k : Fin n → Fin r`. -/
@[expose] def subdivisionCellPoint (n r : ℕ) (x : Fin n → ℤ) (k : Fin n → Fin r) (i : Fin n) : ℚ :=
  (x i : ℚ) + ((k i).1 : ℚ) / (r : ℚ)
/-- Definitional unfolding of `SimpleGraph.subdivisionCellPoint`. -/
theorem subdivisionCellPoint_def (n r : ℕ) (x : Fin n → ℤ) (k : Fin n → Fin r) (i : Fin n) :
    subdivisionCellPoint n r x k i = (x i : ℚ) + ((k i).1 : ℚ) / (r : ℚ) := rfl
/-- Every `subdivisionCellPoint n r x k` belongs to `subdivisionCell n r x`. -/
theorem subdivisionCellPoint_mem (n r : ℕ) (x : Fin n → ℤ) (k : Fin n → Fin r) :
    subdivisionCellPoint n r x k ∈ subdivisionCell n r x :=
  fun i ↦ ⟨(k i).1, (k i).isLt, rfl⟩
/-- The coordinate map `k ↦ ⟨subdivisionCellPoint n r x k, ...⟩` is a bijection from
`Fin n → Fin r` onto `subdivisionCell n r x`. -/
theorem subdivisionCellPoint_bijective (n r : ℕ) (x : Fin n → ℤ) :
    Function.Bijective (fun k : Fin n → Fin r ↦
      (⟨subdivisionCellPoint n r x k, subdivisionCellPoint_mem n r x k⟩ :
        subdivisionCell n r x)) := by
  refine ⟨fun k₁ k₂ h ↦ funext fun i ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (k₁ i).isLt).ne'
    have hi : (x i : ℚ) + ((k₁ i).1 : ℚ) / (r : ℚ) = (x i : ℚ) + ((k₂ i).1 : ℚ) / (r : ℚ) :=
      congrFun (congrArg Subtype.val h) i
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hr).mp (add_left_cancel hi)))
  · exact ⟨fun i ↦ ⟨Classical.choose (hy i), (Classical.choose_spec (hy i)).1⟩,
      Subtype.ext (funext fun i ↦ (Classical.choose_spec (hy i)).2.symm)⟩
/-- Whenever `0 < r`, every subdivision cell `subdivisionCell n r x` is nonempty. -/
theorem subdivisionCell_nonempty {n r : ℕ} (hr : 0 < r) (x : Fin n → ℤ) :
    (subdivisionCell n r x).Nonempty :=
  ⟨subdivisionCellPoint n r x (fun _ ↦ ⟨0, hr⟩),
    subdivisionCellPoint_mem n r x (fun _ ↦ ⟨0, hr⟩)⟩
/-- Every subdivision cell `subdivisionCell n r x` is finite. -/
theorem subdivisionCell_finite (n r : ℕ) (x : Fin n → ℤ) : (subdivisionCell n r x).Finite := by
  have hsub : Finite (subdivisionCell n r x) :=
    Finite.of_surjective _ (subdivisionCellPoint_bijective n r x).surjective
  exact Set.toFinite (subdivisionCell n r x)
/-- At scale `r = 1`, `subdivisionCell n 1 x` is the singleton `{fun i ↦ (x i : ℚ)}`. -/
@[simp] theorem subdivisionCell_one (n : ℕ) (x : Fin n → ℤ) :
    subdivisionCell n 1 x = {fun i ↦ (x i : ℚ)} := by
  ext y; simp only [mem_subdivisionCell_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ funext fun i ↦ ?_, fun h i ↦ h ▸ ⟨0, Nat.one_pos, by simp⟩⟩
  obtain ⟨k, hk, hyi⟩ := hy i; obtain rfl : k = 0 := by omega
  simpa using hyi

/-- The rational $1/r$-subdivision set
$S(X, r) = \bigcup_{x \in X} S(\{x\}, r) \subseteq \mathbb{Q}^n$ of `X : Set (Fin n → ℤ)`. -/
@[expose] def subdivisionSet (n r : ℕ) (X : Set (Fin n → ℤ)) : Set (Fin n → ℚ) :=
  ⋃ x ∈ X, subdivisionCell n r x
/-- Definitional unfolding of `SimpleGraph.subdivisionSet`. -/
theorem subdivisionSet_def (n r : ℕ) (X : Set (Fin n → ℤ)) :
    subdivisionSet n r X = ⋃ x ∈ X, subdivisionCell n r x := rfl
/-- Membership characterization for `SimpleGraph.subdivisionSet`. -/
@[simp, grind =] theorem mem_subdivisionSet_iff {n r : ℕ} {X : Set (Fin n → ℤ)} {y : Fin n → ℚ} :
    y ∈ subdivisionSet n r X ↔ ∃ x ∈ X, y ∈ subdivisionCell n r x := by simp [subdivisionSet]
/-- Every cell `subdivisionCell n r x` for `x ∈ X` is contained in `subdivisionSet n r X`. -/
theorem subdivisionCell_subset_subdivisionSet {n r : ℕ} {X : Set (Fin n → ℤ)}
    {x : Fin n → ℤ} (hx : x ∈ X) : subdivisionCell n r x ⊆ subdivisionSet n r X :=
  fun _ hy ↦ mem_subdivisionSet_iff.mpr ⟨x, hx, hy⟩

/-- Inherited $c_u$-adjacency at scale $1/r$ on $\mathbb{Q}^n$ (`Fin n → ℚ`): two distinct points
`y` and `a` are adjacent if at most `u` coordinates satisfy `|y i - a i| = 1 / r` and all remaining
coordinates are equal. -/
@[expose] def subdivisionCuAdj (n u r : ℕ) (y a : Fin n → ℚ) : Prop :=
  y ≠ a ∧ (Finset.univ.filter fun i : Fin n ↦ |y i - a i| = 1 / (r : ℚ)).card ≤ u ∧
    ∀ j : Fin n, |y j - a j| ≠ 1 / (r : ℚ) → y j = a j
/-- Definitional unfolding of `SimpleGraph.subdivisionCuAdj`. -/
theorem subdivisionCuAdj_def (n u r : ℕ) (y a : Fin n → ℚ) :
    subdivisionCuAdj n u r y a =
      (y ≠ a ∧ (Finset.univ.filter fun i : Fin n ↦ |y i - a i| = 1 / (r : ℚ)).card ≤ u ∧
        ∀ j : Fin n, |y j - a j| ≠ 1 / (r : ℚ) → y j = a j) := rfl
/-- Logical characterization of `SimpleGraph.subdivisionCuAdj`. -/
@[simp, grind =] theorem subdivisionCuAdj_iff {n u r : ℕ} {y a : Fin n → ℚ} :
    subdivisionCuAdj n u r y a ↔
      y ≠ a ∧ (Finset.univ.filter fun i : Fin n ↦ |y i - a i| = 1 / (r : ℚ)).card ≤ u ∧
        ∀ j : Fin n, |y j - a j| ≠ 1 / (r : ℚ) → y j = a j := Iff.rfl
/-- Symmetry of `SimpleGraph.subdivisionCuAdj`. -/
theorem subdivisionCuAdj_symm {n u r : ℕ} {y a : Fin n → ℚ}
    (h : subdivisionCuAdj n u r y a) : subdivisionCuAdj n u r a y := by
  refine ⟨h.1.symm, ?_, fun j hj ↦ ?_⟩
  · have hfilt : (Finset.univ.filter fun i : Fin n ↦ |a i - y i| = 1 / (r : ℚ)) =
        Finset.univ.filter fun i : Fin n ↦ |y i - a i| = 1 / (r : ℚ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_sub_comm]
    rw [hfilt]; exact h.2.1
  · rw [abs_sub_comm] at hj; exact (h.2.2 j hj).symm
/-- Irreflexivity of `SimpleGraph.subdivisionCuAdj`. -/
theorem subdivisionCuAdj_irrefl (n u r : ℕ) (y : Fin n → ℚ) :
    ¬ subdivisionCuAdj n u r y y := fun h ↦ h.1 rfl

/-- The scale-$1/r$ rational $c_u$-adjacency simple graph on `Fin n → ℚ`. -/
@[expose] def subdivisionCuGraph (n u r : ℕ) : SimpleGraph (Fin n → ℚ) where
  Adj := subdivisionCuAdj n u r
  symm.symm _ _ h := subdivisionCuAdj_symm h
  loopless.irrefl y h := subdivisionCuAdj_irrefl n u r y h
/-- Definitional unfolding of `SimpleGraph.subdivisionCuGraph`. -/
theorem subdivisionCuGraph_def (n u r : ℕ) :
    subdivisionCuGraph n u r =
      { Adj := subdivisionCuAdj n u r
        symm.symm := fun _ _ h ↦ subdivisionCuAdj_symm h
        loopless.irrefl := fun y h ↦ subdivisionCuAdj_irrefl n u r y h } := rfl
/-- Adjacency in `SimpleGraph.subdivisionCuGraph` is `SimpleGraph.subdivisionCuAdj`. -/
@[simp, grind =] theorem subdivisionCuGraph_adj {n u r : ℕ} {y a : Fin n → ℚ} :
    (subdivisionCuGraph n u r).Adj y a ↔ subdivisionCuAdj n u r y a := Iff.rfl
/-- For `0 < r`, reflexive adjacency `AdjOrEq` in `subdivisionCuGraph n u r` holds if and only if
at most `u` coordinates satisfy `|y i - a i| = 1 / r` and all remaining coordinates are equal. -/
theorem subdivisionCuGraph_adjOrEq_iff {n u r : ℕ} (hr : 0 < r) {y a : Fin n → ℚ} :
    (subdivisionCuGraph n u r).AdjOrEq y a ↔
      (Finset.univ.filter fun i : Fin n ↦ |y i - a i| = 1 / (r : ℚ)).card ≤ u ∧
        ∀ j : Fin n, |y j - a j| ≠ 1 / (r : ℚ) → y j = a j := by
  rw [adjOrEq_iff, subdivisionCuGraph_adj, subdivisionCuAdj_iff]
  refine ⟨?_, fun ⟨hcard, hall⟩ ↦ if hya : y = a then Or.inr hya else Or.inl ⟨hya, hcard, hall⟩⟩
  rintro (⟨_, hcard, hall⟩ | rfl)
  · exact ⟨hcard, hall⟩
  · have hempty : (Finset.univ.filter fun i : Fin n ↦ |y i - y i| = 1 / (r : ℚ)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      have hpos : (0 : ℚ) < 1 / (r : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr hr)
      have hmem := (Finset.mem_filter.mp hi).2
      rw [sub_self, abs_zero] at hmem; exact hpos.ne hmem
    rw [hempty]; exact ⟨by simp, fun _ _ ↦ rfl⟩

/-- A multivalued function `F : X → NonemptyFinset W` is *generated* by a map
`f : subdivisionSet n r X → W` if for every `x : X`, `(F x).toSet` equals the image of
`subdivisionCell n r x.1` under `f`. -/
@[expose] def IsGeneratedBySubdivision {n : ℕ} (X : Set (Fin n → ℤ)) {W : Type*} (r : ℕ)
    (f : subdivisionSet n r X → W) (F : X → NonemptyFinset W) : Prop :=
  ∀ x : X,
    (F x).toSet = { w : W | ∃ y : subdivisionSet n r X, y.1 ∈ subdivisionCell n r x.1 ∧ f y = w }
/-- Definitional unfolding of `SimpleGraph.IsGeneratedBySubdivision`. -/
theorem isGeneratedBySubdivision_def {n : ℕ} (X : Set (Fin n → ℤ)) {W : Type*} (r : ℕ)
    (f : subdivisionSet n r X → W) (F : X → NonemptyFinset W) :
    IsGeneratedBySubdivision X r f F =
      (∀ x : X, (F x).toSet =
        { w : W | ∃ y : subdivisionSet n r X, y.1 ∈ subdivisionCell n r x.1 ∧ f y = w }) := rfl
/-- Logical characterization of `SimpleGraph.IsGeneratedBySubdivision`. -/
@[grind =] theorem isGeneratedBySubdivision_iff {n : ℕ} {X : Set (Fin n → ℤ)} {W : Type*}
    {r : ℕ} {f : subdivisionSet n r X → W} {F : X → NonemptyFinset W} :
    IsGeneratedBySubdivision X r f F ↔
      ∀ x : X, (F x).toSet =
        { w : W | ∃ y : subdivisionSet n r X, y.1 ∈ subdivisionCell n r x.1 ∧ f y = w } := Iff.rfl

/-- Escribano–Giraldo–Sastre $c_u$-continuity for a multivalued function
`F : X → NonemptyFinset W` on a lattice subset `X : Set (Fin n → ℤ)`: `1 ≤ u ≤ n` and there exist
a positive integer `r` and a digitally continuous map `f : subdivisionSet n r X → W` from the
induced scale-$1/r$ $c_u$-graph into `H` that generates `F`. -/
@[expose] def IsEGSMultivaluedContinuous {n : ℕ} (u : ℕ) (X : Set (Fin n → ℤ)) {W : Type*}
    (H : SimpleGraph W) (F : X → NonemptyFinset W) : Prop :=
  1 ≤ u ∧ u ≤ n ∧ ∃ r : ℕ, 0 < r ∧ ∃ f : subdivisionSet n r X → W,
    ((subdivisionCuGraph n u r).induce (subdivisionSet n r X)).IsDigitalContinuous H f ∧
      IsGeneratedBySubdivision X r f F
/-- Definitional unfolding of `SimpleGraph.IsEGSMultivaluedContinuous`. -/
theorem isEGSMultivaluedContinuous_def {n : ℕ} (u : ℕ) (X : Set (Fin n → ℤ)) {W : Type*}
    (H : SimpleGraph W) (F : X → NonemptyFinset W) :
    IsEGSMultivaluedContinuous u X H F =
      (1 ≤ u ∧ u ≤ n ∧ ∃ r : ℕ, 0 < r ∧ ∃ f : subdivisionSet n r X → W,
        ((subdivisionCuGraph n u r).induce (subdivisionSet n r X)).IsDigitalContinuous H f ∧
          IsGeneratedBySubdivision X r f F) := rfl
/-- Logical characterization of `SimpleGraph.IsEGSMultivaluedContinuous`. -/
@[grind =] theorem isEGSMultivaluedContinuous_iff {n : ℕ} {u : ℕ} {X : Set (Fin n → ℤ)}
    {W : Type*} {H : SimpleGraph W} {F : X → NonemptyFinset W} :
    IsEGSMultivaluedContinuous u X H F ↔
      1 ≤ u ∧ u ≤ n ∧ ∃ r : ℕ, 0 < r ∧ ∃ f : subdivisionSet n r X → W,
        ((subdivisionCuGraph n u r).induce (subdivisionSet n r X)).IsDigitalContinuous H f ∧
          IsGeneratedBySubdivision X r f F := Iff.rfl
/-- Escribano–Giraldo–Sastre continuity for a multivalued function between digital images
`F : X.carrier → NonemptyFinset Y.carrier`: `X.adj` is induced by `cuAdjGraph n u` for some
`1 ≤ u ≤ n` and `F` satisfies `IsEGSMultivaluedContinuous u X.carrier Y.adj F`. -/
@[expose] def DigitalImage.IsEGSMultivaluedContinuous {n m : ℕ} (X : DigitalImage n)
    (Y : DigitalImage m) (F : X.carrier → SimpleGraph.NonemptyFinset Y.carrier) : Prop :=
  ∃ u : ℕ, X.adj = (Combinatorics.Grid.cuAdjGraph n u).induce X.carrier ∧
    Papers.arxiv_2108_13310.IsEGSMultivaluedContinuous u X.carrier Y.adj F
/-- Definitional unfolding of `DigitalImage.IsEGSMultivaluedContinuous`. -/
theorem DigitalImage.isEGSMultivaluedContinuous_def {n m : ℕ} (X : DigitalImage n)
    (Y : DigitalImage m) (F : X.carrier → SimpleGraph.NonemptyFinset Y.carrier) :
    DigitalImage.IsEGSMultivaluedContinuous X Y F =
      (∃ u : ℕ, X.adj = (Combinatorics.Grid.cuAdjGraph n u).induce X.carrier ∧
        Papers.arxiv_2108_13310.IsEGSMultivaluedContinuous u X.carrier Y.adj F) := rfl
/-- Logical characterization of `DigitalImage.IsEGSMultivaluedContinuous`. -/
@[grind =] theorem DigitalImage.isEGSMultivaluedContinuous_iff {n m : ℕ} {X : DigitalImage n}
    {Y : DigitalImage m} {F : X.carrier → SimpleGraph.NonemptyFinset Y.carrier} :
    DigitalImage.IsEGSMultivaluedContinuous X Y F ↔
      ∃ u : ℕ, X.adj = (Combinatorics.Grid.cuAdjGraph n u).induce X.carrier ∧
        Papers.arxiv_2108_13310.IsEGSMultivaluedContinuous u X.carrier Y.adj F := Iff.rfl
end SubdivisionContinuity

/-! ### 3. Induced Hyperspace Continuity and Counterexample -/

section InducedHyperspaceAndCounterexample

/-- If `F : V → NonemptyFinset W` is a strongly continuous multivalued function from `G` to `H`,
then the induced hyperspace map `multifunctionHyperspaceFun F` is digitally continuous from
`G.hyperspaceGraph` to `H.hyperspaceGraph`. -/
theorem IsStronglyContinuousMultifunction.isDigitalContinuous_hyperspace {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {F : V → NonemptyFinset W}
    (hF : IsStronglyContinuousMultifunction G H F) :
    G.hyperspaceGraph.IsDigitalContinuous H.hyperspaceGraph (multifunctionHyperspaceFun F) := by
  rw [isDigitalContinuous_iff_adjOrEq]; intro A₀ A₁ hA
  obtain ⟨_, h01, h10⟩ := hyperspaceAdj_iff.mp (hyperspaceGraph_adj.mp hA)
  rw [hyperspaceGraph_adjOrEq_iff]; refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨x, hx, hpx⟩ := NonemptyFinset.mem_biUnion_iff.mp hp; obtain ⟨y, hy, hxy⟩ := h01 x hx
    obtain ⟨q, hqy, hpq⟩ := (hyperspaceGraph_adjOrEq_iff.mp (hF.adjOrEq_of_adjOrEq hxy)).1 p hpx
    exact ⟨q, NonemptyFinset.mem_biUnion_iff.mpr ⟨y, hy, hqy⟩, hpq⟩
  · obtain ⟨u, hu, hru⟩ := NonemptyFinset.mem_biUnion_iff.mp hr; obtain ⟨v, hv, huv⟩ := h10 u hu
    obtain ⟨s, hsv, hrs⟩ := (hyperspaceGraph_adjOrEq_iff.mp (hF.adjOrEq_of_adjOrEq huv)).1 r hru
    exact ⟨s, NonemptyFinset.mem_biUnion_iff.mpr ⟨v, hv, hsv⟩, hrs⟩
/-- The induced hyperspace map `multifunctionHyperspaceFun F` is digitally continuous between full
digital hyperspaces if and only if `F` is a strongly continuous multivalued function. -/
theorem isDigitalContinuous_multifunctionHyperspace_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {F : V → NonemptyFinset W} :
    G.hyperspaceGraph.IsDigitalContinuous H.hyperspaceGraph (multifunctionHyperspaceFun F) ↔
      IsStronglyContinuousMultifunction G H F := by
  refine ⟨fun hcont ↦ ?_, IsStronglyContinuousMultifunction.isDigitalContinuous_hyperspace⟩
  rw [isStronglyContinuousMultifunction_iff_hyperspaceGraph_adjOrEq]
  exact fun _ _ hxy ↦ by simpa using hcont.adjOrEq (hyperspaceGraph_singleton_adj_iff.mpr hxy)
/-- For any strongly continuous multivalued function `F : X.carrier → NonemptyFinset Y.carrier`
between digital images `X` and `Y`, the induced map `multifunctionHyperspaceFun F` is digitally
continuous from `X.adj.hyperspaceGraph` to `Y.adj.hyperspaceGraph`. -/
theorem digitalImage_isDigitalContinuous_multifunctionHyperspace {n m : ℕ}
    {X : DigitalImage n} {Y : DigitalImage m} {F : X.carrier → NonemptyFinset Y.carrier}
    (hF : IsStronglyContinuousMultifunction X.adj Y.adj F) :
    X.adj.hyperspaceGraph.IsDigitalContinuous Y.adj.hyperspaceGraph
      (multifunctionHyperspaceFun F) :=
  hF.isDigitalContinuous_hyperspace

/-- Multivalued counterexample $F : ([0, 1]_{\mathbb{Z}}, c_1) \multimap ([0, 2]_{\mathbb{Z}}, c_1)$
defined by $F(0) = \{0\}$ and $F(1) = \{1, 2\}$. -/
@[expose] noncomputable def intIntervalCounterexampleMultifunction
    (x : (intIntervalDigitalImage 0 1 (by decide)).carrier) :
    NonemptyFinset (intIntervalDigitalImage 0 2 (by decide)).carrier :=
  if x.1 0 = 0 then {⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, by decide⟩⟩}
  else {⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩,
        ⟨fun _ ↦ 2, Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, le_rfl⟩⟩}

private def pt0_01 : (intIntervalDigitalImage 0 1 (by decide)).carrier :=
  ⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, by decide⟩⟩
private def pt1_01 : (intIntervalDigitalImage 0 1 (by decide)).carrier :=
  ⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, le_rfl⟩⟩
private def pt0_02 : (intIntervalDigitalImage 0 2 (by decide)).carrier :=
  ⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, by decide⟩⟩
private def pt1_02 : (intIntervalDigitalImage 0 2 (by decide)).carrier :=
  ⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩
private def pt2_02 : (intIntervalDigitalImage 0 2 (by decide)).carrier :=
  ⟨fun _ ↦ 2, Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, le_rfl⟩⟩
private lemma mem_01_cases (x : (intIntervalDigitalImage 0 1 (by decide)).carrier) :
    x = pt0_01 ∨ x = pt1_01 := by
  obtain ⟨h0, h1⟩ := Combinatorics.Grid.mem_intInterval.mp x.2
  have hx : x.1 0 = 0 ∨ x.1 0 = 1 := by omega
  rcases hx with hx0 | hx1
  · exact Or.inl (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx0))
  · exact Or.inr (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hx1))
private lemma intInterval_adj_of_abs_sub_eq_one {a b : ℤ} {hab : a ≤ b}
    {u v : (intIntervalDigitalImage a b hab).carrier} (h : |u.1 0 - v.1 0| = 1) :
    (intIntervalDigitalImage a b hab).adj.Adj u v := by
  change (Combinatorics.Grid.cuAdjGraph 1 1).Adj u.1 v.1
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  refine ⟨fun hEq ↦ by rw [hEq] at h; simp at h,
    (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩
  rw [Fin.eq_zero j] at hj; exact absurd h hj
private lemma adj_pt0_pt1_02 : (intIntervalDigitalImage 0 2 (by decide)).adj.Adj pt0_02 pt1_02 :=
  intInterval_adj_of_abs_sub_eq_one (by simp [pt0_02, pt1_02])
private lemma adj_pt1_pt2_02 : (intIntervalDigitalImage 0 2 (by decide)).adj.Adj pt1_02 pt2_02 :=
  intInterval_adj_of_abs_sub_eq_one (by simp [pt1_02, pt2_02])
private lemma subdivisionSet_01_two_cases
    (y : subdivisionSet 1 2 (intIntervalDigitalImage 0 1 (by decide)).carrier) :
    y.1 0 = 0 ∨ y.1 0 = 1 / 2 ∨ y.1 0 = 1 ∨ y.1 0 = 3 / 2 := by
  obtain ⟨x, hx, hy⟩ := mem_subdivisionSet_iff.mp y.2
  obtain ⟨h0, h1⟩ := Combinatorics.Grid.mem_intInterval.mp hx
  obtain ⟨k, hk, hy0⟩ := mem_subdivisionCell_iff.mp hy 0
  have hx_cases : x 0 = 0 ∨ x 0 = 1 := by omega
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hx_cases with hx0 | hx1 <;> rcases hk_cases with rfl | rfl <;>
    rw [hy0] <;> [(rw [hx0]; norm_num); (rw [hx0]; norm_num);
      (rw [hx1]; norm_num); (rw [hx1]; norm_num)]

private lemma counterexample_egs :
    IsEGSMultivaluedContinuous 1 (intIntervalDigitalImage 0 1 (by decide)).carrier
      (intIntervalDigitalImage 0 2 (by decide)).adj intIntervalCounterexampleMultifunction := by
  let X := intIntervalDigitalImage 0 1 (by decide); let Y := intIntervalDigitalImage 0 2 (by decide)
  have hFp0 : intIntervalCounterexampleMultifunction pt0_01 = {pt0_02} := rfl
  have hFp1 : intIntervalCounterexampleMultifunction pt1_01 = {pt1_02, pt2_02} := rfl
  refine ⟨le_rfl, le_rfl, 2, by decide, ?_⟩
  let f : subdivisionSet 1 2 X.carrier → Y.carrier := fun y ↦
    if y.1 0 < 1 then pt0_02 else if y.1 0 = 1 then pt1_02 else pt2_02
  refine ⟨f, isDigitalContinuous_iff_adjOrEq.mpr fun y a hya ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hne, _, hall⟩ := subdivisionCuAdj_iff.mp hya
    have hne0 : y.1 0 ≠ a.1 0 := fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
    have hdiff : |y.1 0 - a.1 0| = 1 / (2 : ℚ) := by_contra fun hn ↦ hne0 (hall 0 hn)
    rcases subdivisionSet_01_two_cases y with hy | hy | hy | hy <;>
      rcases subdivisionSet_01_two_cases a with ha | ha | ha | ha <;>
      (rw [hy, ha] at hdiff; norm_num at hdiff) <;> dsimp only [f] <;> rw [hy, ha] <;> norm_num
    exacts [adjOrEq_iff.mpr (Or.inl adj_pt0_pt1_02), adjOrEq_iff.mpr (Or.inl adj_pt0_pt1_02.symm),
      adjOrEq_iff.mpr (Or.inl adj_pt1_pt2_02), adjOrEq_iff.mpr (Or.inl adj_pt1_pt2_02.symm)]
  · have mkSub (q : ℚ) {x : X.carrier} {k : ℕ} (hk : k < 2)
        (hq : q = (x.1 0 : ℚ) + (k : ℚ) / 2) : (fun _ : Fin 1 ↦ q) ∈ subdivisionCell 1 2 x.1 :=
      fun i ↦ by rw [Fin.eq_zero i]; exact ⟨k, hk, hq⟩
    rcases mem_01_cases x with rfl | rfl
    · rw [hFp0, NonemptyFinset.toSet_singleton]; ext w
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun ⟨y, hy, hfy⟩ ↦ ?_⟩
      · subst h; have h0 := mkSub 0 (x := pt0_01) (k := 0) (by decide) (by simp [pt0_01])
        exact ⟨⟨_, subdivisionCell_subset_subdivisionSet pt0_01.2 h0⟩, h0, by dsimp [f]⟩
      · subst hfy; obtain ⟨k, hk, hy0⟩ := mem_subdivisionCell_iff.mp hy 0
        have hk_cases : k = 0 ∨ k = 1 := by omega
        dsimp only [f]; rcases hk_cases with rfl | rfl
        · simp [hy0, pt0_01]
        · norm_num [hy0, pt0_01]
    · rw [hFp1]; ext w
      simp only [NonemptyFinset.toSet_insert, NonemptyFinset.toSet_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨?_, fun ⟨y, hy, hfy⟩ ↦ ?_⟩
      · rintro (rfl | rfl)
        · have h1 := mkSub 1 (x := pt1_01) (k := 0) (by decide) (by simp [pt1_01])
          exact ⟨⟨_, subdivisionCell_subset_subdivisionSet pt1_01.2 h1⟩, h1, by dsimp [f]⟩
        · have h32 := mkSub (3 / 2) (x := pt1_01) (k := 1) (by decide) (by norm_num [pt1_01])
          exact ⟨⟨_, subdivisionCell_subset_subdivisionSet pt1_01.2 h32⟩, h32,
            by dsimp [f]; norm_num⟩
      · subst hfy; obtain ⟨k, hk, hy0⟩ := mem_subdivisionCell_iff.mp hy 0
        have hk_cases : k = 0 ∨ k = 1 := by omega
        dsimp only [f]; rcases hk_cases with rfl | rfl
        · simp [hy0, pt1_01]
        · norm_num [hy0, pt1_01]
private lemma counterexample_conn_preserving :
    IsConnectivityPreservingMultifunction (intIntervalDigitalImage 0 1 (by decide)).adj
      (intIntervalDigitalImage 0 2 (by decide)).adj intIntervalCounterexampleMultifunction := by
  let Y := intIntervalDigitalImage 0 2 (by decide); let F := intIntervalCounterexampleMultifunction
  have hFp0 : F pt0_01 = {pt0_02} := rfl; have hFp1 : F pt1_01 = {pt1_02, pt2_02} := rfl
  intro A hA; by_cases hp0 : pt0_01 ∈ A <;> by_cases hp1 : pt1_01 ∈ A
  · have huniv : (⋃ x ∈ A, (F x).toSet) = Set.univ := by
      ext w; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      obtain ⟨hw0, hw2⟩ := Combinatorics.Grid.mem_intInterval.mp w.2
      have hw_cases : w.1 0 = 0 ∨ w.1 0 = 1 ∨ w.1 0 = 2 := by omega
      rcases hw_cases with hw | hw | hw
      · have hweq : w = pt0_02 := Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hw)
        exact ⟨pt0_01, hp0, by rw [hFp0, hweq]; simp⟩
      · have hweq : w = pt1_02 := Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hw)
        exact ⟨pt1_01, hp1, by rw [hFp1, hweq]; simp⟩
      · have hweq : w = pt2_02 := Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact hw)
        exact ⟨pt1_01, hp1, by rw [hFp1, hweq]; simp⟩
    rw [huniv]; exact (induceUnivIso Y.adj).connected_iff.mpr
      (intIntervalDigitalImage_connected 0 2 (by decide))
  · have hset0 : (⋃ x ∈ A, (F x).toSet) = {pt0_02} := by
      ext w; simp only [Set.mem_iUnion, exists_prop, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hxA, hwx⟩ ↦ ?_, fun h ↦ h ▸ ⟨pt0_01, hp0, by simp [hFp0]⟩⟩
      rcases mem_01_cases x with rfl | rfl <;> [simpa [hFp0] using hwx; exact False.elim (hp1 hxA)]
    rw [hset0, induce_singleton_eq_top]; exact connected_top
  · have hset12 : (⋃ x ∈ A, (F x).toSet) =
        ({pt1_02, pt2_02} : NonemptyFinset Y.carrier).toSet := by
      ext w; simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨x, hxA, hwx⟩ ↦ ?_, fun hw ↦ ⟨pt1_01, hp1, by rwa [hFp1]⟩⟩
      rcases mem_01_cases x with rfl | rfl <;> [exact False.elim (hp0 hxA); rwa [hFp1] at hwx]
    rw [hset12]; exact mem_connectedSubset_iff.mp (pair_mem_connectedSubset_of_adj adj_pt1_pt2_02)
  · obtain ⟨⟨x, hxA⟩⟩ := hA.nonempty
    rcases mem_01_cases x with rfl | rfl
    · exact False.elim (hp0 hxA)
    · exact False.elim (hp1 hxA)

/-- The multivalued map $F : ([0, 1]_{\mathbb{Z}}, c_1) \multimap ([0, 2]_{\mathbb{Z}}, c_1)$ with
$F(0) = \{0\}$ and $F(1) = \{1, 2\}$ is weakly continuous, rational-subdivision $c_1$-continuous,
and connectivity preserving, whereas $F_* : (2^X, c_1') \to (2^Y, c_1')$ is not digitally
continuous (and $F$ is not strongly continuous). -/
theorem multifunction_counterexample_intInterval :
    let X := intIntervalDigitalImage 0 1 (by decide)
    let Y := intIntervalDigitalImage 0 2 (by decide)
    let F := intIntervalCounterexampleMultifunction
    IsWeaklyContinuousMultifunction X.adj Y.adj F ∧
      IsEGSMultivaluedContinuous 1 X.carrier Y.adj F ∧
      DigitalImage.IsEGSMultivaluedContinuous X Y F ∧
      IsConnectivityPreservingMultifunction X.adj Y.adj F ∧
      ¬ IsStronglyContinuousMultifunction X.adj Y.adj F ∧
      ¬ X.adj.hyperspaceGraph.IsDigitalContinuous Y.adj.hyperspaceGraph
          (multifunctionHyperspaceFun F) := by
  intro X Y F
  have hFp0 : F pt0_01 = {pt0_02} := rfl; have hFp1 : F pt1_01 = {pt1_02, pt2_02} := rfl
  have hweak : IsWeaklyContinuousMultifunction X.adj Y.adj F := by
    intro u v huv; rcases mem_01_cases u with rfl | rfl <;> rcases mem_01_cases v with rfl | rfl
    · exact False.elim (X.adj.loopless.irrefl _ huv)
    · rw [hFp0, hFp1]
      exact ⟨pt0_02, by simp, pt1_02, by simp, adjOrEq_iff.mpr (Or.inl adj_pt0_pt1_02)⟩
    · rw [hFp1, hFp0]
      exact ⟨pt1_02, by simp, pt0_02, by simp, adjOrEq_iff.mpr (Or.inl adj_pt0_pt1_02.symm)⟩
    · exact False.elim (X.adj.loopless.irrefl _ huv)
  have hnot_strong : ¬ IsStronglyContinuousMultifunction X.adj Y.adj F := by
    intro hstrong
    have hadj01 : X.adj.Adj pt0_01 pt1_01 :=
      intInterval_adj_of_abs_sub_eq_one (by simp [pt0_01, pt1_01])
    obtain ⟨a, ha, h2a⟩ := (hstrong hadj01).2 pt2_02 (by rw [hFp1]; simp)
    rw [hFp0, NonemptyFinset.mem_singleton] at ha; subst ha
    rcases adjOrEq_iff.mp h2a with hadj20 | hEq20
    · change (Combinatorics.Grid.cuAdjGraph 1 1).Adj pt2_02.1 pt0_02.1 at hadj20
      obtain ⟨_, _, hall⟩ := Combinatorics.Grid.cuAdj_iff.mp hadj20
      have hEq0 : pt2_02.1 0 = pt0_02.1 0 := hall 0 (by simp [pt2_02, pt0_02])
      simp [pt2_02, pt0_02] at hEq0
    · have h0 := congrFun (congrArg Subtype.val hEq20) 0; simp [pt2_02, pt0_02] at h0
  exact ⟨hweak, counterexample_egs, ⟨1, rfl, counterexample_egs⟩,
    counterexample_conn_preserving, hnot_strong,
    fun hcont ↦ hnot_strong (isDigitalContinuous_multifunctionHyperspace_iff.mp hcont)⟩
end InducedHyperspaceAndCounterexample
end Papers.arxiv_2108_13310
