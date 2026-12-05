module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Hyperspaces and Function Graphs
in Digital Topology", arXiv:2108.13310 (submitted 2021-08-30, updated 2023-02-06),
https://arxiv.org/abs/2108.13310. Original paper copyright (c) 2021 Laurence Boxer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.DigitalTopology.CycleRotation
public import PaperLib.Combinatorics.DigitalTopology.FunctionGraph
public import PaperLib.Combinatorics.DigitalTopology.HyperspaceConnectivity
public import PaperLib.Combinatorics.DigitalTopology.HyperspaceHomotopy
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Maps on Digital Hyperspaces and Digital Function Graphs (`arXiv:2108.13310`, Section 5)

Formalization under standard Lean axioms of Section 5 (`\label{mapSec}`) of Laurence Boxer,
*"Hyperspaces and Function Graphs in Digital Topology"* (`arXiv:2108.13310`, updated 2023-02-06),
covering induced
hyperspace maps and functors (§5.1), retractions, homotopies, contractibility, and deformation
retractions on hyperspaces (§5.2), and pointwise ($\Phi$) and strong ($\Psi$) digital function
graphs (§5.3, `\label{functGraphSubsec}`).

## Main declarations

- §5.1: `digitalImage_isDigitalContinuous_hyperspace_iff`,
  `digitalImage_isDigitalIso_hyperspace_iff`, `digitalImage_hyperspaceMap_comp`,
  `digitalImage_connectedHyperspaceMap_comp`, `digitalImage_hyperspaceMap_id`,
  `digitalImage_connectedHyperspaceMap_id`, `DigitalImageObj`, `ConnectedDigitalImageObj`,
  `DigitalGraphObj`, `ConnectedDigitalGraphObj`, `hyperspaceFunctor`,
  `connectedHyperspaceGraphFunctor`, `connectedHyperspaceConnFunctor`,
  `errata_connectedHyperspace_not_connected_disconnected_image`, `constFullIntIntervalZeroOne`,
  `not_exists_induced_const_full_intInterval_zero_one`.
- §5.2: `digitalImage_retraction_hyperspace`, `digitalImage_retraction_connectedHyperspace`,
  `digitalImage_digitalHomotopic_hyperspace`, `digitalImage_strongDigitalHomotopic_hyperspace`,
  `digitalImage_pointedDigitalHomotopic_hyperspace`,
  `digitalImage_pointedStrongDigitalHomotopic_hyperspace`, `digitalImage_homotopyEquiv_hyperspace`,
  `digitalImage_pointedHomotopyEquiv_hyperspace`, `digitalImage_strongHomotopyEquiv_hyperspace`,
  `digitalImage_pointedStrongHomotopyEquiv_hyperspace`, `digitalImage_contractible_hyperspace`,
  `digitalImage_deformRetraction_hyperspace`, `digitalImage_deformRetraction_connectedHyperspace`,
  `errata_deformRetraction_connectedHyperspace_not_onto_self`.
- §5.3: `digitalImage_phiGraph_adj_iff`, `digitalImage_psiGraph_adj_iff`,
  `digitalImage_psiGraph_le_phiGraph`, `intInterval_zero_two_phiAdj_not_psiAdj`,
  `digitalImage_oneStep_iff_phiGraph_adjOrEq`,
  `digitalImage_digitalHomotopic_iff_connectedComponent_phiGraph`, `digitalCycleRotate`,
  `digitalCycle_exists_rotate_of_digitalHomotopic_id`, `digitalCycle_rotations_digitalHomotopic`,
  `digitalCycle_rotations_not_reachable_psiGraph`, `s5DigitalImage`, `s5CycleIso`,
  `s5_cycle_rotation_rigidity_and_psi_isolation`, `s8DigitalImage`, `s8CycleIso`,
  `s8_cycle_rotation_rigidity_and_psi_isolation`, `digitalImage_retraction_phiGraph`,
  `digitalImage_retract_phiGraph`, `digitalImage_phiGraph_adj_hyperspace`,
  `digitalImage_digitalHomotopic_postcompPhi`, `digitalImage_postcompPhi_comp`,
  `digitalImage_postcompPhi_id`, `digitalImage_homotopyEquiv_endoPhi`,
  `digitalImage_pointedHomotopyEquiv_endoPhi`,
  `digitalImage_strongHomotopyEquiv_postcompPhi`, `digitalImage_strongHomotopyEquiv_endoPsi`,
  `errata_not_strongHomotopyEquiv_endoPhi_digitalImage`, `digitalImage_contractible_endoPhi`,
  `digitalImage_strongContractible_endoPhi`, `digitalImage_pointedContractible_endoPhi`,
  `digitalImage_pointedStrongContractible_endoPhi`.

## Source correspondence

- `\label{mapSec}` (§5.1): `\label{cont-thm}`, `\label{compositionProp}`, `\label{idLemma}`,
  hyperspace functors (`hyperspaceFunctor`, `connectedHyperspaceGraphFunctor`,
  `connectedHyperspaceConnFunctor`), and `not_exists_induced_const_full_intInterval_zero_one`.
- `\label{mapSec}` (§5.2): `\label{retractThm}`, `\label{htpyInduction}`, `\label{htpyThm}`, and
  hyperspace deformation retractions.
- `\label{functGraphSubsec}` (§5.3): `\label{PsiAdj}`, `\label{1StepLem}`,
  `\label{homotopyInComponent}`, `\label{onlyRotate}`, `\label{cycleAndAdjs}`,
  `\label{htpyPreserved}`, `\label{compositionInduced}`, and `\label{htpyTypeFunctGraph}`.

## Formalization notes

Three statement discrepancies in Section 5 of `arXiv:2108.13310` are documented with
counterexamples and repaired formulations (see `README.md ## Formalization Notes`):
1. **Connected-hyperspace functor codomain** (`main.tex:542-550`): on `X = \{0, 2\} \subseteq
   \mathbb{Z}^1` ($c_1$), `K(X, c_1')` is disconnected
   (`errata_connectedHyperspace_not_connected_disconnected_image`); repaired via
   `connectedHyperspaceGraphFunctor` and `connectedHyperspaceConnFunctor`.
2. **Connected-hyperspace deformation-retraction target** (`main.tex:704-719`): line 718 writes
   `to (K(X), \kappa')` instead of `to (K(Y), \kappa')`; clamping `[0, 1]_ℤ` onto `\{0\}` sends
   `\{1\}` to `\{0\} \neq \{1\}` (`errata_deformRetraction_connectedHyperspace_not_onto_self`).
3. **Strong homotopy equivalence on `(X^X, \Phi)`** (`main.tex:992-1023`): pointed strong digital
   homotopy equivalence of finite connected $c_1$-digital images in $\mathbb{Z}^2$ need not induce
   strong or pointed strong homotopy equivalence on `(X^X, \Phi)`
   (`errata_not_strongHomotopyEquiv_endoPhi_digitalImage`), while holding on `(X^W, \Phi)`, on
   `(X^X, \Psi)`, and for contractibility on `(X^X, \Phi)`. (In `main.tex:980`, `g_* : X^W \to Y^W`
   is a minor domain typo for `g_* : X^V \to Y^V`.)
-/

public section

namespace Papers.arxiv_2108_13310

open SimpleGraph

/-! ### 1. Induced Maps and Hyperspace Functors (§5.1) -/

section InducedMapsAndFunctors

/-- For digital images `X` and `Y`, `f : X.carrier → Y.carrier` is digitally continuous iff
`hyperspaceMapFun f` is digitally continuous on full hyperspaces, and iff `hyperspaceMapFun f`
restricts to a digitally continuous map on connected hyperspaces. -/
theorem digitalImage_isDigitalContinuous_hyperspace_iff {n₁ n₂ : ℕ}
    (X : DigitalImage n₁) (Y : DigitalImage n₂) (f : X.carrier → Y.carrier) :
    (X.adj.IsDigitalContinuous Y.adj f ↔
        X.adj.hyperspaceGraph.IsDigitalContinuous Y.adj.hyperspaceGraph (hyperspaceMapFun f)) ∧
      (X.adj.IsDigitalContinuous Y.adj f ↔
        ∃ hf : Set.MapsTo (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset,
          X.adj.connectedHyperspace.IsDigitalContinuous Y.adj.connectedHyperspace
            (hf.restrict (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset)) :=
  ⟨isDigitalContinuous_hyperspaceMapFun_iff.symm,
    ⟨fun h ↦ ⟨h.hyperspaceMapFun_mem_connectedSubset,
        (isDigitalContinuous_connectedHyperspaceMapFun_iff _).mpr h⟩,
      fun ⟨hf, hc⟩ ↦ (isDigitalContinuous_connectedHyperspaceMapFun_iff hf).mp hc⟩⟩

/-- Pairwise equivalence between digital isomorphism of `f : X.carrier → Y.carrier`, digital
isomorphism of `hyperspaceMapFun f` on full hyperspaces, and digital isomorphism on connected
hyperspaces. -/
theorem digitalImage_isDigitalIso_hyperspace_iff {n₁ n₂ : ℕ}
    (X : DigitalImage n₁) (Y : DigitalImage n₂) (f : X.carrier → Y.carrier) :
    (X.adj.IsDigitalIso Y.adj f ↔
        X.adj.hyperspaceGraph.IsDigitalIso Y.adj.hyperspaceGraph (hyperspaceMapFun f)) ∧
      (X.adj.IsDigitalIso Y.adj f ↔
        ∃ hf : Set.MapsTo (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset,
          X.adj.connectedHyperspace.IsDigitalIso Y.adj.connectedHyperspace
            (hf.restrict (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset)) ∧
      (X.adj.hyperspaceGraph.IsDigitalIso Y.adj.hyperspaceGraph (hyperspaceMapFun f) ↔
        ∃ hf : Set.MapsTo (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset,
          X.adj.connectedHyperspace.IsDigitalIso Y.adj.connectedHyperspace
            (hf.restrict (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset)) := by
  have h12 : X.adj.IsDigitalIso Y.adj f ↔
      X.adj.hyperspaceGraph.IsDigitalIso Y.adj.hyperspaceGraph (hyperspaceMapFun f) :=
    isDigitalIso_hyperspaceMapFun_iff.symm
  have h13 : X.adj.IsDigitalIso Y.adj f ↔
      ∃ hf : Set.MapsTo (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset,
        X.adj.connectedHyperspace.IsDigitalIso Y.adj.connectedHyperspace
          (hf.restrict (hyperspaceMapFun f) X.adj.connectedSubset Y.adj.connectedSubset) :=
    ⟨fun h ↦ ⟨(isDigitalIso_iff.mp h).2.1.hyperspaceMapFun_mem_connectedSubset,
        (isDigitalIso_connectedHyperspaceMapFun_iff _).mpr h⟩,
      fun ⟨hf, hiso⟩ ↦ (isDigitalIso_connectedHyperspaceMapFun_iff hf).mp hiso⟩
  exact ⟨h12, h13, h12.symm.trans h13⟩

/-- Composition functoriality of induced full-hyperspace maps between digital images. -/
theorem digitalImage_hyperspaceMap_comp {n₁ n₂ n₃ : ℕ} {X : DigitalImage n₁}
    {Y : DigitalImage n₂} {W : DigitalImage n₃} (g : DigitalMap Y.adj W.adj)
    (f : DigitalMap X.adj Y.adj) :
    (g.comp f).hyperspaceMap = g.hyperspaceMap.comp f.hyperspaceMap := hyperspaceMap_comp g f
/-- Composition functoriality of induced connected-hyperspace maps between digital images. -/
theorem digitalImage_connectedHyperspaceMap_comp {n₁ n₂ n₃ : ℕ} {X : DigitalImage n₁}
    {Y : DigitalImage n₂} {W : DigitalImage n₃} (g : DigitalMap Y.adj W.adj)
    (f : DigitalMap X.adj Y.adj) :
    (g.comp f).connectedHyperspaceMap =
      g.connectedHyperspaceMap.comp f.connectedHyperspaceMap := connectedHyperspaceMap_comp g f
/-- Identity functoriality on full digital hyperspaces of digital images. -/
theorem digitalImage_hyperspaceMap_id {n : ℕ} (X : DigitalImage n) :
    (DigitalMap.id X.adj).hyperspaceMap = DigitalMap.id X.adj.hyperspaceGraph :=
  hyperspaceMap_id X.adj
/-- Identity functoriality on connected digital hyperspaces of digital images. -/
theorem digitalImage_connectedHyperspaceMap_id {n : ℕ} (X : DigitalImage n) :
    (DigitalMap.id X.adj).connectedHyperspaceMap = DigitalMap.id X.adj.connectedHyperspace :=
  connectedHyperspaceMap_id X.adj

/-- Object of the category of digital images, bundling lattice dimension `dim` and `image`. -/
structure DigitalImageObj : Type where
  /-- Ambient integer-lattice dimension. -/
  dim : ℕ
  /-- Underlying digital image in `ℤ^dim`. -/
  image : DigitalImage dim
/-- Small category on `DigitalImageObj` with `DigitalMap` morphisms. -/
scoped instance instCategoryDigitalImageObj :
    CategoryTheory.SmallCategory DigitalImageObj where
  Hom X Y := DigitalMap X.image.adj Y.image.adj; id X := DigitalMap.id X.image.adj
  comp f g := g.comp f

/-- Object of the category of connected digital images. -/
structure ConnectedDigitalImageObj : Type extends DigitalImageObj where
  /-- Connectedness of the underlying digital image adjacency graph. -/
  connected : image.adj.Connected
/-- Small category on `ConnectedDigitalImageObj` with `DigitalMap` morphisms. -/
scoped instance instCategoryConnectedDigitalImageObj :
    CategoryTheory.SmallCategory ConnectedDigitalImageObj where
  Hom X Y := DigitalMap X.image.adj Y.image.adj; id X := DigitalMap.id X.image.adj
  comp f g := g.comp f

/-- Object of the category of simple graphs and digitally continuous maps. -/
structure DigitalGraphObj : Type 1 where
  /-- Vertex carrier type. -/
  carrier : Type
  /-- Simple graph structure on `carrier`. -/
  graph : SimpleGraph carrier
/-- Large category on `DigitalGraphObj` with `DigitalMap` morphisms. -/
scoped instance instCategoryDigitalGraphObj :
    CategoryTheory.LargeCategory DigitalGraphObj where
  Hom G H := DigitalMap G.graph H.graph; id G := DigitalMap.id G.graph; comp f g := g.comp f

/-- Object of the category of connected simple graphs and digitally continuous maps. -/
structure ConnectedDigitalGraphObj : Type 1 extends DigitalGraphObj where
  /-- Connectedness of the underlying simple graph. -/
  connected : graph.Connected
/-- Large category on `ConnectedDigitalGraphObj` with `DigitalMap` morphisms. -/
scoped instance instCategoryConnectedDigitalGraphObj :
    CategoryTheory.LargeCategory ConnectedDigitalGraphObj where
  Hom G H := DigitalMap G.graph H.graph; id G := DigitalMap.id G.graph; comp f g := g.comp f

/-- Covariant full-hyperspace functor `F(X, κ) = (2^X, κ')`, `F(f) = f_*`. -/
@[expose] noncomputable def hyperspaceFunctor :
    CategoryTheory.Functor DigitalImageObj DigitalGraphObj where
  obj X := ⟨NonemptyFinset X.image.carrier, X.image.adj.hyperspaceGraph⟩
  map f := f.hyperspaceMap; map_id X := hyperspaceMap_id X.image.adj
  map_comp f g := hyperspaceMap_comp g f

/-- Definitional unfolding of `SimpleGraph.hyperspaceFunctor`. -/
theorem hyperspaceFunctor_def : hyperspaceFunctor =
    { obj := fun X ↦ ⟨NonemptyFinset X.image.carrier, X.image.adj.hyperspaceGraph⟩
      map := fun f ↦ f.hyperspaceMap, map_id := fun X ↦ hyperspaceMap_id X.image.adj
      map_comp := fun f g ↦ hyperspaceMap_comp g f } := rfl
@[simp, grind =] theorem hyperspaceFunctor_obj (X : DigitalImageObj) :
    hyperspaceFunctor.obj X = ⟨NonemptyFinset X.image.carrier, X.image.adj.hyperspaceGraph⟩ := rfl
@[simp, grind =] theorem hyperspaceFunctor_map {X Y : DigitalImageObj}
    (f : DigitalMap X.image.adj Y.image.adj) :
    hyperspaceFunctor.map (X := X) (Y := Y) f = f.hyperspaceMap := rfl

/-- Covariant connected-hyperspace functor `F'(X, κ) = K(X, κ')` into `DigitalGraphObj`. -/
@[expose] noncomputable def connectedHyperspaceGraphFunctor :
    CategoryTheory.Functor DigitalImageObj DigitalGraphObj where
  obj X := ⟨X.image.adj.connectedSubset, X.image.adj.connectedHyperspace⟩
  map f := f.connectedHyperspaceMap; map_id X := connectedHyperspaceMap_id X.image.adj
  map_comp f g := connectedHyperspaceMap_comp g f

/-- Definitional unfolding of `SimpleGraph.connectedHyperspaceGraphFunctor`. -/
theorem connectedHyperspaceGraphFunctor_def : connectedHyperspaceGraphFunctor =
    { obj := fun X ↦ ⟨X.image.adj.connectedSubset, X.image.adj.connectedHyperspace⟩
      map := fun f ↦ f.connectedHyperspaceMap
      map_id := fun X ↦ connectedHyperspaceMap_id X.image.adj
      map_comp := fun f g ↦ connectedHyperspaceMap_comp g f } := rfl
@[simp, grind =] theorem connectedHyperspaceGraphFunctor_obj (X : DigitalImageObj) :
    connectedHyperspaceGraphFunctor.obj X =
      ⟨X.image.adj.connectedSubset, X.image.adj.connectedHyperspace⟩ := rfl
@[simp, grind =] theorem connectedHyperspaceGraphFunctor_map {X Y : DigitalImageObj}
    (f : DigitalMap X.image.adj Y.image.adj) :
    connectedHyperspaceGraphFunctor.map (X := X) (Y := Y) f = f.connectedHyperspaceMap := rfl

/-- Covariant connected-hyperspace functor `F'` from `ConnectedDigitalImageObj` to
`ConnectedDigitalGraphObj`. -/
@[expose] noncomputable def connectedHyperspaceConnFunctor :
    CategoryTheory.Functor ConnectedDigitalImageObj ConnectedDigitalGraphObj where
  obj X := ⟨⟨X.image.adj.connectedSubset, X.image.adj.connectedHyperspace⟩,
    (connected_connectedHyperspace_iff X.image.adj).mpr X.connected⟩
  map f := f.connectedHyperspaceMap; map_id X := connectedHyperspaceMap_id X.image.adj
  map_comp f g := connectedHyperspaceMap_comp g f

/-- Definitional unfolding of `SimpleGraph.connectedHyperspaceConnFunctor`. -/
theorem connectedHyperspaceConnFunctor_def : connectedHyperspaceConnFunctor =
    { obj := fun X ↦ ⟨⟨X.image.adj.connectedSubset, X.image.adj.connectedHyperspace⟩,
        (connected_connectedHyperspace_iff X.image.adj).mpr X.connected⟩
      map := fun f ↦ f.connectedHyperspaceMap
      map_id := fun X ↦ connectedHyperspaceMap_id X.image.adj
      map_comp := fun f g ↦ connectedHyperspaceMap_comp g f } := rfl
@[simp, grind =] theorem connectedHyperspaceConnFunctor_obj (X : ConnectedDigitalImageObj) :
    connectedHyperspaceConnFunctor.obj X =
      ⟨⟨X.image.adj.connectedSubset, X.image.adj.connectedHyperspace⟩,
        (connected_connectedHyperspace_iff X.image.adj).mpr X.connected⟩ := rfl
@[simp, grind =] theorem connectedHyperspaceConnFunctor_map {X Y : ConnectedDigitalImageObj}
    (f : DigitalMap X.image.adj Y.image.adj) :
    connectedHyperspaceConnFunctor.map (X := X) (Y := Y) f = f.connectedHyperspaceMap := rfl

/-- Counterexample on the disconnected $c_1$-digital image `X = {0, 2} ⊆ ℤ¹`: `X.adj` is
disconnected, so `K(X, c_1')` does not lie in the category of connected graphs. -/
theorem errata_connectedHyperspace_not_connected_disconnected_image :
    let S : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 2}
    let X : DigitalImage 1 := cuDigitalImage 1 1 Nat.one_pos S ⟨fun _ ↦ 0, Or.inl rfl⟩
    ¬ X.adj.Connected ∧ ¬ X.adj.connectedHyperspace.Connected ∧
      ¬ (connectedHyperspaceGraphFunctor.obj ⟨1, X⟩).graph.Connected := by
  intro S X
  have hnot : ¬ X.adj.Connected := fun hconn ↦ by
    let p0 : S := ⟨fun _ ↦ 0, Or.inl rfl⟩; let p2 : S := ⟨fun _ ↦ 2, Or.inr rfl⟩
    have hne : p0 ≠ p2 := fun h ↦
      absurd (congrFun (congrArg Subtype.val h) 0 : (0 : ℤ) = 2) (by decide)
    obtain ⟨w⟩ := hconn.preconnected p0 p2
    obtain ⟨z, hadj, _⟩ := Walk.exists_eq_cons_of_ne hne w
    rcases z.2 with hz | hz
    · exact X.adj.ne_of_adj hadj (Subtype.ext hz.symm)
    · change (Combinatorics.Grid.cuAdjGraph 1 1).Adj (fun _ ↦ 0) z.1 at hadj
      rw [hz] at hadj; exact absurd hadj (by decide)
  have hnotK : ¬ X.adj.connectedHyperspace.Connected :=
    fun hK ↦ hnot ((connected_connectedHyperspace_iff X.adj).mp hK)
  exact ⟨hnot, hnotK, hnotK⟩

/-- Left endpoint `0` of `[0, 1]_ℤ`. -/
@[expose] def intIntervalZeroOnePt0 : (intIntervalDigitalImage 0 1 (by decide)).carrier :=
  ⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, zero_le_one⟩⟩
/-- Right endpoint `1` of `[0, 1]_ℤ`. -/
@[expose] def intIntervalZeroOnePt1 : (intIntervalDigitalImage 0 1 (by decide)).carrier :=
  ⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr ⟨zero_le_one, le_rfl⟩⟩
/-- Adjacency of `0` and `1` in `[0, 1]_ℤ` under $c_1$. -/
theorem intIntervalZeroOne_adj_pt0_pt1 :
    (intIntervalDigitalImage 0 1 (by decide)).adj.Adj
      intIntervalZeroOnePt0 intIntervalZeroOnePt1 := by
  change (Combinatorics.Grid.cuAdjGraph 1 1).Adj intIntervalZeroOnePt0.1 intIntervalZeroOnePt1.1
  decide

private lemma intIntervalZeroOne_eq_pt0_or_pt1
    (x : (intIntervalDigitalImage 0 1 (by decide)).carrier) :
    x = intIntervalZeroOnePt0 ∨ x = intIntervalZeroOnePt1 := by
  obtain ⟨h0, h1⟩ := Combinatorics.Grid.mem_intInterval.mp x.2
  rcases (by omega : x.1 0 = 0 ∨ x.1 0 = 1) with hx | hx
  · exact Or.inl (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hx))
  · exact Or.inr (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hx))

/-- Constant digitally continuous map on `K([0, 1]_ℤ, c_1')` sending every `A` to `{0, 1}`. -/
@[expose] noncomputable def constFullIntIntervalZeroOne :
    DigitalMap (intIntervalDigitalImage 0 1 (by decide)).adj.connectedHyperspace
      (intIntervalDigitalImage 0 1 (by decide)).adj.connectedHyperspace :=
  DigitalMap.const _ _ ⟨Insert.insert intIntervalZeroOnePt0 {intIntervalZeroOnePt1},
    pair_mem_connectedSubset_of_adj intIntervalZeroOne_adj_pt0_pt1⟩
/-- Definitional unfolding of `SimpleGraph.constFullIntIntervalZeroOne`. -/
theorem constFullIntIntervalZeroOne_def : constFullIntIntervalZeroOne =
    DigitalMap.const _ _ ⟨Insert.insert intIntervalZeroOnePt0 {intIntervalZeroOnePt1},
      pair_mem_connectedSubset_of_adj intIntervalZeroOne_adj_pt0_pt1⟩ := rfl
@[simp] theorem constFullIntIntervalZeroOne_apply
    (A : (intIntervalDigitalImage 0 1 (by decide)).adj.connectedSubset) :
    constFullIntIntervalZeroOne A = ⟨Insert.insert intIntervalZeroOnePt0 {intIntervalZeroOnePt1},
      pair_mem_connectedSubset_of_adj intIntervalZeroOne_adj_pt0_pt1⟩ := rfl

/-- On `X = [0, 1]_ℤ`, `constFullIntIntervalZeroOne` sends every `A ∈ K(X)` to the full interval,
is digitally continuous, and is not induced by any point map `f : X.carrier → X.carrier`. -/
theorem not_exists_induced_const_full_intInterval_zero_one :
    let X := intIntervalDigitalImage 0 1 (by decide)
    X.adj.connectedHyperspace.IsDigitalContinuous X.adj.connectedHyperspace
        constFullIntIntervalZeroOne ∧
      (∀ A : X.adj.connectedSubset, (constFullIntIntervalZeroOne A).1.toSet = Set.univ) ∧
      ¬ ∃ f : X.carrier → X.carrier, ∀ A : X.adj.connectedSubset,
          (constFullIntIntervalZeroOne A).1 = hyperspaceMapFun f A.1 := by
  intro X; refine ⟨constFullIntIntervalZeroOne.isDigitalContinuous, fun A ↦ ?_, ?_⟩
  · ext x; rw [constFullIntIntervalZeroOne_apply]
    simp only [NonemptyFinset.mem_toSet, NonemptyFinset.mem_insert, NonemptyFinset.mem_singleton,
      Set.mem_univ, iff_true]
    exact intIntervalZeroOne_eq_pt0_or_pt1 x
  · rintro ⟨f, hf⟩
    have h0 := hf ⟨{intIntervalZeroOnePt0},
      singleton_mem_connectedSubset X.adj intIntervalZeroOnePt0⟩
    rw [constFullIntIntervalZeroOne_apply, hyperspaceMapFun_apply,
      NonemptyFinset.image_singleton] at h0
    have hnotMem : intIntervalZeroOnePt0 ∉
        ({intIntervalZeroOnePt1} : NonemptyFinset X.carrier) := by
      rw [NonemptyFinset.mem_singleton]
      exact fun h ↦ absurd (congrFun (congrArg Subtype.val h) 0 : (0 : ℤ) = 1) (by decide)
    have hcard := congrArg NonemptyFinset.card h0
    rw [NonemptyFinset.card_insert_of_notMem hnotMem, NonemptyFinset.card_singleton,
      NonemptyFinset.card_singleton] at hcard
    exact absurd hcard (by decide)

end InducedMapsAndFunctors

/-! ### 2. Retraction, Homotopy, Contractibility, and Deformation Retractions (§5.2) -/

section RetractionAndHomotopy

variable {n n₁ n₂ : ℕ} {D : DigitalImage n} {S : Set D.carrier}
  {r : DigitalMap D.adj (D.adj.induce S)} {X : DigitalImage n₁} {Y : DigitalImage n₂}
  {x₀ : X.carrier} {y₀ : Y.carrier} {f g : DigitalMap X.adj Y.adj}

/-- A digital retraction of `D` onto `S` induces a retraction on `D.adj.hyperspaceGraph`. -/
theorem digitalImage_retraction_hyperspace (hr : D.adj.IsDigitalRetraction S r) :
    D.adj.hyperspaceGraph.IsDigitalRetraction
      { A : NonemptyFinset D.carrier | A.toSet ⊆ S } r.hyperspaceRetraction := hr.hyperspace
/-- A digital retraction of `D` onto `S` induces a retraction on `D.adj.connectedHyperspace`. -/
theorem digitalImage_retraction_connectedHyperspace (hr : D.adj.IsDigitalRetraction S r) :
    D.adj.connectedHyperspace.IsDigitalRetraction
      { A : D.adj.connectedSubset | A.1.toSet ⊆ S } r.connectedHyperspaceRetraction :=
  hr.connectedHyperspace

/-- Digitally homotopic maps induce digitally homotopic maps on full and connected hyperspaces. -/
theorem digitalImage_digitalHomotopic_hyperspace (h : DigitalHomotopic f g) :
    DigitalHomotopic f.hyperspaceMap g.hyperspaceMap ∧
      DigitalHomotopic f.connectedHyperspaceMap g.connectedHyperspaceMap :=
  ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Strongly digitally homotopic maps induce strongly homotopic maps on both hyperspaces. -/
theorem digitalImage_strongDigitalHomotopic_hyperspace (h : StrongDigitalHomotopic f g) :
    StrongDigitalHomotopic f.hyperspaceMap g.hyperspaceMap ∧
      StrongDigitalHomotopic f.connectedHyperspaceMap g.connectedHyperspaceMap :=
  ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Pointed digitally homotopic maps induce pointed homotopic maps on both hyperspaces. -/
theorem digitalImage_pointedDigitalHomotopic_hyperspace (h : PointedDigitalHomotopic x₀ y₀ f g) :
    PointedDigitalHomotopic ({x₀} : NonemptyFinset X.carrier) ({y₀} : NonemptyFinset Y.carrier)
        f.hyperspaceMap g.hyperspaceMap ∧
      PointedDigitalHomotopic ⟨{x₀}, singleton_mem_connectedSubset X.adj x₀⟩
        ⟨{y₀}, singleton_mem_connectedSubset Y.adj y₀⟩
        f.connectedHyperspaceMap g.connectedHyperspaceMap := ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Pointed strongly digitally homotopic maps induce pointed strongly homotopic hyperspace maps. -/
theorem digitalImage_pointedStrongDigitalHomotopic_hyperspace
    (h : PointedStrongDigitalHomotopic x₀ y₀ f g) :
    PointedStrongDigitalHomotopic ({x₀} : NonemptyFinset X.carrier)
        ({y₀} : NonemptyFinset Y.carrier) f.hyperspaceMap g.hyperspaceMap ∧
      PointedStrongDigitalHomotopic ⟨{x₀}, singleton_mem_connectedSubset X.adj x₀⟩
        ⟨{y₀}, singleton_mem_connectedSubset Y.adj y₀⟩
        f.connectedHyperspaceMap g.connectedHyperspaceMap := ⟨h.hyperspace, h.connectedHyperspace⟩

/-- Digital homotopy equivalence transfers to full and connected digital hyperspaces. -/
theorem digitalImage_homotopyEquiv_hyperspace (h : X.adj.IsDigitalHomotopyEquiv Y.adj) :
    X.adj.hyperspaceGraph.IsDigitalHomotopyEquiv Y.adj.hyperspaceGraph ∧
      X.adj.connectedHyperspace.IsDigitalHomotopyEquiv Y.adj.connectedHyperspace :=
  ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Pointed digital homotopy equivalence transfers to full and connected hyperspaces. -/
theorem digitalImage_pointedHomotopyEquiv_hyperspace
    (h : X.adj.IsPointedDigitalHomotopyEquiv Y.adj x₀ y₀) :
    X.adj.hyperspaceGraph.IsPointedDigitalHomotopyEquiv Y.adj.hyperspaceGraph {x₀} {y₀} ∧
      X.adj.connectedHyperspace.IsPointedDigitalHomotopyEquiv Y.adj.connectedHyperspace
        ⟨{x₀}, singleton_mem_connectedSubset X.adj x₀⟩
        ⟨{y₀}, singleton_mem_connectedSubset Y.adj y₀⟩ := ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Strong digital homotopy equivalence transfers to full and connected digital hyperspaces. -/
theorem digitalImage_strongHomotopyEquiv_hyperspace
    (h : X.adj.IsStrongDigitalHomotopyEquiv Y.adj) :
    X.adj.hyperspaceGraph.IsStrongDigitalHomotopyEquiv Y.adj.hyperspaceGraph ∧
      X.adj.connectedHyperspace.IsStrongDigitalHomotopyEquiv Y.adj.connectedHyperspace :=
  ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Pointed strong digital homotopy equivalence transfers to full and connected hyperspaces. -/
theorem digitalImage_pointedStrongHomotopyEquiv_hyperspace
    (h : X.adj.IsPointedStrongDigitalHomotopyEquiv Y.adj x₀ y₀) :
    X.adj.hyperspaceGraph.IsPointedStrongDigitalHomotopyEquiv Y.adj.hyperspaceGraph {x₀} {y₀} ∧
      X.adj.connectedHyperspace.IsPointedStrongDigitalHomotopyEquiv Y.adj.connectedHyperspace
        ⟨{x₀}, singleton_mem_connectedSubset X.adj x₀⟩
        ⟨{y₀}, singleton_mem_connectedSubset Y.adj y₀⟩ := ⟨h.hyperspace, h.connectedHyperspace⟩

/-- Digital contractibility transfers to full and connected digital hyperspaces. -/
theorem digitalImage_contractible_hyperspace (h : D.adj.IsDigitalContractible) :
    D.adj.hyperspaceGraph.IsDigitalContractible ∧ D.adj.connectedHyperspace.IsDigitalContractible :=
  ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Strong digital contractibility transfers to full and connected digital hyperspaces. -/
theorem digitalImage_strongContractible_hyperspace (h : D.adj.IsStrongDigitalContractible) :
    D.adj.hyperspaceGraph.IsStrongDigitalContractible ∧
      D.adj.connectedHyperspace.IsStrongDigitalContractible := ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Pointed digital contractibility at `d₀` transfers to both hyperspaces at `{d₀}`. -/
theorem digitalImage_pointedContractible_hyperspace {d₀ : D.carrier}
    (h : D.adj.IsPointedDigitalContractible d₀) :
    D.adj.hyperspaceGraph.IsPointedDigitalContractible {d₀} ∧
      D.adj.connectedHyperspace.IsPointedDigitalContractible
        ⟨{d₀}, singleton_mem_connectedSubset D.adj d₀⟩ := ⟨h.hyperspace, h.connectedHyperspace⟩
/-- Pointed strong digital contractibility at `d₀` transfers to both hyperspaces at `{d₀}`. -/
theorem digitalImage_pointedStrongContractible_hyperspace {d₀ : D.carrier}
    (h : D.adj.IsPointedStrongDigitalContractible d₀) :
    D.adj.hyperspaceGraph.IsPointedStrongDigitalContractible {d₀} ∧
      D.adj.connectedHyperspace.IsPointedStrongDigitalContractible
        ⟨{d₀}, singleton_mem_connectedSubset D.adj d₀⟩ := ⟨h.hyperspace, h.connectedHyperspace⟩

/-- Digital deformation retraction transfers to `hyperspaceGraph` onto subsets in `S`. -/
theorem digitalImage_deformRetraction_hyperspace (h : D.adj.IsDigitalDeformRetraction S r) :
    D.adj.hyperspaceGraph.IsDigitalDeformRetraction
      { A : NonemptyFinset D.carrier | A.toSet ⊆ S } r.hyperspaceRetraction := h.hyperspace
/-- Digital deformation retraction transfers to `connectedHyperspace` onto subsets in `S`. -/
theorem digitalImage_deformRetraction_connectedHyperspace
    (h : D.adj.IsDigitalDeformRetraction S r) :
    D.adj.connectedHyperspace.IsDigitalDeformRetraction
      { A : D.adj.connectedSubset | A.1.toSet ⊆ S } r.connectedHyperspaceRetraction :=
  h.connectedHyperspace
/-- Strong-homotopy digital deformation retraction transfers to `hyperspaceGraph`. -/
theorem digitalImage_strongHtpyDeformRetraction_hyperspace
    (h : D.adj.IsStrongHtpyDeformRetraction S r) :
    D.adj.hyperspaceGraph.IsStrongHtpyDeformRetraction
      { A : NonemptyFinset D.carrier | A.toSet ⊆ S } r.hyperspaceRetraction := h.hyperspace
/-- Strong-homotopy digital deformation retraction transfers to `connectedHyperspace`. -/
theorem digitalImage_strongHtpyDeformRetraction_connectedHyperspace
    (h : D.adj.IsStrongHtpyDeformRetraction S r) :
    D.adj.connectedHyperspace.IsStrongHtpyDeformRetraction
      { A : D.adj.connectedSubset | A.1.toSet ⊆ S } r.connectedHyperspaceRetraction :=
  h.connectedHyperspace
/-- Fixed digital deformation retraction transfers to `hyperspaceGraph`. -/
theorem digitalImage_fixedDeformRetraction_hyperspace (h : D.adj.IsFixedDeformRetraction S r) :
    D.adj.hyperspaceGraph.IsFixedDeformRetraction
      { A : NonemptyFinset D.carrier | A.toSet ⊆ S } r.hyperspaceRetraction := h.hyperspace
/-- Fixed digital deformation retraction transfers to `connectedHyperspace`. -/
theorem digitalImage_fixedDeformRetraction_connectedHyperspace
    (h : D.adj.IsFixedDeformRetraction S r) :
    D.adj.connectedHyperspace.IsFixedDeformRetraction
      { A : D.adj.connectedSubset | A.1.toSet ⊆ S } r.connectedHyperspaceRetraction :=
  h.connectedHyperspace
/-- Strong fixed digital deformation retraction transfers to `hyperspaceGraph`. -/
theorem digitalImage_strongFixedDeformRetraction_hyperspace
    (h : D.adj.IsStrongFixedDeformRetraction S r) :
    D.adj.hyperspaceGraph.IsStrongFixedDeformRetraction
      { A : NonemptyFinset D.carrier | A.toSet ⊆ S } r.hyperspaceRetraction := h.hyperspace
/-- Strong fixed digital deformation retraction transfers to `connectedHyperspace`. -/
theorem digitalImage_strongFixedDeformRetraction_connectedHyperspace
    (h : D.adj.IsStrongFixedDeformRetraction S r) :
    D.adj.connectedHyperspace.IsStrongFixedDeformRetraction
      { A : D.adj.connectedSubset | A.1.toSet ⊆ S } r.connectedHyperspaceRetraction :=
  h.connectedHyperspace

/-- Counterexample on `X = [0, 1]_ℤ` and `Y = {0} ⊊ X`: clamping `X` onto `Y` is a strong fixed
digital deformation retraction onto `Y` (and deforms `K(X)` onto `K(Y)`), while `r_*({1}) = {0}`
shows that `r_*` does not fix `K(X)`. -/
theorem errata_deformRetraction_connectedHyperspace_not_onto_self :
    let I := intIntervalDigitalImage 0 1 (by decide)
    let T : Set I.carrier := { x : I.carrier | x.1 0 = 0 }
    ∃ q : DigitalMap I.adj (I.adj.induce T), I.adj.IsStrongFixedDeformRetraction T q ∧
      I.adj.connectedHyperspace.IsStrongFixedDeformRetraction
        { A : I.adj.connectedSubset | A.1.toSet ⊆ T } q.connectedHyperspaceRetraction ∧
      (((DigitalMap.subtypeVal I.adj T).comp q).connectedHyperspaceMap
        ⟨{intIntervalZeroOnePt1}, singleton_mem_connectedSubset I.adj intIntervalZeroOnePt1⟩).1 =
        {intIntervalZeroOnePt0} ∧
      ({intIntervalZeroOnePt0} : NonemptyFinset I.carrier) ≠ {intIntervalZeroOnePt1} ∧
      ((DigitalMap.subtypeVal I.adj T).comp q).connectedHyperspaceMap
        ⟨{intIntervalZeroOnePt1}, singleton_mem_connectedSubset I.adj intIntervalZeroOnePt1⟩ ≠
        ⟨{intIntervalZeroOnePt1}, singleton_mem_connectedSubset I.adj intIntervalZeroOnePt1⟩ := by
  intro I T
  let q : DigitalMap I.adj (I.adj.induce T) :=
    DigitalMap.const I.adj (I.adj.induce T) ⟨intIntervalZeroOnePt0, rfl⟩
  have hadjAll : ∀ a b : I.carrier, I.adj.AdjOrEq a b := fun a b ↦ by
    rcases intIntervalZeroOne_eq_pt0_or_pt1 a with rfl | rfl <;>
      rcases intIntervalZeroOne_eq_pt0_or_pt1 b with rfl | rfl
    exacts [adjOrEq_refl I.adj intIntervalZeroOnePt0,
      adjOrEq_iff.mpr (Or.inl intIntervalZeroOne_adj_pt0_pt1),
      adjOrEq_iff.mpr (Or.inl intIntervalZeroOne_adj_pt0_pt1.symm),
      adjOrEq_refl I.adj intIntervalZeroOnePt1]
  let F : StrongDigitalHomotopy I.adj I.adj (DigitalMap.id I.adj)
      ((DigitalMap.subtypeVal I.adj T).comp q) 1 :=
    ⟨Nat.one_pos, fun x t ↦ if t = 0 then x else intIntervalZeroOnePt0,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ hadjAll _ _⟩
  have hstrong : I.adj.IsStrongFixedDeformRetraction T q :=
    IsStrongFixedDeformRetraction.of_homotopy F fun y hy t ↦ by
      rcases intIntervalZeroOne_eq_pt0_or_pt1 y with rfl | rfl
      · fin_cases t <;> rfl
      · exact absurd (hy : (1 : ℤ) = 0) (by decide)
  have himg : (((DigitalMap.subtypeVal I.adj T).comp q).connectedHyperspaceMap
      ⟨{intIntervalZeroOnePt1}, singleton_mem_connectedSubset I.adj intIntervalZeroOnePt1⟩).1 =
      {intIntervalZeroOnePt0} := by
    change ({intIntervalZeroOnePt1} : NonemptyFinset I.carrier).image
      ((DigitalMap.subtypeVal I.adj T).comp q) = {intIntervalZeroOnePt0}
    rw [NonemptyFinset.image_singleton]; rfl
  have hneSet : ({intIntervalZeroOnePt0} : NonemptyFinset I.carrier) ≠ {intIntervalZeroOnePt1} := by
    rw [ne_eq, NonemptyFinset.singleton_inj]
    exact fun h ↦ absurd (congrFun (congrArg Subtype.val h) 0 : (0 : ℤ) = 1) (by decide)
  exact ⟨q, hstrong, hstrong.connectedHyperspace, himg, hneSet,
    fun hEq ↦ hneSet (himg.symm.trans (congrArg Subtype.val hEq))⟩

end RetractionAndHomotopy

/-! ### 3. Digital Function Graphs (§5.3) -/

section FunctionGraphs

variable {n n₁ n₂ n₃ n₄ : ℕ} {X : DigitalImage n₁} {Y : DigitalImage n₂}

/-- Pointwise ($\Phi$-)adjacency characterization in `phiGraph X.adj Y.adj`. -/
theorem digitalImage_phiGraph_adj_iff {f g : DigitalMap X.adj Y.adj} :
    (phiGraph X.adj Y.adj).Adj f g ↔ f ≠ g ∧ ∀ x : X.carrier, Y.adj.AdjOrEq (f x) (g x) := Iff.rfl
/-- Strong ($\Psi$-)adjacency characterization in `psiGraph X.adj Y.adj`. -/
theorem digitalImage_psiGraph_adj_iff {f g : DigitalMap X.adj Y.adj} :
    (psiGraph X.adj Y.adj).Adj f g ↔
      f ≠ g ∧ ∀ x₀ x₁ : X.carrier, X.adj.AdjOrEq x₀ x₁ → Y.adj.AdjOrEq (f x₀) (g x₁) := Iff.rfl
/-- Every $\Psi$-adjacency on digital images is a $\Phi$-adjacency. -/
theorem digitalImage_psiGraph_le_phiGraph (X : DigitalImage n₁) (Y : DigitalImage n₂) :
    psiGraph X.adj Y.adj ≤ phiGraph X.adj Y.adj := psiGraph_le_phiGraph X.adj Y.adj

/-- Separation of $\Phi$-adjacency and $\Psi$-adjacency on `I = [0, 2]_ℤ` with $c_1$-adjacency:
`f(x) = x` and `g(x) = min(2, x + 1)` are $\Phi(c_1, c_1)$-adjacent yet not
$\Psi(c_1, c_1)$-adjacent, so `psiGraph I.adj I.adj < phiGraph I.adj I.adj`. -/
theorem intInterval_zero_two_phiAdj_not_psiAdj :
    let I := intIntervalDigitalImage 0 2 (by decide)
    ∃ g : DigitalMap I.adj I.adj,
      (∀ x : I.carrier, (g x).1 0 = min 2 (x.1 0 + 1)) ∧
      (phiGraph I.adj I.adj).Adj (DigitalMap.id I.adj) g ∧
      ¬ (psiGraph I.adj I.adj).Adj (DigitalMap.id I.adj) g ∧
      psiGraph I.adj I.adj < phiGraph I.adj I.adj := by
  intro I
  let e : I.adj ≃g pathGraph 3 := Combinatorics.Grid.intIntervalIsoPathGraph 0 2
  let g : DigitalMap I.adj I.adj :=
    e.symm.toDigitalMap.comp (pathGraphThreeClampSucc.comp e.toDigitalMap)
  obtain ⟨hphi3, _, _⟩ := phiGraph_vs_psiGraph_pathGraph_three_witness
  have hg_val : ∀ x : I.carrier, (g x).1 0 = min 2 (x.1 0 + 1) := fun x ↦ by
    let x' : Combinatorics.Grid.intInterval 0 2 := x
    obtain ⟨hx0, hx2⟩ := Combinatorics.Grid.mem_intInterval.mp x'.2
    change ((Combinatorics.Grid.intIntervalIsoPathGraph 0 2).symm
      (pathGraphThreeClampSucc (Combinatorics.Grid.intIntervalIsoPathGraph 0 2 x'))).1 0 =
      min 2 (x'.1 0 + 1)
    rw [Combinatorics.Grid.intIntervalIsoPathGraph_symm_apply, pathGraphThreeClampSucc_apply]
    simp only [Combinatorics.Grid.intIntervalIsoPathGraph_apply]; omega
  have hid : (e.symm.phiGraph e.symm) (DigitalMap.id (pathGraph 3)) = DigitalMap.id I.adj :=
    DigitalMap.ext fun x ↦ by
      rw [Iso.phiGraph_apply, DigitalMap.id_apply, DigitalMap.id_apply]; exact e.symm_apply_apply x
  have hg_eq : (e.symm.phiGraph e.symm) pathGraphThreeClampSucc = g := DigitalMap.ext fun x ↦ by
    rw [Iso.phiGraph_apply]
    change e.symm (pathGraphThreeClampSucc (e.symm.symm x)) =
      e.symm (pathGraphThreeClampSucc (e x)); rfl
  have hphi : (phiGraph I.adj I.adj).Adj (DigitalMap.id I.adj) g := by
    rw [← hid, ← hg_eq]; exact (e.symm.phiGraph e.symm).map_rel_iff.mpr hphi3
  have hpsi : ¬ (psiGraph I.adj I.adj).Adj (DigitalMap.id I.adj) g := by
    rw [psiGraph_adj, psiAdj_iff]; rintro ⟨_, h⟩
    let p0 : I.carrier := ⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, by decide⟩⟩
    let p1 : I.carrier :=
      ⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr ⟨zero_le_one, by decide⟩⟩
    have hadj01 : I.adj.Adj p0 p1 := by
      change (Combinatorics.Grid.cuAdjGraph 1 1).Adj p0.1 p1.1; decide
    have hbad := h p0 p1 (adjOrEq_iff.mpr (Or.inl hadj01))
    have hgp1 : g p1 = ⟨fun _ ↦ 2, Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, le_rfl⟩⟩ :=
      Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i, hg_val p1]; decide)
    rw [DigitalMap.id_apply, hgp1, adjOrEq_iff] at hbad
    rcases hbad with hadj02 | hEq02
    · change (Combinatorics.Grid.cuAdjGraph 1 1).Adj (fun _ ↦ 0) (fun _ ↦ 2) at hadj02
      exact absurd hadj02 (by decide)
    · exact absurd (congrFun (congrArg Subtype.val hEq02) 0 : (0 : ℤ) = 2) (by decide)
  exact ⟨g, hg_val, hphi, hpsi,
    lt_of_le_of_ne (psiGraph_le_phiGraph I.adj I.adj) fun hEq ↦ hpsi (hEq ▸ hphi)⟩

/-- `1`-step digital homotopy between digital-image maps coincides with `AdjOrEq` in `phiGraph`. -/
theorem digitalImage_oneStep_iff_phiGraph_adjOrEq {f g : DigitalMap X.adj Y.adj} :
    Nonempty (DigitalHomotopy X.adj Y.adj f g 1) ↔ (phiGraph X.adj Y.adj).AdjOrEq f g :=
  oneStep_iff_phiGraph_adjOrEq
/-- Digital homotopy between maps coincides with belonging to the same component of `phiGraph`. -/
theorem digitalImage_digitalHomotopic_iff_connectedComponent_phiGraph
    {f g : DigitalMap X.adj Y.adj} :
    (DigitalHomotopic f g ↔ (phiGraph X.adj Y.adj).Reachable f g) ∧
      (DigitalHomotopic f g ↔
        (phiGraph X.adj Y.adj).connectedComponentMk f =
          (phiGraph X.adj Y.adj).connectedComponentMk g) :=
  ⟨digitalHomotopic_iff_reachable_phiGraph, digitalHomotopic_iff_connectedComponentMk_phiGraph_eq⟩

/-- Rotation `r_j` on a cyclic digital image `D` (`e : D.adj ≃g cycleGraph n`). -/
@[expose] def digitalCycleRotate {d : ℕ} {D : DigitalImage d} (e : D.adj ≃g cycleGraph n)
    (j : Fin n) :
    DigitalMap D.adj D.adj := e.symm.toDigitalMap.comp ((cycleRotate n j).comp e.toDigitalMap)
/-- Definitional unfolding of `SimpleGraph.digitalCycleRotate`. -/
theorem digitalCycleRotate_def {d : ℕ} {D : DigitalImage d} (e : D.adj ≃g cycleGraph n)
    (j : Fin n) :
    digitalCycleRotate e j = e.symm.toDigitalMap.comp ((cycleRotate n j).comp e.toDigitalMap) := rfl
@[simp, grind =] theorem digitalCycleRotate_apply {d : ℕ} {D : DigitalImage d}
    (e : D.adj ≃g cycleGraph n) (j : Fin n) (x : D.carrier) :
    digitalCycleRotate e j x = e.symm (e x + j) := rfl
@[simp] theorem digitalCycleRotate_zero {d : ℕ} [NeZero n] {D : DigitalImage d}
    (e : D.adj ≃g cycleGraph n) : digitalCycleRotate e 0 = DigitalMap.id D.adj :=
  DigitalMap.ext fun x ↦ by simp

/-- Distinct shift indices yield distinct rotations `digitalCycleRotate e` when `0 < n`. -/
theorem digitalCycleRotate_inj {d : ℕ} {D : DigitalImage d} (e : D.adj ≃g cycleGraph n)
    (hn : 0 < n) : Function.Injective (digitalCycleRotate e) := by
  intro j k hjk; refine cycleRotate_inj hn (DigitalMap.ext fun i ↦ ?_)
  rw [cycleRotate_apply, cycleRotate_apply]
  have hi := DFunLike.congr_fun hjk (e.symm i)
  simp only [digitalCycleRotate_apply, RelIso.apply_symm_apply] at hi
  simpa only [RelIso.apply_symm_apply] using congrArg e hi

/-- On any cyclic digital image `D` (`e : D.adj ≃g cycleGraph n`) with `4 < n`, every digitally
continuous self-map digitally homotopic to `id` equals a rotation `digitalCycleRotate e j`. -/
theorem digitalCycle_exists_rotate_of_digitalHomotopic_id {d : ℕ} {D : DigitalImage d}
    (e : D.adj ≃g cycleGraph n) (hn : 4 < n) {f : DigitalMap D.adj D.adj}
    (hf : DigitalHomotopic f (DigitalMap.id D.adj)) : ∃ j : Fin n, f = digitalCycleRotate e j := by
  let f' : DigitalMap (cycleGraph n) (cycleGraph n) :=
    e.toDigitalMap.comp (f.comp e.symm.toDigitalMap)
  have hid : e.toDigitalMap.comp ((DigitalMap.id D.adj).comp e.symm.toDigitalMap) =
      DigitalMap.id (cycleGraph n) := DigitalMap.ext fun i ↦ e.apply_symm_apply i
  have hf' : DigitalHomotopic f' (DigitalMap.id (cycleGraph n)) := by
    rw [← hid]; exact (hf.compLeft e.toDigitalMap).compRight e.symm.toDigitalMap
  obtain ⟨j, hj⟩ := f'.exists_rotate_of_digitalHomotopic_id hn hf'
  refine ⟨j, DigitalMap.ext fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hj (e x)
  simp only [f', DigitalMap.comp_apply, Iso.toDigitalMap_apply, RelIso.symm_apply_apply,
    cycleRotate_apply] at hx
  exact e.injective (hx.trans (e.apply_symm_apply (e x + j)).symm)

/-- On any cyclic digital image `D` (`e : D.adj ≃g cycleGraph n`) with `0 < n`, all rotations
`digitalCycleRotate e j` are pairwise digitally homotopic. -/
theorem digitalCycle_rotations_digitalHomotopic {d : ℕ} {D : DigitalImage d}
    (e : D.adj ≃g cycleGraph n) (hn : 0 < n) (j k : Fin n) :
    DigitalHomotopic (digitalCycleRotate e j) (digitalCycleRotate e k) ∧
      (phiGraph D.adj D.adj).connectedComponentMk (digitalCycleRotate e j) =
        (phiGraph D.adj D.adj).connectedComponentMk (digitalCycleRotate e k) := by
  have hhtpy : DigitalHomotopic (digitalCycleRotate e j) (digitalCycleRotate e k) :=
    ((cycleRotate_digitalHomotopic (j := j) (k := k) hn).compLeft e.symm.toDigitalMap).compRight
      e.toDigitalMap
  exact ⟨hhtpy, digitalHomotopic_iff_connectedComponentMk_phiGraph_eq.mp hhtpy⟩

/-- On any cyclic digital image `D` (`e : D.adj ≃g cycleGraph n`) with `4 < n`, distinct rotations
lie in distinct connected components of `psiGraph D.adj D.adj`. -/
theorem digitalCycle_rotations_not_reachable_psiGraph {d : ℕ} {D : DigitalImage d}
    (e : D.adj ≃g cycleGraph n) (hn : 4 < n) {j k : Fin n} (hjk : j ≠ k) :
    ¬ (psiGraph D.adj D.adj).Reachable (digitalCycleRotate e j) (digitalCycleRotate e k) ∧
      (psiGraph D.adj D.adj).connectedComponentMk (digitalCycleRotate e j) ≠
        (psiGraph D.adj D.adj).connectedComponentMk (digitalCycleRotate e k) := by
  have hnot : ¬ (psiGraph D.adj D.adj).Reachable
      (digitalCycleRotate e j) (digitalCycleRotate e k) := fun hreach ↦ by
    obtain ⟨m, ⟨p⟩⟩ := reachable_iff_exists_digitalPath.mp hreach
    let γ : Fin (m + 1) → DigitalMap (cycleGraph n) (cycleGraph n) :=
      fun t ↦ e.toDigitalMap.comp ((p t).comp e.symm.toDigitalMap)
    have h0 : γ 0 = cycleRotate n j := DigitalMap.ext fun i ↦ by
      simp only [γ, p.apply_zero, DigitalMap.comp_apply, Iso.toDigitalMap_apply,
        digitalCycleRotate_apply, RelIso.apply_symm_apply, cycleRotate_apply]
    have hlast : γ (Fin.last m) = cycleRotate n k := DigitalMap.ext fun i ↦ by
      simp only [γ, p.apply_last, DigitalMap.comp_apply, Iso.toDigitalMap_apply,
        digitalCycleRotate_apply, RelIso.apply_symm_apply, cycleRotate_apply]
    have hstep : ∀ t : Fin m, ∀ x₀ x₁ : Fin n, (cycleGraph n).AdjOrEq x₀ x₁ →
        (cycleGraph n).AdjOrEq (γ t.castSucc x₀) (γ t.succ x₁) := fun t x₀ x₁ hx ↦ by
      have ht : (pathGraph (m + 1)).Adj t.castSucc t.succ :=
        pathGraph_adj.mpr (Or.inl (by simp [Fin.val_castSucc]))
      have hp := psiGraph_adjOrEq_iff.mp (p.map_adjOrEq ht)
      exact e.toDigitalMap.map_adjOrEq_of_adjOrEq
        (hp (e.symm x₀) (e.symm x₁) (e.symm.toDigitalMap.map_adjOrEq_of_adjOrEq hx))
    exact hjk (cycleRotate_inj (by omega)
      ((eq_of_psiChain_cycleRotate hn h0 hstep (Fin.last m)).symm.trans hlast))
  exact ⟨hnot, fun hEq ↦ hnot (ConnectedComponent.eq.mp hEq)⟩

/-- Vertex parametrization of a chordless $5$-cycle in $\mathbb{Z}^3$ under $c_3$-adjacency. -/
@[expose] def s5GridPt : Fin 5 → (Fin 3 → ℤ)
  | 0 => ![0, 0, 1] | 1 => ![1, 0, 0] | 2 => ![2, 1, 0] | 3 => ![1, 2, 1] | 4 => ![0, 1, 2]
/-- Injectivity of `s5GridPt`. -/
theorem s5GridPt_injective : Function.Injective s5GridPt := fun i j h ↦ by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp_all [s5GridPt]
/-- Concrete chordless $5$-cycle digital image $S_5 \subseteq \mathbb{Z}^3$ ($c_3$-adjacency). -/
@[expose] def s5DigitalImage : DigitalImage 3 :=
  cuDigitalImage 3 3 (by decide) (Set.range s5GridPt) (Set.range_nonempty s5GridPt)
/-- Graph isomorphism `s5DigitalImage.adj ≃g cycleGraph 5`. -/
@[expose] noncomputable def s5CycleIso : s5DigitalImage.adj ≃g cycleGraph 5 :=
  (show cycleGraph 5 ≃g s5DigitalImage.adj from
    ⟨Equiv.ofInjective s5GridPt s5GridPt_injective, by
      intro i j; change (Combinatorics.Grid.cuAdjGraph 3 3).Adj (s5GridPt i) (s5GridPt j) ↔ _
      fin_cases i <;> fin_cases j <;> decide⟩).symm
/-- Rotation rigidity and $\Psi$-isolation instantiated on $S_5 \subseteq \mathbb{Z}^3$ ($c_3$). -/
theorem s5_cycle_rotation_rigidity_and_psi_isolation :
    (∀ f : DigitalMap s5DigitalImage.adj s5DigitalImage.adj,
        DigitalHomotopic f (DigitalMap.id s5DigitalImage.adj) →
          ∃ j : Fin 5, f = digitalCycleRotate s5CycleIso j) ∧
      (∀ j k : Fin 5,
        DigitalHomotopic (digitalCycleRotate s5CycleIso j) (digitalCycleRotate s5CycleIso k)) ∧
      (∀ j k : Fin 5, j ≠ k →
        (psiGraph s5DigitalImage.adj s5DigitalImage.adj).connectedComponentMk
          (digitalCycleRotate s5CycleIso j) ≠
          (psiGraph s5DigitalImage.adj s5DigitalImage.adj).connectedComponentMk
            (digitalCycleRotate s5CycleIso k)) :=
  ⟨fun _ hf ↦ digitalCycle_exists_rotate_of_digitalHomotopic_id s5CycleIso (by decide) hf,
    fun j k ↦ (digitalCycle_rotations_digitalHomotopic s5CycleIso (by decide) j k).1,
    fun _ _ hjk ↦ (digitalCycle_rotations_not_reachable_psiGraph s5CycleIso (by decide) hjk).2⟩

/-- Vertex parametrization of the boundary $8$-cycle of $[0, 2]^2$ in $\mathbb{Z}^2$ ($c_1$). -/
@[expose] def s8GridPt : Fin 8 → (Fin 2 → ℤ)
  | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![2, 0] | 3 => ![2, 1]
  | 4 => ![2, 2] | 5 => ![1, 2] | 6 => ![0, 2] | 7 => ![0, 1]
/-- Injectivity of `s8GridPt`. -/
theorem s8GridPt_injective : Function.Injective s8GridPt := fun i j h ↦ by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp_all [s8GridPt]
/-- Concrete chordless $8$-cycle digital image $S_8 \subseteq \mathbb{Z}^2$ ($c_1$-adjacency). -/
@[expose] def s8DigitalImage : DigitalImage 2 :=
  cuDigitalImage 2 1 (by decide) (Set.range s8GridPt) (Set.range_nonempty s8GridPt)
/-- Graph isomorphism `s8DigitalImage.adj ≃g cycleGraph 8`. -/
@[expose] noncomputable def s8CycleIso : s8DigitalImage.adj ≃g cycleGraph 8 :=
  (show cycleGraph 8 ≃g s8DigitalImage.adj from
    ⟨Equiv.ofInjective s8GridPt s8GridPt_injective, by
      intro i j; change (Combinatorics.Grid.cuAdjGraph 2 1).Adj (s8GridPt i) (s8GridPt j) ↔ _
      fin_cases i <;> fin_cases j <;> decide⟩).symm
/-- Rotation rigidity and $\Psi$-isolation instantiated on $S_8 \subseteq \mathbb{Z}^2$ ($c_1$). -/
theorem s8_cycle_rotation_rigidity_and_psi_isolation :
    (∀ f : DigitalMap s8DigitalImage.adj s8DigitalImage.adj,
        DigitalHomotopic f (DigitalMap.id s8DigitalImage.adj) →
          ∃ j : Fin 8, f = digitalCycleRotate s8CycleIso j) ∧
      (∀ j k : Fin 8,
        DigitalHomotopic (digitalCycleRotate s8CycleIso j) (digitalCycleRotate s8CycleIso k)) ∧
      (∀ j k : Fin 8, j ≠ k →
        (psiGraph s8DigitalImage.adj s8DigitalImage.adj).connectedComponentMk
          (digitalCycleRotate s8CycleIso j) ≠
          (psiGraph s8DigitalImage.adj s8DigitalImage.adj).connectedComponentMk
            (digitalCycleRotate s8CycleIso k)) :=
  ⟨fun _ hf ↦ digitalCycle_exists_rotate_of_digitalHomotopic_id s8CycleIso (by decide) hf,
    fun j k ↦ (digitalCycle_rotations_digitalHomotopic s8CycleIso (by decide) j k).1,
    fun _ _ hjk ↦ (digitalCycle_rotations_not_reachable_psiGraph s8CycleIso (by decide) hjk).2⟩

/-- A digital retraction of `Y` onto `W` induces a retraction on `phiGraph X.adj Y.adj`. -/
theorem digitalImage_retraction_phiGraph (X : DigitalImage n₁) {W : Set Y.carrier}
    {r : DigitalMap Y.adj (Y.adj.induce W)} (hr : Y.adj.IsDigitalRetraction W r) :
    (phiGraph X.adj Y.adj).IsDigitalRetraction
      { f : DigitalMap X.adj Y.adj | Set.range f ⊆ W } (r.phiGraphRetraction X.adj) :=
  hr.phiGraph X.adj
/-- If `W` is a digital retract of `Y`, maps into `W` form a retract of `phiGraph X.adj Y.adj`. -/
theorem digitalImage_retract_phiGraph (X : DigitalImage n₁) {W : Set Y.carrier}
    (hW : Y.adj.IsDigitalRetract W) :
    (phiGraph X.adj Y.adj).IsDigitalRetract { f : DigitalMap X.adj Y.adj | Set.range f ⊆ W } :=
  hW.phiGraph X.adj

/-- $\Phi$-adjacent maps send every `A` to `AdjOrEq`-related subsets in `Y.adj.hyperspaceGraph`. -/
theorem digitalImage_phiGraph_adj_hyperspace {f g : DigitalMap X.adj Y.adj}
    (hfg : (phiGraph X.adj Y.adj).Adj f g) (A : NonemptyFinset X.carrier) :
    Y.adj.hyperspaceGraph.AdjOrEq (f.hyperspaceMap A) (g.hyperspaceMap A) := by
  rw [DigitalMap.hyperspaceMap_apply, DigitalMap.hyperspaceMap_apply]
  exact phiGraph_adjOrEq_hyperspace (adjOrEq_iff.mpr (Or.inl hfg)) A

/-- Digitally homotopic maps induce continuous, homotopic postcomposition maps on `phiGraph`. -/
theorem digitalImage_digitalHomotopic_postcompPhi (W : DigitalImage n₃)
    {f g : DigitalMap X.adj Y.adj} (h : DigitalHomotopic f g) :
    (phiGraph W.adj X.adj).IsDigitalContinuous (phiGraph W.adj Y.adj) (f.postcompPhi W.adj) ∧
      (phiGraph W.adj X.adj).IsDigitalContinuous (phiGraph W.adj Y.adj) (g.postcompPhi W.adj) ∧
      DigitalHomotopic (f.postcompPhi W.adj) (g.postcompPhi W.adj) :=
  ⟨(f.postcompPhi W.adj).isDigitalContinuous, (g.postcompPhi W.adj).isDigitalContinuous,
    h.postcompPhi W.adj⟩
/-- Strongly homotopic maps induce continuous, strongly homotopic postcomposition maps. -/
theorem digitalImage_strongDigitalHomotopic_postcompPhi (W : DigitalImage n₃)
    {f g : DigitalMap X.adj Y.adj} (h : StrongDigitalHomotopic f g) :
    (phiGraph W.adj X.adj).IsDigitalContinuous (phiGraph W.adj Y.adj) (f.postcompPhi W.adj) ∧
      (phiGraph W.adj X.adj).IsDigitalContinuous (phiGraph W.adj Y.adj) (g.postcompPhi W.adj) ∧
      StrongDigitalHomotopic (f.postcompPhi W.adj) (g.postcompPhi W.adj) :=
  ⟨(f.postcompPhi W.adj).isDigitalContinuous, (g.postcompPhi W.adj).isDigitalContinuous,
    h.postcompPhi W.adj⟩
/-- Pointed homotopic maps induce pointed homotopic postcomposition maps at constant basepoints. -/
theorem digitalImage_pointedDigitalHomotopic_postcompPhi (W : DigitalImage n₃)
    {x₀ : X.carrier} {y₀ : Y.carrier} {f g : DigitalMap X.adj Y.adj}
    (h : PointedDigitalHomotopic x₀ y₀ f g) :
    PointedDigitalHomotopic (DigitalMap.const W.adj X.adj x₀) (DigitalMap.const W.adj Y.adj y₀)
      (f.postcompPhi W.adj) (g.postcompPhi W.adj) := h.postcompPhi W.adj
/-- Pointed strongly homotopic maps induce pointed strongly homotopic postcomposition maps. -/
theorem digitalImage_pointedStrongDigitalHomotopic_postcompPhi (W : DigitalImage n₃)
    {x₀ : X.carrier} {y₀ : Y.carrier} {f g : DigitalMap X.adj Y.adj}
    (h : PointedStrongDigitalHomotopic x₀ y₀ f g) :
    PointedStrongDigitalHomotopic
      (DigitalMap.const W.adj X.adj x₀) (DigitalMap.const W.adj Y.adj y₀)
      (f.postcompPhi W.adj) (g.postcompPhi W.adj) := h.postcompPhi W.adj

/-- Composition functoriality of postcomposition maps on $\Phi$-function graphs. -/
theorem digitalImage_postcompPhi_comp (V : DigitalImage n₃) {W : DigitalImage n₄}
    (g : DigitalMap X.adj Y.adj) (f : DigitalMap W.adj X.adj) :
    (g.comp f).postcompPhi V.adj = (g.postcompPhi V.adj).comp (f.postcompPhi V.adj) :=
  DigitalMap.postcompPhi_comp V.adj g f
/-- Identity functoriality of postcomposition maps on $\Phi$-function graphs. -/
theorem digitalImage_postcompPhi_id (V : DigitalImage n₁) (X : DigitalImage n₂) :
    (DigitalMap.id X.adj).postcompPhi V.adj = DigitalMap.id (phiGraph V.adj X.adj) :=
  DigitalMap.postcompPhi_id V.adj X.adj

/-- Digital homotopy equivalence transfers to endomorphism $\Phi$-function graphs. -/
theorem digitalImage_homotopyEquiv_endoPhi (h : X.adj.IsDigitalHomotopyEquiv Y.adj) :
    (phiGraph X.adj X.adj).IsDigitalHomotopyEquiv (phiGraph Y.adj Y.adj) := h.endoPhi
/-- Pointed digital homotopy equivalence transfers to endomorphism $\Phi$-function graphs. -/
theorem digitalImage_pointedHomotopyEquiv_endoPhi {x₀ : X.carrier} {y₀ : Y.carrier}
    (h : X.adj.IsPointedDigitalHomotopyEquiv Y.adj x₀ y₀) :
    (phiGraph X.adj X.adj).IsPointedDigitalHomotopyEquiv (phiGraph Y.adj Y.adj)
      (DigitalMap.const X.adj X.adj x₀) (DigitalMap.const Y.adj Y.adj y₀) := h.endoPhi
/-- Strong digital homotopy equivalence transfers to fixed-domain $\Phi$-function graphs. -/
theorem digitalImage_strongHomotopyEquiv_postcompPhi (W : DigitalImage n₃)
    (h : X.adj.IsStrongDigitalHomotopyEquiv Y.adj) :
    (phiGraph W.adj X.adj).IsStrongDigitalHomotopyEquiv (phiGraph W.adj Y.adj) :=
  h.postcompPhi W.adj
/-- Pointed strong digital homotopy equivalence transfers to fixed-domain $\Phi$-function graphs. -/
theorem digitalImage_pointedStrongHomotopyEquiv_postcompPhi (W : DigitalImage n₃)
    {x₀ : X.carrier} {y₀ : Y.carrier}
    (h : X.adj.IsPointedStrongDigitalHomotopyEquiv Y.adj x₀ y₀) :
    (phiGraph W.adj X.adj).IsPointedStrongDigitalHomotopyEquiv (phiGraph W.adj Y.adj)
      (DigitalMap.const W.adj X.adj x₀) (DigitalMap.const W.adj Y.adj y₀) := h.postcompPhi W.adj
/-- Strong digital homotopy equivalence transfers to endomorphism $\Psi$-function graphs. -/
theorem digitalImage_strongHomotopyEquiv_endoPsi (h : X.adj.IsStrongDigitalHomotopyEquiv Y.adj) :
    (psiGraph X.adj X.adj).IsStrongDigitalHomotopyEquiv (psiGraph Y.adj Y.adj) := h.endoPsi
/-- Pointed strong digital homotopy equivalence transfers to endomorphism $\Psi$-function graphs. -/
theorem digitalImage_pointedStrongHomotopyEquiv_endoPsi {x₀ : X.carrier} {y₀ : Y.carrier}
    (h : X.adj.IsPointedStrongDigitalHomotopyEquiv Y.adj x₀ y₀) :
    (psiGraph X.adj X.adj).IsPointedStrongDigitalHomotopyEquiv (psiGraph Y.adj Y.adj)
      (DigitalMap.const X.adj X.adj x₀) (DigitalMap.const Y.adj Y.adj y₀) := h.endoPsi
/-- Strongly contractible, strongly equivalent images have strongly equivalent `endoPhi`. -/
theorem digitalImage_strongHomotopyEquiv_endoPhi_of_contractible
    (h : X.adj.IsStrongDigitalHomotopyEquiv Y.adj) (hX : X.adj.IsStrongDigitalContractible) :
    (phiGraph X.adj X.adj).IsStrongDigitalHomotopyEquiv (phiGraph Y.adj Y.adj) :=
  h.endoPhi_of_contractible hX
/-- Pointed strongly contractible, pointed strongly equivalent images have equivalent `endoPhi`. -/
theorem digitalImage_pointedStrongHomotopyEquiv_endoPhi_of_contractible
    {x₀ : X.carrier} {y₀ : Y.carrier} (h : X.adj.IsPointedStrongDigitalHomotopyEquiv Y.adj x₀ y₀)
    (hX : X.adj.IsPointedStrongDigitalContractible x₀) :
    (phiGraph X.adj X.adj).IsPointedStrongDigitalHomotopyEquiv (phiGraph Y.adj Y.adj)
      (DigitalMap.const X.adj X.adj x₀) (DigitalMap.const Y.adj Y.adj y₀) :=
  h.endoPhi_of_contractible hX

/-- Counterexample on finite connected $c_1$-digital images in $\mathbb{Z}^2$: pointed strong
digital homotopy equivalence of `A` and `B` need not induce strong or pointed strong digital
homotopy equivalence between `phiGraph A.adj A.adj` and `phiGraph B.adj B.adj`. -/
theorem errata_not_strongHomotopyEquiv_endoPhi_digitalImage :
    ∃ (A B : DigitalImage 2) (a₀ : A.carrier) (b₀ : B.carrier),
      A.adj = (Combinatorics.Grid.cuAdjGraph 2 1).induce A.carrier ∧
      B.adj = (Combinatorics.Grid.cuAdjGraph 2 1).induce B.carrier ∧
      A.carrier.Finite ∧ B.carrier.Finite ∧ A.adj.Connected ∧ B.adj.Connected ∧
      A.adj.IsPointedStrongDigitalHomotopyEquiv B.adj a₀ b₀ ∧
      (phiGraph A.adj A.adj).IsPointedDigitalHomotopyEquiv (phiGraph B.adj B.adj)
        (DigitalMap.const A.adj A.adj a₀) (DigitalMap.const B.adj B.adj b₀) ∧
      (psiGraph A.adj A.adj).IsPointedStrongDigitalHomotopyEquiv (psiGraph B.adj B.adj)
        (DigitalMap.const A.adj A.adj a₀) (DigitalMap.const B.adj B.adj b₀) ∧
      ¬ (phiGraph A.adj A.adj).IsStrongDigitalHomotopyEquiv (phiGraph B.adj B.adj) ∧
      ¬ (phiGraph A.adj A.adj).IsPointedStrongDigitalHomotopyEquiv (phiGraph B.adj B.adj)
        (DigitalMap.const A.adj A.adj a₀) (DigitalMap.const B.adj B.adj b₀) :=
  not_isStrongDigitalHomotopyEquiv_endoPhi_witness

/-- Digital contractibility of `X` implies digital contractibility of `phiGraph X.adj X.adj`. -/
theorem digitalImage_contractible_endoPhi (h : X.adj.IsDigitalContractible) :
    (phiGraph X.adj X.adj).IsDigitalContractible := h.endoPhi
/-- Strong contractibility of `X` implies strong contractibility of `phiGraph X.adj X.adj`. -/
theorem digitalImage_strongContractible_endoPhi (h : X.adj.IsStrongDigitalContractible) :
    (phiGraph X.adj X.adj).IsStrongDigitalContractible := h.endoPhi
/-- Pointed digital contractibility of `X` transfers to `phiGraph X.adj X.adj` at `const x₀`. -/
theorem digitalImage_pointedContractible_endoPhi {x₀ : X.carrier}
    (h : X.adj.IsPointedDigitalContractible x₀) :
    (phiGraph X.adj X.adj).IsPointedDigitalContractible (DigitalMap.const X.adj X.adj x₀) :=
  h.endoPhi
/-- Pointed strong contractibility of `X` transfers to `phiGraph X.adj X.adj` at `const x₀`. -/
theorem digitalImage_pointedStrongContractible_endoPhi {x₀ : X.carrier}
    (h : X.adj.IsPointedStrongDigitalContractible x₀) :
    (phiGraph X.adj X.adj).IsPointedStrongDigitalContractible (DigitalMap.const X.adj X.adj x₀) :=
  h.endoPhi

end FunctionGraphs

end Papers.arxiv_2108_13310
